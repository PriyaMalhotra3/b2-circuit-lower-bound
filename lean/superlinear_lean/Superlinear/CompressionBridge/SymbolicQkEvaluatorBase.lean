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
public import Superlinear.CompressionBridge.TermCircuitDefs
public import Superlinear.CompressionBridge.QkEvaluatorTM

/-!
# Compact Symbolic `Q_k` Evaluator TM: Base (`compression.md §8`, `proof.md §Diag 4`)

Parts 1–4D of the compact symbolic `Q_k` evaluator: the `SymbolicTermProg` AST, the `xData`
encoder, the micro-instruction compiler, the work-tape model, and the register `MicroOp`
simulation lemmas. Continued in `SymbolicQkEvaluatorTM`.
-/

@[expose] public section

namespace Superlinear.CompressionBridge

open Superlinear
open Superlinear.ComputationBridge

/-! ## Section 1: `SymbolicTermProg` AST and Semantics -/

/-- Node of a selector prefix trie dispatching to a library `TermCircuit`. -/
inductive PrefixTrieNode : Type
  | leaf (cktIdx : ℕ)
  | branch (zeroIdx oneIdx : ℕ)
  deriving DecidableEq, Repr

/-- Compact symbolic operation evaluated over `(xIn, zHid)`. -/
inductive SymOp : Type
  | repeatBlock (count : ℕ) (isXor : Bool) (cktIdx : ℕ) (args : List (ℕ × ℕ))
  | s1Repeat (trieRoot selOff selLen qRep : ℕ) (argSpecs : List (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Compact symbolic terminal program over `numIn` external bits and `numHid` hidden bits. -/
structure SymbolicTermProg where
  numIn : ℕ
  numHid : ℕ
  lib : List TermCircuit
  trie : List PrefixTrieNode
  ops : List SymOp
  deriving DecidableEq

/-- Walk `trie` from `nodeIdx` along `selBits`, returning the reached `leaf` circuit index. -/
def evalTrie (trie : List PrefixTrieNode) (nodeIdx : ℕ) (selBits : List Bool) : ℕ :=
  match trie[nodeIdx]? with
  | some (.leaf cktIdx) => cktIdx
  | some (.branch zIdx oIdx) =>
    match selBits with
    | [] => 0
    | b :: rest => evalTrie trie (if b then oIdx else zIdx) rest
  | none => 0

/-- Evaluate `count` strided copies of `lib[cktIdx]` on `baseWires`, combining via `xor` or `and`.
-/
def evalRepeat (lib : List TermCircuit) (baseWires : List Bool)
    (count : ℕ) (isXor : Bool) (cktIdx : ℕ) (args : List (ℕ × ℕ)) : Bool :=
  match lib[cktIdx]? with
  | none => !isXor
  | some c =>
    (List.range count).foldl (fun acc r =>
      let xSub : Fin c.numIn → Bool := fun j =>
        let (off, stride) := args.getD j.val (0, 0)
        baseWires.getD (off + r * stride) false
      let bit := c.eval xSub (fun _ => false)
      if isXor then Bool.xor acc bit else acc && bit) (!isXor)

/-- Evaluate one `SymOp` on `baseWires`. -/
def SymOp.eval (lib : List TermCircuit) (trie : List PrefixTrieNode)
    (baseWires : List Bool) : SymOp → Bool
  | .repeatBlock count isXor cktIdx args =>
    evalRepeat lib baseWires count isXor cktIdx args
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    let selBits := List.ofFn (fun j : Fin selLen => baseWires.getD (selOff + j.val) false)
    let cktIdx := evalTrie trie trieRoot selBits
    evalRepeat lib baseWires qRep false cktIdx argSpecs

/-- Evaluate a `SymbolicTermProg` as the `&&` fold of its `ops`. -/
def SymbolicTermProg.eval (p : SymbolicTermProg)
    (xIn : Fin p.numIn → Bool) (zHid : Fin p.numHid → Bool) : Bool :=
  let baseWires := List.ofFn xIn ++ List.ofFn zHid
  p.ops.foldl (fun acc op => acc && op.eval p.lib p.trie baseWires) true

/-- `ZMod 2` parity of `p.eval xIn` over all `2 ^ p.numHid` hidden-bit assignments. -/
def SymbolicTermProg.parity (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) : ZMod 2 :=
  ∑ zHid : Fin p.numHid → Bool, if p.eval xIn zHid then 1 else 0

/-- Certifies that every path of length `≤ remDepth` from `nodeIdx` in `trie` reaches a valid
`leaf cktIdx` with `cktIdx < lib.length` and `(lib[cktIdx]!).numIn = expIn`. -/
def TrieResolves (lib : List TermCircuit) (trie : List PrefixTrieNode) (expIn : ℕ) :
    ℕ → ℕ → Prop
  | 0, nodeIdx =>
    ∃ cktIdx, ∃ hlt : cktIdx < lib.length,
      trie[nodeIdx]? = some (.leaf cktIdx) ∧ lib[cktIdx].numIn = expIn
  | rem + 1, nodeIdx =>
    match trie[nodeIdx]? with
    | some (.leaf cktIdx) =>
      ∃ hlt : cktIdx < lib.length, lib[cktIdx].numIn = expIn
    | some (.branch zIdx oIdx) =>
      TrieResolves lib trie expIn rem zIdx ∧ TrieResolves lib trie expIn rem oIdx
    | none => False

/-- Well-formedness of a single `SymOp`. -/
def SymOp.WellFormed (numIn numHid : ℕ) (lib : List TermCircuit)
    (trie : List PrefixTrieNode) : SymOp → Prop
  | .repeatBlock count _isXor cktIdx args =>
    ∃ hlt : cktIdx < lib.length,
      args.length = lib[cktIdx].numIn ∧
        ∀ a ∈ args, a.1 ≤ numIn + numHid ∧ a.2 ≤ numIn + numHid ∧
          ∀ r < count, a.1 + r * a.2 < numIn + numHid
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    trieRoot < trie.length ∧
      selOff + selLen ≤ numIn + numHid ∧
      TrieResolves lib trie argSpecs.length selLen trieRoot ∧
      ∀ a ∈ argSpecs, a.1 ≤ numIn + numHid ∧ a.2 ≤ numIn + numHid ∧
        ∀ r < qRep, a.1 + r * a.2 < numIn + numHid

/-- Well-formedness of a `SymbolicTermProg`. -/
def SymbolicTermProg.WellFormed (p : SymbolicTermProg) : Prop :=
  (∀ c ∈ p.lib, c.WellFormed ∧ c.numHid = 0) ∧
    (∀ node ∈ p.trie, match node with
      | .leaf cktIdx => cktIdx < p.lib.length
      | .branch zIdx oIdx => zIdx < p.trie.length ∧ oIdx < p.trie.length) ∧
    (∀ op ∈ p.ops, op.WellFormed p.numIn p.numHid p.lib p.trie)

/-- Total gate count across all library circuits in `p.lib`. -/
def totalLibGates (p : SymbolicTermProg) : ℕ :=
  (p.lib.map (fun c => c.gates.length)).sum

/-- Maximum wire count `c.numIn + c.gates.length` among library circuits in `p.lib`. -/
def maxLibWires (p : SymbolicTermProg) : ℕ :=
  p.lib.foldl (fun acc c => max acc (c.numIn + c.gates.length)) 0

/-- Number of argument specs in a `SymOp`. -/
def SymOp.argsLen : SymOp → ℕ
  | .repeatBlock _ _ _ args => args.length
  | .s1Repeat _ _ _ _ argSpecs => argSpecs.length

/-- Total number of argument specs across all `p.ops`. -/
def totalOpArgs (p : SymbolicTermProg) : ℕ :=
  (p.ops.map SymOp.argsLen).sum

/-- Repetition count of a `SymOp`. -/
def SymOp.repCount : SymOp → ℕ
  | .repeatBlock count _ _ _ => count
  | .s1Repeat _ _ _ qRep _ => qRep

/-- Maximum repetition count across all `p.ops`. -/
def SymbolicTermProg.maxCount (p : SymbolicTermProg) : ℕ :=
  p.ops.foldl (fun acc op => max acc op.repCount) 0

/-! ## Section 2: `xData` Binary Encoder and Length Bounds -/

/-- Encode a natural number `n` in `l`-bit big-endian form. -/
def encodeBitsBE (l n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin l => n.testBit (l - 1 - i.val))

lemma encodeBitsBE_length (l n : ℕ) : (encodeBitsBE l n).length = l := by
  simp [encodeBitsBE]

/-- Encode a `PrefixTrieNode` using `2 * l + 2` bits. -/
def encodeTrieNode (l : ℕ) : PrefixTrieNode → List Bool
  | .leaf cktIdx => [true, false] ++ encodeBitsBE l cktIdx ++ List.replicate l false
  | .branch zIdx oIdx => [true, true] ++ encodeBitsBE l zIdx ++ encodeBitsBE l oIdx

lemma encodeTrieNode_length (l : ℕ) (node : PrefixTrieNode) :
    (encodeTrieNode l node).length = 2 * l + 2 := by
  cases node <;> simp [encodeTrieNode, encodeBitsBE_length] <;> omega

/-- Encode the prefix trie table `trie` terminated by `false`. -/
def encodeTrie (l : ℕ) (trie : List PrefixTrieNode) : List Bool :=
  trie.flatMap (encodeTrieNode l) ++ [false]

lemma encodeTrie_length (l : ℕ) (trie : List PrefixTrieNode) :
    (encodeTrie l trie).length = trie.length * (2 * l + 2) + 1 := by
  unfold encodeTrie
  have hflat : ∀ ts : List PrefixTrieNode,
      (ts.flatMap (encodeTrieNode l)).length = ts.length * (2 * l + 2) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, encodeTrieNode_length, ih,
        List.length_cons]
      have hmul : (ts.length + 1) * (2 * l + 2) = ts.length * (2 * l + 2) + (2 * l + 2) :=
        Nat.succ_mul _ _
      omega
  rw [List.length_append, hflat, List.length_singleton]

/-- Encode one `TermGate` in a library circuit using `2 * l + 5` bits. -/
def encodeLibGate (l : ℕ) (g : TermGate) : List Bool :=
  [true] ++ encodeBitsBE l g.in1 ++ encodeBitsBE l g.in2 ++
    [g.tt false false, g.tt false true, g.tt true false, g.tt true true]

lemma encodeLibGate_length (l : ℕ) (g : TermGate) :
    (encodeLibGate l g).length = 2 * l + 5 := by
  simp [encodeLibGate, encodeBitsBE_length]
  omega

/-- Encode one library `TermCircuit` using `c.gates.length * (2 * l + 5) + 2` bits. -/
def encodeLibCkt (l : ℕ) (c : TermCircuit) : List Bool :=
  [true] ++ c.gates.flatMap (encodeLibGate l) ++ [false]

lemma encodeLibCkt_length (l : ℕ) (c : TermCircuit) :
    (encodeLibCkt l c).length = c.gates.length * (2 * l + 5) + 2 := by
  unfold encodeLibCkt
  have hflat : ∀ gs : List TermGate,
      (gs.flatMap (encodeLibGate l)).length = gs.length * (2 * l + 5) := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, encodeLibGate_length, ih,
        List.length_cons]
      have hmul : (gs.length + 1) * (2 * l + 5) = gs.length * (2 * l + 5) + (2 * l + 5) :=
        Nat.succ_mul _ _
      omega
  simp [hflat]

/-- Encode `lib : List TermCircuit` terminated by `false`. -/
def encodeLib (l : ℕ) (lib : List TermCircuit) : List Bool :=
  lib.flatMap (encodeLibCkt l) ++ [false]

lemma encodeLib_length (l : ℕ) (lib : List TermCircuit) :
    (encodeLib l lib).length =
      2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1 := by
  unfold encodeLib
  have hflat : ∀ cs : List TermCircuit,
      (cs.flatMap (encodeLibCkt l)).length =
        2 * cs.length + (cs.map (fun c => c.gates.length)).sum * (2 * l + 5) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, encodeLibCkt_length, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      have hmul : (c.gates.length + (cs.map (fun c => c.gates.length)).sum) * (2 * l + 5) =
          c.gates.length * (2 * l + 5) +
            (cs.map (fun c => c.gates.length)).sum * (2 * l + 5) :=
        Nat.add_mul _ _ _
      omega
  rw [List.length_append, hflat, List.length_singleton]

/-- Encode one `(baseOff, stride)` argument spec using `2 * l + 1` bits. -/
def encodeArg (l : ℕ) (a : ℕ × ℕ) : List Bool :=
  [true] ++ encodeBitsBE l a.1 ++ encodeBitsBE l a.2

lemma encodeArg_length (l : ℕ) (a : ℕ × ℕ) :
    (encodeArg l a).length = 2 * l + 1 := by
  simp [encodeArg, encodeBitsBE_length]
  omega

/-- Encode a list of `(baseOff, stride)` argument specs terminated by `false`. -/
def encodeArgs (l : ℕ) (args : List (ℕ × ℕ)) : List Bool :=
  args.flatMap (encodeArg l) ++ [false]

lemma encodeArgs_length (l : ℕ) (args : List (ℕ × ℕ)) :
    (encodeArgs l args).length = args.length * (2 * l + 1) + 1 := by
  unfold encodeArgs
  have hflat : ∀ as : List (ℕ × ℕ),
      (as.flatMap (encodeArg l)).length = as.length * (2 * l + 1) := by
    intro as
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, encodeArg_length, ih, List.length_cons]
      have hmul : (as.length + 1) * (2 * l + 1) = as.length * (2 * l + 1) + (2 * l + 1) :=
        Nat.succ_mul _ _
      omega
  rw [List.length_append, hflat, List.length_singleton]

/-- Encode one `SymOp`. -/
def encodeSymOp (l : ℕ) : SymOp → List Bool
  | .repeatBlock count isXor cktIdx args =>
    [true, false] ++ encodeBitsBE l count ++ [isXor] ++ encodeBitsBE l cktIdx ++
      encodeArgs l args
  | .s1Repeat trieRoot selOff selLen qRep argSpecs =>
    [true, true] ++ encodeBitsBE l trieRoot ++ encodeBitsBE l selOff ++
      encodeBitsBE l selLen ++ encodeBitsBE l qRep ++ encodeArgs l argSpecs

/-- Explicit encoded bit-length of one `SymOp`. -/
def symOpLen (l : ℕ) : SymOp → ℕ
  | .repeatBlock _ _ _ args => 2 * l + 4 + args.length * (2 * l + 1)
  | .s1Repeat _ _ _ _ argSpecs => 4 * l + 3 + argSpecs.length * (2 * l + 1)

lemma encodeSymOp_length (l : ℕ) (op : SymOp) :
    (encodeSymOp l op).length = symOpLen l op := by
  cases op with
  | repeatBlock count isXor cktIdx args =>
    simp [encodeSymOp, symOpLen, encodeBitsBE_length, encodeArgs_length]
    omega
  | s1Repeat trieRoot selOff selLen qRep argSpecs =>
    simp [encodeSymOp, symOpLen, encodeBitsBE_length, encodeArgs_length]
    omega

/-- Encode `ops : List SymOp` terminated by `false`. -/
def encodeSymOps (l : ℕ) (ops : List SymOp) : List Bool :=
  ops.flatMap (encodeSymOp l) ++ [false]

lemma encodeSymOps_length (l : ℕ) (ops : List SymOp) :
    (encodeSymOps l ops).length = (ops.map (symOpLen l)).sum + 1 := by
  unfold encodeSymOps
  have hflat : ∀ os : List SymOp,
      (os.flatMap (encodeSymOp l)).length = (os.map (symOpLen l)).sum := by
    intro os
    induction os with
    | nil => simp
    | cons o os ih =>
      simp [List.flatMap_cons, encodeSymOp_length, ih]
  rw [List.length_append, hflat, List.length_singleton]

/-- Full `xData` bitstring for `(k, p, xIn)`. -/
def encodeSymData (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) : List Bool :=
  let l := Nat.clog 2 (k + 2)
  List.replicate l true ++ [false] ++ encodeBitsBE l p.numHid ++
    encodeXIn p.numIn xIn ++ encodeTrie l p.trie ++
    encodeLib l p.lib ++ encodeSymOps l p.ops

/-- Explicit `xData` bit-length for `(p, k)`, independent of `xIn`, `p.numHid`, `count`, `qRep`.
-/
def symDataLen (p : SymbolicTermProg) (k : ℕ) : ℕ :=
  let l := Nat.clog 2 (k + 2)
  (l + 1) + l + (2 * p.numIn + 1) +
    (p.trie.length * (2 * l + 2) + 1) +
    (2 * p.lib.length + totalLibGates p * (2 * l + 5) + 1) +
    ((p.ops.map (symOpLen l)).sum + 1)

lemma encodeSymData_length (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    (encodeSymData k p xIn).length = symDataLen p k := by
  unfold encodeSymData symDataLen totalLibGates
  dsimp only
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    encodeBitsBE_length, encodeXIn_length, encodeTrie_length, encodeLib_length,
    encodeSymOps_length]

lemma symOpLen_le (l : ℕ) (op : SymOp) :
    symOpLen l op ≤ 4 * l + 4 + op.argsLen * (2 * l + 1) := by
  (cases op <;> simp [symOpLen, SymOp.argsLen]); try omega

lemma sum_symOpLen_le (l : ℕ) (ops : List SymOp) :
    (ops.map (symOpLen l)).sum ≤
      ops.length * (4 * l + 4) + (ops.map SymOp.argsLen).sum * (2 * l + 1) := by
  induction ops with
  | nil => simp
  | cons o os ih =>
    have ho := symOpLen_le l o
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : (os.length + 1) * (4 * l + 4) = os.length * (4 * l + 4) + (4 * l + 4) :=
      Nat.succ_mul _ _
    have h2 : (o.argsLen + (os.map SymOp.argsLen).sum) * (2 * l + 1) =
        o.argsLen * (2 * l + 1) + (os.map SymOp.argsLen).sum * (2 * l + 1) :=
      Nat.add_mul _ _ _
    omega

/-- Explicit `O(p.numIn + (p.ops.length + totalLibGates p + totalOpArgs p + p.trie.length +
p.lib.length + 1) * Nat.clog 2 (k + 2))` upper bound on `symDataLen p k`. -/
theorem symDataLen_le (p : SymbolicTermProg) (k : ℕ) :
    symDataLen p k ≤
      2 * p.numIn +
        (p.trie.length + totalLibGates p + p.ops.length + totalOpArgs p + 1) *
          (4 * Nat.clog 2 (k + 2) + 5) +
        2 * p.lib.length + 5 := by
  unfold symDataLen totalOpArgs
  dsimp only
  set l := Nat.clog 2 (k + 2)
  have hops := sum_symOpLen_le l p.ops
  have h1 : p.trie.length * (2 * l + 2) ≤ p.trie.length * (4 * l + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : totalLibGates p * (2 * l + 5) ≤ totalLibGates p * (4 * l + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : p.ops.length * (4 * l + 4) ≤ p.ops.length * (4 * l + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : (p.ops.map SymOp.argsLen).sum * (2 * l + 1) ≤
      (p.ops.map SymOp.argsLen).sum * (4 * l + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 * l + 1 ≤ 1 * (4 * l + 5) := by omega
  have hmul : (p.trie.length + totalLibGates p + p.ops.length +
        (p.ops.map SymOp.argsLen).sum + 1) * (4 * l + 5) =
      p.trie.length * (4 * l + 5) + totalLibGates p * (4 * l + 5) +
        p.ops.length * (4 * l + 5) + (p.ops.map SymOp.argsLen).sum * (4 * l + 5) +
        1 * (4 * l + 5) := by
    simp only [Nat.add_mul]
  change (l + 1) + l + (2 * p.numIn + 1) +
      (p.trie.length * (2 * l + 2) + 1) +
      (2 * p.lib.length + totalLibGates p * (2 * l + 5) + 1) +
      ((p.ops.map (symOpLen l)).sum + 1) ≤
    2 * p.numIn +
      (p.trie.length + totalLibGates p + p.ops.length +
        (p.ops.map SymOp.argsLen).sum + 1) * (4 * l + 5) +
      2 * p.lib.length + 5
  omega

/-! ## Section 3: Micro-Instruction Set, Compiler, and `qRunVM` Step Reduction -/

/-- Branch/exit continuation for a compiled `MicroOp`. -/
inductive SymNext : Type
  | internal (s' : ℕ)
  | jumpOp (target : ℕ)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Single micro-step transition output. -/
structure SymStep where
  writeWork : WorkSym
  moveData : TapeMove
  moveWit : TapeMove
  moveWork : TapeMove
  next : SymNext
  deriving DecidableEq, Repr

/-- Atomic micro-instructions of the fixed-state symbolic `Q_k` evaluator TM. -/
inductive MicroOp : Type
  | initStart
  | initFlags
  | allocReg (b : ℕ)
  | skipUnaryL
  | rewindToTrie
  | skipL
  | skipTrieNode
  | skipTrie
  | skipLibCkt
  | skipLib
  | moveDataRight
  | branchData (onZero onOne : ℕ)
  | jump (target : ℕ)
  | setFlag (f : Fin 5) (v : Bool)
  | readFlagFromData (f : Fin 5)
  | branchFlag (f : Fin 5) (onZero onOne : ℕ)
  | readReg (r : Fin 7)
  | zeroReg (r : Fin 7)
  | incReg (r : Fin 7)
  | decReg (r : Fin 7)
  | branchRegZero (r : Fin 7) (onZero onNonZero : ℕ)
  | copyReg (src dst : Fin 7)
  | addR3ToR0
  | loadXInToBase
  | appendWitBitToBase
  | finishBaseTail
  | initBaseMark
  | advanceBaseMark
  | readMarkedBaseToB1
  | clearBaseMarks
  | initLibMark
  | advanceLibMark
  | readMarkedLibToFlag (f : Fin 5)
  | clearLibMarks
  | appendLibWireFromB1
  | readLastLibWireToB1
  | clearLibWires
  | evalGateTT
  | initOpAccFromIsXor
  | combineOpAcc
  | xorProgAcc
  | haltAccept
  | haltReject
  deriving DecidableEq, Repr

/-- Map logical register `Fin 7` (`0..6`) to physical `workTape` block index (`1..7`). -/
def regBlock (r : Fin 7) : ℕ :=
  if r.val = 0 then 7 else r.val

/-- Helper to move `kh` forward across `b` non-empty blocks (`blockStart 0 -> blockStart b`). -/
def fwdChain (b doneState s : ℕ) (wks : WorkSym) : Option SymStep :=
  if s < 2 * b then
    if s % 2 = 0 then
      some ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if wks = .blank then
      some ⟨wks, .stay, .stay, .stay, .internal (if s + 1 = 2 * b then doneState else s + 1)⟩
    else
      some ⟨wks, .stay, .stay, .right, .internal s⟩
  else none

/-- Helper to move `kh` backward across `b` non-empty blocks (`blockStart b -> blockStart 0`). -/
def retChain (off b : ℕ) (doneNext : SymNext) (s : ℕ) (wks : WorkSym) : SymStep :=
  if s < 2 * b then
    if s % 2 = 0 then
      ⟨wks, .stay, .stay, .left, .internal (off + s + 1)⟩
    else if wks = .blank then
      let s' := s + 1
      ⟨wks, .stay, .stay, .stay, if s' = 2 * b then doneNext else .internal (off + s')⟩
    else
      ⟨wks, .stay, .stay, .left, .internal (off + s)⟩
  else ⟨wks, .stay, .stay, .stay, doneNext⟩

/-- Helper to write `f : Fin 5` (`kh` walks right `f.val + 1` from `0`, writes `v`, walks back). -/
def writeFlagHelper (off : ℕ) (f : Fin 5) (v : Bool) (doneNext : SymNext) (s : ℕ)
    (wks : WorkSym) : SymStep :=
  let n := f.val + 1
  if s < n then
    ⟨wks, .stay, .stay, .right, .internal (off + s + 1)⟩
  else if s = n then
    ⟨if v then .one else .zero, .stay, .stay, .left, .internal (off + s + 1)⟩
  else
    let k := s - (n + 1)
    if k + 1 < n then ⟨wks, .stay, .stay, .left, .internal (off + s + 1)⟩
    else ⟨wks, .stay, .stay, .stay, doneNext⟩

/-- Micro-step transition function for a single `MicroOp` at internal state `s`. -/
def microStep (opIdx : ℕ) (op : MicroOp) (s : ℕ) (ds ws : TapeSym) (wks : WorkSym) :
    SymStep :=
  let nextOp : SymNext := .jumpOp (opIdx + 1)
  match op with
  | .initStart =>
    ⟨wks, .right, .right, .stay, nextOp⟩
  | .initFlags =>
    if s = 0 then ⟨wks, .stay, .stay, .right, .internal 1⟩
    else if s ≤ 5 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
    else retChain 6 1 nextOp (s - 6) wks
  | .allocReg b =>
    match fwdChain b (2 * b) s wks with
    | some st => st
    | none =>
      let off := s - 2 * b
      if off = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if off = 1 then
        if ds = .bit1 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
        else ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
      else if off = 2 then ⟨.zero, .right, .stay, .right, .internal (s - 1)⟩
      else if off = 3 then
        if ds = .leftEnd then ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩
        else ⟨wks, .left, .stay, .stay, .internal s⟩
      else retChain (2 * b + 4) (b + 1) nextOp (off - 4) wks
  | .skipUnaryL =>
    if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 0⟩
    else ⟨wks, .right, .stay, .stay, nextOp⟩
  | .rewindToTrie =>
    if s = 0 then
      if ds = .leftEnd then ⟨wks, .right, .stay, .stay, .internal 1⟩
      else ⟨wks, .left, .stay, .stay, .internal 0⟩
    else if s = 1 then
      if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 1⟩
      else ⟨wks, .right, .stay, .stay, .internal 2⟩
    else
      match fwdChain 6 14 (s - 2) wks with
      | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with
          | .internal k => .internal (k + 2)
          | other => other⟩
      | none =>
        if s = 14 then ⟨wks, .stay, .stay, .right, .internal 15⟩
        else if s = 15 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 17⟩
          else ⟨wks, .right, .stay, .right, .internal 16⟩
        else if s = 16 then ⟨wks, .stay, .stay, .right, .internal 15⟩
        else if s = 17 then
          if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 18⟩
          else ⟨wks, .right, .stay, .stay, .internal 19⟩
        else if s = 18 then ⟨wks, .right, .stay, .stay, .internal 17⟩
        else retChain 19 7 nextOp (s - 19) wks
  | .skipL =>
    match fwdChain 6 12 s wks with
    | some st => st
    | none =>
      if s = 12 then ⟨wks, .stay, .stay, .right, .internal 13⟩
      else if s = 13 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 15⟩
        else ⟨wks, .right, .stay, .right, .internal 14⟩
      else if s = 14 then ⟨wks, .stay, .stay, .right, .internal 13⟩
      else retChain 15 7 nextOp (s - 15) wks
  | .skipTrieNode =>
    match fwdChain 6 12 s wks with
    | some st => st
    | none =>
      if s = 12 then ⟨wks, .right, .stay, .stay, .internal 13⟩
      else if s = 13 then ⟨wks, .right, .stay, .right, .internal 14⟩
      else if s = 14 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
        else ⟨wks, .right, .stay, .right, .internal 15⟩
      else if s = 15 then ⟨wks, .stay, .stay, .right, .internal 14⟩
      else if s = 16 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 18⟩
        else ⟨wks, .right, .stay, .left, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else retChain 18 6 nextOp (s - 18) wks
  | .skipTrie =>
    match fwdChain 6 12 s wks with
    | some st => st
    | none =>
      if s = 12 then
        if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 13⟩
        else ⟨wks, .right, .stay, .stay, .internal 18⟩
      else if s = 13 then ⟨wks, .right, .stay, .right, .internal 14⟩
      else if s = 14 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
        else ⟨wks, .right, .stay, .right, .internal 15⟩
      else if s = 15 then ⟨wks, .stay, .stay, .right, .internal 14⟩
      else if s = 16 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 12⟩
        else ⟨wks, .right, .stay, .left, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else retChain 18 6 nextOp (s - 18) wks
  | .skipLibCkt =>
    match fwdChain 6 12 s wks with
    | some st => st
    | none =>
      if s = 12 then ⟨wks, .right, .stay, .stay, .internal 13⟩
      else if s = 13 then
        if ds = .bit1 then ⟨wks, .right, .stay, .right, .internal 14⟩
        else ⟨wks, .right, .stay, .stay, .internal 22⟩
      else if s = 14 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
        else ⟨wks, .right, .stay, .right, .internal 15⟩
      else if s = 15 then ⟨wks, .stay, .stay, .right, .internal 14⟩
      else if s = 16 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 18⟩
        else ⟨wks, .right, .stay, .left, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else if s ≤ 20 then ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩
      else if s = 21 then ⟨wks, .right, .stay, .stay, .internal 13⟩
      else retChain 22 6 nextOp (s - 22) wks
  | .skipLib =>
    match fwdChain 6 12 s wks with
    | some st => st
    | none =>
      if s = 12 then
        if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 13⟩
        else ⟨wks, .right, .stay, .stay, .internal 22⟩
      else if s = 13 then
        if ds = .bit1 then ⟨wks, .right, .stay, .right, .internal 14⟩
        else ⟨wks, .right, .stay, .stay, .internal 12⟩
      else if s = 14 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
        else ⟨wks, .right, .stay, .right, .internal 15⟩
      else if s = 15 then ⟨wks, .stay, .stay, .right, .internal 14⟩
      else if s = 16 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 18⟩
        else ⟨wks, .right, .stay, .left, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else if s ≤ 20 then ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩
      else if s = 21 then ⟨wks, .right, .stay, .stay, .internal 13⟩
      else retChain 22 6 nextOp (s - 22) wks
  | .moveDataRight =>
    ⟨wks, .right, .stay, .stay, nextOp⟩
  | .branchData onZero onOne =>
    ⟨wks, .stay, .stay, .stay, if ds = .bit1 then .jumpOp onOne else .jumpOp onZero⟩
  | .jump target =>
    ⟨wks, .stay, .stay, .stay, .jumpOp target⟩
  | .setFlag f v =>
    writeFlagHelper 0 f v nextOp s wks
  | .readFlagFromData f =>
    writeFlagHelper 0 f (ds = .bit1) nextOp s wks
    |> fun st =>
      if s = f.val + 1 then ⟨st.writeWork, .right, .stay, st.moveWork, st.next⟩ else st
  | .branchFlag f onZero onOne =>
    let n := f.val + 1
    if s < n then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if s = n then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then n + 2 else n + 1)⟩
    else if s = n + 1 then
      if wks = .blank then ⟨wks, .stay, .stay, .stay, .jumpOp onZero⟩
      else ⟨wks, .stay, .stay, .left, .internal (n + 1)⟩
    else
      if wks = .blank then ⟨wks, .stay, .stay, .stay, .jumpOp onOne⟩
      else ⟨wks, .stay, .stay, .left, .internal (n + 2)⟩
  | .readReg r =>
    let b := regBlock r
    match fwdChain b (2 * b) s wks with
    | some st => st
    | none =>
      let off := s - 2 * b
      if off = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if off = 1 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨if ds = .bit1 then .one else .zero, .right, .stay, .right, .internal (s + 1)⟩
      else if off = 2 then ⟨.zero, .stay, .stay, .right, .internal (s - 1)⟩
      else retChain (2 * b + 3) (b + 1) nextOp (off - 3) wks
  | .zeroReg r =>
    let b := regBlock r
    match fwdChain b (2 * b) s wks with
    | some st => st
    | none =>
      let off := s - 2 * b
      if off = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if off = 1 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 1)⟩
        else ⟨.zero, .stay, .stay, .right, .internal s⟩
      else retChain (2 * b + 2) (b + 1) nextOp (off - 2) wks
  | .incReg r =>
    let b := regBlock r
    match fwdChain (b + 1) (2 * b + 2) s wks with
    | some st => st
    | none =>
      let off := s - (2 * b + 2)
      if off = 0 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 1 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 2 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 3)⟩
        else if wks = .zero then ⟨.one, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨.zero, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 3 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (s - 1)⟩
      else if off = 4 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 1)⟩
        else ⟨wks, .stay, .stay, .left, .internal s⟩
      else retChain (2 * b + 7) b nextOp (off - 5) wks
  | .decReg r =>
    let b := regBlock r
    match fwdChain (b + 1) (2 * b + 2) s wks with
    | some st => st
    | none =>
      let off := s - (2 * b + 2)
      if off = 0 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 1 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 2 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 3)⟩
        else if wks = .one then ⟨.zero, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 3 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (s - 1)⟩
      else if off = 4 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 1)⟩
        else ⟨wks, .stay, .stay, .left, .internal s⟩
      else retChain (2 * b + 7) b nextOp (off - 5) wks
  | .branchRegZero r onZero onNonZero =>
    let b := regBlock r
    match fwdChain b (2 * b) s wks with
    | some st => st
    | none =>
      let off := s - 2 * b
      if off = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if off = 1 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 3)⟩
        else if wks = .one then ⟨wks, .stay, .stay, .right, .internal (s + 2)⟩
        else ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if off = 2 then ⟨wks, .stay, .stay, .right, .internal (s - 1)⟩
      else if off = 3 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2 + 2 * (b + 1))⟩
        else ⟨wks, .stay, .stay, .right, .internal s⟩
      else if off ≤ 4 + 2 * (b + 1) then
        retChain (2 * b + 4) (b + 1) (.jumpOp onZero) (off - 4) wks
      else
        retChain (2 * b + 5 + 2 * (b + 1)) (b + 1) (.jumpOp onNonZero)
          (off - (5 + 2 * (b + 1))) wks
  | .copyReg src dst =>
    let bs := regBlock src
    let bd := regBlock dst
    let d := bd - bs
    match fwdChain bs (2 * bs) s wks with
    | some st => st
    | none =>
      let s1 := 2 * bs
      let c1 := s1 + 4 + 2 * d
      let c2 := c1 + 4 + 2 * d
      if s = s1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = s1 + 1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = s1 + 2 then ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if s = s1 + 3 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if s < c1 then
        let k := s - (s1 + 4)
        match fwdChain d (2 * d) k wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (s1 + 4 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal c1⟩
      else if s = c1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = c1 + 1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = c1 + 2 then ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if s = c1 + 3 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if s < c2 then
        let k := s - (c1 + 4)
        retChain (c1 + 4) d (.internal c2) k wks
      else
        let off := s - c2
        let c30 := c2 + 10
        let w0 := c30 + 2 * (d - 1)
        let c31 := w0 + 6
        let w1 := c31 + 2 * (d - 1)
        let adv := w1 + 6
        let doneSt := adv + 2 + 2 * d
        if off = 0 then ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
        else if off = 1 then
          if wks = .one then ⟨wks, .stay, .stay, .right, .internal (c2 + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 2)⟩
        else if off = 2 then
          if wks = .one then ⟨.zero, .stay, .stay, .right, .internal (c2 + 4)⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
        else if off = 3 then
          if wks = .one then ⟨.zero, .stay, .stay, .right, .internal (c2 + 5)⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
        else if off = 4 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c30⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 6)⟩
        else if off = 5 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c31⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 7)⟩
        else if off = 6 then ⟨.one, .stay, .stay, .stay, .internal (c2 + 8)⟩
        else if off = 7 then ⟨.one, .stay, .stay, .stay, .internal (c2 + 9)⟩
        else if off = 8 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c30⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 8)⟩
        else if off = 9 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c31⟩
          else ⟨wks, .stay, .stay, .right, .internal (c2 + 9)⟩
        else if s < w0 then
          match fwdChain (d - 1) (2 * (d - 1)) (s - c30) wks with
          | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
              match st.next with | .internal x => .internal (c30 + x) | o => o⟩
          | none => ⟨wks, .stay, .stay, .stay, .internal w0⟩
        else if s < c31 then
          let k := s - w0
          if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
          else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w0 + 2)⟩
          else if k = 2 then
            if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w0 + 3)⟩
            else ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
          else if k = 3 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 4)⟩
          else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 5)⟩
          else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
          else ⟨wks, .stay, .stay, .right, .internal adv⟩
        else if s < w1 then
          match fwdChain (d - 1) (2 * (d - 1)) (s - c31) wks with
          | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
              match st.next with | .internal x => .internal (c31 + x) | o => o⟩
          | none => ⟨wks, .stay, .stay, .stay, .internal w1⟩
        else if s < adv then
          let k := s - w1
          if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
          else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w1 + 2)⟩
          else if k = 2 then
            if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w1 + 3)⟩
            else ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
          else if k = 3 then ⟨.one, .stay, .stay, .right, .internal (w1 + 4)⟩
          else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w1 + 5)⟩
          else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
          else ⟨wks, .stay, .stay, .right, .internal adv⟩
        else if s = adv then ⟨.one, .stay, .stay, .left, .internal (adv + 1)⟩
        else if s = adv + 1 then
          if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (adv + 2)⟩
          else ⟨wks, .stay, .stay, .left, .internal (adv + 1)⟩
        else if s < doneSt then
          retChain (adv + 2) d (.internal c2) (s - (adv + 2)) wks
        else
          retChain doneSt (bd + 1) nextOp (s - doneSt) wks
  | .addR3ToR0 =>
    match fwdChain 3 6 s wks with
    | some st => st
    | none =>
      if s < 8 then
        match fwdChain 1 2 (s - 6) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (6 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal 8⟩
      else if s = 8 then ⟨wks, .stay, .stay, .left, .internal 9⟩
      else if s = 9 then ⟨.one, .stay, .stay, .right, .internal 10⟩
      else if s < 18 then
        match fwdChain 4 8 (s - 10) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (10 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal 18⟩
      else if s = 18 then ⟨wks, .stay, .stay, .left, .internal 19⟩
      else if s = 19 then ⟨.one, .stay, .stay, .right, .internal 20⟩
      else if s < 30 then
        retChain 20 5 (.internal 30) (s - 20) wks
      else if s = 30 then ⟨wks, .stay, .stay, .right, .internal 32⟩
      else if s = 31 then ⟨wks, .stay, .stay, .right, .internal 33⟩
      else if s = 32 then
        if wks = .one then ⟨wks, .stay, .stay, .right, .internal 35⟩
        else ⟨wks, .stay, .stay, .right, .internal 34⟩
      else if s = 33 then
        if wks = .one then ⟨wks, .stay, .stay, .right, .internal 37⟩
        else ⟨wks, .stay, .stay, .right, .internal 36⟩
      else if s ≤ 37 then
        let cb := s - 34
        let c := cb / 2
        if wks = .one then ⟨.zero, .stay, .stay, .left, .internal (38 + cb)⟩
        else ⟨wks, .stay, .stay, .right, .internal (32 + c)⟩
      else if s ≤ 41 then
        let cb := s - 38
        ⟨wks, .stay, .stay, .left, .internal (42 + cb)⟩
      else if s ≤ 45 then
        let cb := s - 42
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (50 + 8 * cb)⟩
        else ⟨.one, .stay, .stay, .stay, .internal (46 + cb)⟩
      else if s ≤ 49 then
        let cb := s - 46
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (50 + 8 * cb)⟩
        else ⟨wks, .stay, .stay, .left, .internal s⟩
      else if s < 82 then
        let cb := (s - 50) / 8
        let k := (s - 50) % 8
        match fwdChain 4 (32 - cb) k wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (50 + 8 * cb + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal (82 + 7 * cb)⟩
      else if s < 110 then
        let cb := (s - 82) / 7
        let k := (s - 82) % 7
        let c := cb / 2
        let b := cb % 2
        if k = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if k = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
          else ⟨wks, .stay, .stay, .right, .internal (s - 1)⟩
        else if k = 3 then
          let dBit := wks = .one
          let cBit := c = 1
          let bBit := b = 1
          let sum := Bool.xor (Bool.xor dBit bBit) cBit
          let nc := (dBit && bBit) || (cBit && (dBit || bBit))
          ⟨if sum then .one else .zero, .stay, .stay, .right,
            .internal (if nc then s + 2 else s + 1)⟩
        else if k = 4 then ⟨.zero, .stay, .stay, .left, .internal 110⟩
        else ⟨.zero, .stay, .stay, .left, .internal 111⟩
      else if s = 110 then ⟨wks, .stay, .stay, .left, .internal 112⟩
      else if s = 111 then ⟨wks, .stay, .stay, .left, .internal 113⟩
      else if s = 112 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 124⟩
        else ⟨.one, .stay, .stay, .stay, .internal 114⟩
      else if s = 113 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 124⟩
        else ⟨.one, .stay, .stay, .stay, .internal 115⟩
      else if s = 114 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 116⟩
        else ⟨wks, .stay, .stay, .left, .internal 114⟩
      else if s = 115 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 138⟩
        else ⟨wks, .stay, .stay, .left, .internal 115⟩
      else if s < 124 then
        retChain 116 4 (.internal 30) (s - 116) wks
      else if s < 138 then
        retChain 124 7 nextOp (s - 124) wks
      else
        retChain 138 4 (.internal 31) (s - 138) wks
  | .loadXInToBase =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then
        if ds = .bit1 then ⟨wks, .right, .stay, .stay, .internal 18⟩
        else ⟨.zero, .right, .stay, .right, .internal 20⟩
      else if s = 18 then
        ⟨if ds = .bit1 then .one else .zero, .right, .stay, .right, .internal 19⟩
      else if s = 19 then ⟨.zero, .stay, .stay, .right, .internal 17⟩
      else if s = 20 then ⟨.one, .stay, .stay, .right, .internal 21⟩
      else retChain 21 9 nextOp (s - 21) wks
  | .appendWitBitToBase =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then
        if wks = .one then ⟨.zero, .stay, .stay, .left, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 19 then
        ⟨if ws = .bit1 then .one else .zero, .stay, .right, .right, .internal 20⟩
      else if s = 20 then ⟨wks, .stay, .stay, .right, .internal 21⟩
      else if s = 21 then ⟨.zero, .stay, .stay, .right, .internal 22⟩
      else if s = 22 then ⟨.one, .stay, .stay, .right, .internal 23⟩
      else retChain 23 9 nextOp (s - 23) wks
  | .finishBaseTail =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then
        if wks = .one then ⟨.zero, .stay, .stay, .right, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 17⟩
      else retChain 19 9 nextOp (s - 19) wks
  | .initBaseMark =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then ⟨.zero, .stay, .stay, .right, .internal 17⟩
      else if s = 19 then
        if wks = .blank then ⟨wks, .stay, .stay, .right, .internal 20⟩
        else ⟨wks, .stay, .stay, .left, .internal 19⟩
      else if s = 20 then ⟨wks, .stay, .stay, .right, .internal 21⟩
      else if s = 21 then ⟨.one, .stay, .stay, .left, .internal 22⟩
      else if s = 22 then ⟨wks, .stay, .stay, .left, .internal 23⟩
      else retChain 23 8 nextOp (s - 23) wks
  | .advanceBaseMark =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then
        if wks = .one then ⟨.zero, .stay, .stay, .right, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 19 then ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then ⟨.one, .stay, .stay, .left, .internal 21⟩
      else if s = 21 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 22⟩
        else ⟨wks, .stay, .stay, .left, .internal 21⟩
      else retChain 22 8 nextOp (s - 22) wks
  | .readMarkedBaseToB1 =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then
        if wks = .one then ⟨wks, .stay, .stay, .right, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then
        if wks = .one then ⟨wks, .stay, .stay, .left, .internal 20⟩
        else ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 19 then
        if wks = .one then ⟨wks, .stay, .stay, .left, .internal 21⟩
        else ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 20 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 22⟩
        else ⟨wks, .stay, .stay, .left, .internal 20⟩
      else if s = 21 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 38⟩
        else ⟨wks, .stay, .stay, .left, .internal 21⟩
      else if s < 38 then
        retChain 22 8 (.internal 54) (s - 22) wks
      else if s < 54 then
        retChain 38 8 (.internal 63) (s - 38) wks
      else if s < 63 then
        writeFlagHelper 54 3 false nextOp (s - 54) wks
      else
        writeFlagHelper 63 3 true nextOp (s - 63) wks
  | .clearBaseMarks =>
    match fwdChain 8 16 s wks with
    | some st => st
    | none =>
      if s = 16 then ⟨wks, .stay, .stay, .right, .internal 17⟩
      else if s = 17 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 19⟩
        else ⟨wks, .stay, .stay, .right, .internal 18⟩
      else if s = 18 then ⟨.zero, .stay, .stay, .right, .internal 17⟩
      else retChain 19 9 nextOp (s - 19) wks
  | .initLibMark =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then ⟨.one, .stay, .stay, .left, .internal 21⟩
      else if s = 21 then ⟨wks, .stay, .stay, .left, .internal 22⟩
      else retChain 22 9 nextOp (s - 22) wks
  | .advanceLibMark =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then
        if wks = .one then ⟨.zero, .stay, .stay, .right, .internal 21⟩
        else ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 21 then ⟨wks, .stay, .stay, .right, .internal 22⟩
      else if s = 22 then ⟨.one, .stay, .stay, .left, .internal 23⟩
      else if s = 23 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 24⟩
        else ⟨wks, .stay, .stay, .left, .internal 23⟩
      else retChain 24 9 nextOp (s - 24) wks
  | .readMarkedLibToFlag f =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then
        if wks = .one then ⟨wks, .stay, .stay, .right, .internal 21⟩
        else ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then
        if wks = .one then ⟨wks, .stay, .stay, .left, .internal 22⟩
        else ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 21 then
        if wks = .one then ⟨wks, .stay, .stay, .left, .internal 23⟩
        else ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 22 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 24⟩
        else ⟨wks, .stay, .stay, .left, .internal 22⟩
      else if s = 23 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 42⟩
        else ⟨wks, .stay, .stay, .left, .internal 23⟩
      else if s < 42 then
        retChain 24 9 (.internal 60) (s - 24) wks
      else if s < 60 then
        retChain 42 9 (.internal 71) (s - 42) wks
      else if s < 71 then
        writeFlagHelper 60 f false nextOp (s - 60) wks
      else
        writeFlagHelper 71 f true nextOp (s - 71) wks
  | .clearLibMarks =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 21⟩
        else ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then ⟨.zero, .stay, .stay, .right, .internal 19⟩
      else retChain 21 10 nextOp (s - 21) wks
  | .appendLibWireFromB1 =>
    if s < 4 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if s = 4 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 9 else 5)⟩
    else if s < 9 then
      if s < 8 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else ⟨wks, .stay, .stay, .stay, .internal 13⟩
    else if s < 13 then
      if s < 12 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else ⟨wks, .stay, .stay, .stay, .internal 55⟩
    else if s < 55 then
      let k := s - 13
      match fwdChain 9 18 k wks with
      | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with | .internal x => .internal (13 + x) | o => o⟩
      | none =>
        let t := k - 18
        if t = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if t = 1 then
          if wks = .blank then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
          else ⟨wks, .stay, .stay, .right, .internal s⟩
        else if t = 2 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
        else retChain 34 10 nextOp (t - 3) wks
    else
      let k := s - 55
      match fwdChain 9 18 k wks with
      | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with | .internal x => .internal (55 + x) | o => o⟩
      | none =>
        let t := k - 18
        if t = 0 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
        else if t = 1 then
          if wks = .blank then ⟨.one, .stay, .stay, .right, .internal (s + 1)⟩
          else ⟨wks, .stay, .stay, .right, .internal s⟩
        else if t = 2 then ⟨.zero, .stay, .stay, .right, .internal (s + 1)⟩
        else retChain 76 10 nextOp (t - 3) wks
  | .readLastLibWireToB1 =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 23⟩
        else ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 20 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 21⟩
        else ⟨wks, .stay, .stay, .right, .internal 20⟩
      else if s = 21 then ⟨wks, .stay, .stay, .left, .internal 22⟩
      else if s = 22 then
        if wks = .one then ⟨wks, .stay, .stay, .left, .internal 24⟩
        else ⟨wks, .stay, .stay, .left, .internal 23⟩
      else if s = 23 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 25⟩
        else ⟨wks, .stay, .stay, .left, .internal 23⟩
      else if s = 24 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 43⟩
        else ⟨wks, .stay, .stay, .left, .internal 24⟩
      else if s < 43 then
        retChain 25 9 (.internal 61) (s - 25) wks
      else if s < 61 then
        retChain 43 9 (.internal 70) (s - 43) wks
      else if s < 70 then
        writeFlagHelper 61 3 false nextOp (s - 61) wks
      else
        writeFlagHelper 70 3 true nextOp (s - 70) wks
  | .clearLibWires =>
    match fwdChain 9 18 s wks with
    | some st => st
    | none =>
      if s = 18 then ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 19 then
        if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 20⟩
        else ⟨wks, .stay, .stay, .right, .internal 19⟩
      else if s = 20 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 21⟩
        else ⟨.blank, .stay, .stay, .left, .internal 20⟩
      else retChain 21 9 nextOp (s - 21) wks
  | .evalGateTT =>
    if s < 4 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if s = 4 then
      ⟨wks, .stay, .stay, .right, .internal (if wks = .one then 6 else 5)⟩
    else if s = 5 then
      ⟨wks, .stay, .stay, .stay, .internal (if wks = .one then 11 else 7)⟩
    else if s = 6 then
      ⟨wks, .stay, .stay, .stay, .internal (if wks = .one then 19 else 15)⟩
    else if s < 23 then
      let idx := (s - 7) / 4
      let step := (s - 7) % 4
      if step < 3 then
        if step = idx then
          ⟨wks, .right, .stay, .stay,
            .internal (if ds = .bit1 then 23 + step else s + 1)⟩
        else ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩
      else
        if idx = 3 then
          ⟨wks, .right, .stay, .left, .internal (if ds = .bit1 then 34 else 26)⟩
        else ⟨wks, .right, .stay, .left, .internal 26⟩
    else if s < 26 then
      if s < 25 then ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩
      else ⟨wks, .right, .stay, .left, .internal 34⟩
    else if s = 26 then ⟨.zero, .stay, .stay, .left, .internal 27⟩
    else if s < 31 then
      if s < 30 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else ⟨wks, .stay, .stay, .stay, nextOp⟩
    else if s = 34 then ⟨.one, .stay, .stay, .left, .internal 35⟩
    else
      if s < 38 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else ⟨wks, .stay, .stay, .stay, nextOp⟩
  | .initOpAccFromIsXor =>
    if s < 3 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if s = 3 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 4 else 6)⟩
    else if s = 4 then ⟨.zero, .stay, .stay, .left, .internal 5⟩
    else if s = 5 then ⟨wks, .stay, .stay, .left, .internal 8⟩
    else if s = 6 then ⟨.one, .stay, .stay, .left, .internal 7⟩
    else if s = 7 then ⟨wks, .stay, .stay, .left, .internal 8⟩
    else ⟨wks, .stay, .stay, .stay, nextOp⟩
  | .combineOpAcc =>
    if s < 2 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
    else if s = 2 then
      ⟨wks, .stay, .stay, .right, .internal (if wks = .one then 5 else 3)⟩
    else if s = 3 then
      ⟨wks, .stay, .stay, .right, .internal (if wks = .one then 7 else 4)⟩
    else if s = 4 then
      ⟨wks, .stay, .stay, .left, .internal 9⟩
    else if s = 5 then
      ⟨wks, .stay, .stay, .right, .internal (if wks = .one then 8 else 6)⟩
    else if s = 6 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 11 else 9)⟩
    else if s = 7 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 11 else 9)⟩
    else if s = 8 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 9 else 11)⟩
    else if s = 9 then ⟨wks, .stay, .stay, .left, .internal 10⟩
    else if s = 10 then ⟨.zero, .stay, .stay, .left, .internal 13⟩
    else if s = 11 then ⟨wks, .stay, .stay, .left, .internal 12⟩
    else if s = 12 then ⟨.one, .stay, .stay, .left, .internal 13⟩
    else if s = 13 then ⟨wks, .stay, .stay, .left, .internal 14⟩
    else ⟨wks, .stay, .stay, .stay, nextOp⟩
  | .xorProgAcc =>
    if s = 0 then ⟨wks, .stay, .stay, .right, .internal 1⟩
    else if s = 1 then
      ⟨wks, .stay, .stay, .right, .internal (if wks = .one then 3 else 2)⟩
    else if s = 2 then
      ⟨wks, .stay, .stay, .left, .internal (if wks = .one then 4 else 5)⟩
    else if s = 3 then ⟨wks, .stay, .stay, .left, .internal 5⟩
    else if s = 4 then ⟨.zero, .stay, .stay, .left, .internal 6⟩
    else if s = 5 then ⟨.one, .stay, .stay, .left, .internal 6⟩
    else ⟨wks, .stay, .stay, .stay, nextOp⟩
  | .haltAccept => ⟨wks, .stay, .stay, .stay, .accept⟩
  | .haltReject => ⟨wks, .stay, .stay, .stay, .reject⟩

/-- Micro-instruction stride (`256` TM states per `MicroOp`). -/
def microStride : ℕ := 256

def lblOpDispatch : ℕ := 23
def lblRepeatBlock : ℕ := 26
def lblS1Repeat : ℕ := 33
def lblS1TrieDone : ℕ := 68
def lblArgsLoop : ℕ := 73
def lblArgsDone : ℕ := 90
def lblGatesLoop : ℕ := 98
def lblGatesDone : ℕ := 120
def lblOpDone : ℕ := 126
def lblSeekOps : ℕ := 128
def lblFinish : ℕ := 167

/-- Fixed compiled micro-program (`170` `MicroOp`s) implementing `SymbolicTermProg` evaluation.
-/
def symProg : List MicroOp :=
  [ .initStart, .initFlags
  , .allocReg 1, .allocReg 2, .allocReg 3, .allocReg 4, .allocReg 5, .allocReg 6, .allocReg 7
  , .skipUnaryL, .readReg 0, .loadXInToBase, .skipTrie, .skipLib
  , .branchRegZero 0 18 15, .decReg 0, .appendWitBitToBase, .jump 14
  , .finishBaseTail, .zeroReg 1, .rewindToTrie, .skipTrie, .skipLib
  -- 23: lblOpDispatch
  , .branchData lblFinish 24, .moveDataRight, .branchData lblRepeatBlock lblS1Repeat
  -- 26: lblRepeatBlock
  , .moveDataRight, .readReg 2, .readFlagFromData 2, .readReg 5
  , .initOpAccFromIsXor, .zeroReg 3, .branchRegZero 2 lblOpDone lblArgsLoop
  -- 33: lblS1Repeat
  , .moveDataRight, .readReg 5, .readReg 0, .readReg 4, .readReg 2, .initBaseMark
  -- 39: selOff baseMark seek
  , .branchRegZero 0 43 40, .decReg 0, .advanceBaseMark, .jump 39
  -- 43: trie seek
  , .rewindToTrie, .copyReg 5 6
  , .branchRegZero 6 49 46, .decReg 6, .skipTrieNode, .jump 45
  -- 49: trie node
  , .moveDataRight, .branchData 51 54
  , .moveDataRight, .readReg 5, .jump lblS1TrieDone
  , .branchRegZero 4 55 57, .zeroReg 5, .jump lblS1TrieDone
  , .readMarkedBaseToB1, .advanceBaseMark, .decReg 4, .moveDataRight, .branchFlag 3 62 65
  , .readReg 5, .skipL, .jump 43
  , .skipL, .readReg 5, .jump 43
  -- 68: lblS1TrieDone
  , .clearBaseMarks, .setFlag 2 false, .setFlag 1 true, .zeroReg 3
  , .branchRegZero 2 lblOpDone lblSeekOps
  -- 73: lblArgsLoop
  , .branchData lblArgsDone 74, .moveDataRight, .readReg 0, .readReg 6
  -- 77: off + r * stride
  , .branchRegZero 6 81 78, .decReg 6, .addR3ToR0, .jump 77
  -- 81: lookup base[r0]
  , .initBaseMark
  , .branchRegZero 0 86 83, .decReg 0, .advanceBaseMark, .jump 82
  , .readMarkedBaseToB1, .clearBaseMarks, .appendLibWireFromB1, .jump lblArgsLoop
  -- 90: lblArgsDone
  , .rewindToTrie, .skipTrie, .copyReg 5 6
  , .branchRegZero 6 97 94, .decReg 6, .skipLibCkt, .jump 93
  , .moveDataRight
  -- 98: lblGatesLoop
  , .branchData lblGatesDone 99, .moveDataRight, .readReg 0, .readReg 6
  , .initLibMark
  , .branchRegZero 0 107 104, .decReg 0, .advanceLibMark, .jump 103
  , .readMarkedLibToFlag 3, .clearLibMarks, .copyReg 6 0
  , .initLibMark
  , .branchRegZero 0 115 112, .decReg 0, .advanceLibMark, .jump 111
  , .readMarkedLibToFlag 4, .clearLibMarks, .evalGateTT, .appendLibWireFromB1
  , .jump lblGatesLoop
  -- 120: lblGatesDone
  , .readLastLibWireToB1, .combineOpAcc, .clearLibWires, .decReg 2, .incReg 3
  , .branchRegZero 2 lblOpDone lblSeekOps
  -- 126: lblOpDone
  , .xorProgAcc, .incReg 1
  -- 128: lblSeekOps
  , .rewindToTrie, .skipTrie, .skipLib, .copyReg 1 6
  , .branchRegZero 6 153 133, .decReg 6
  , .moveDataRight, .branchData 136 141
  , .moveDataRight, .skipL, .moveDataRight, .skipL, .jump 146
  , .moveDataRight, .skipL, .skipL, .skipL, .skipL
  , .branchData 151 147, .moveDataRight, .skipL, .skipL, .jump 146
  , .moveDataRight, .jump 132
  -- 153: positioned at ops[r1]
  , .branchRegZero 2 lblOpDispatch 154
  , .moveDataRight, .branchData 156 161
  , .moveDataRight, .skipL, .moveDataRight, .skipL, .jump lblArgsLoop
  , .moveDataRight, .skipL, .skipL, .skipL, .skipL, .jump lblArgsLoop
  -- 167: lblFinish
  , .branchFlag 0 168 169, .haltAccept, .haltReject
  ]

/-- Fixed number of `MicroOp`s in `symProg` (`170`). -/
def symProgLen : ℕ := symProg.length

/-- Fixed number of non-halting TM states (`symProgLen * microStride`, independent of `p`, `k`).
-/
def vSymTM : ℕ := symProgLen * microStride

/-- Header bit-length `3 * l + 48 * vSymTM * (8 + l)` in `Q_k`. -/
def symHdrLen (k : ℕ) : ℕ :=
  let l := Nat.clog 2 (k + 2)
  3 * l + 48 * vSymTM * (8 + l)

/-- Explicit total encoded bit-length in `Fin k` for `(p, k)`. -/
def symTotalLen (p : SymbolicTermProg) (k : ℕ) : ℕ :=
  symHdrLen k + symDataLen p k

/-- Explicit `workTape` cell count required by `SymbolicQkEvaluatorTM`. -/
def symWorkCells (p : SymbolicTermProg) (k : ℕ) : ℕ :=
  let l := Nat.clog 2 (k + 2)
  7 + 7 * (2 * l + 1) + 2 * (p.numIn + p.numHid + 1) + 1 + 2 * maxLibWires p

/-- Convert `SymNext` into `qRunVM` state index (`vSymTM` = accept, `vSymTM + 1` = reject). -/
def SymNext.toNat : SymNext → ℕ
  | .internal s' => s'
  | .jumpOp target => target * microStride
  | .accept => vSymTM
  | .reject => vSymTM + 1

/-- Full transition table `symTrans` of the symbolic `Q_k` evaluator TM. -/
def symTrans (q : ℕ) (ds ws : TapeSym) (wks : WorkSym) : TransEntry :=
  let opIdx := q / microStride
  let s := q % microStride
  let op := symProg.getD opIdx .haltReject
  let st := microStep opIdx op s ds ws wks
  let ns := match st.next with
    | .internal s' => opIdx * microStride + s'
    | .jumpOp target => target * microStride
    | .accept => vSymTM
    | .reject => vSymTM + 1
  ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, ns⟩

/-- Bit-level `Q_k` program encoding `(vSymTM, d, h, symTrans, data)`. -/
def encodeSymProgBit (k d h : ℕ) (data : List Bool) (idx : ℕ) : Bool :=
  let l := Nat.clog 2 (k + 2)
  let hdr := symHdrLen k
  if idx < l then vSymTM.testBit (l - 1 - idx)
  else if idx < 2 * l then d.testBit (l - 1 - (idx - l))
  else if idx < 3 * l then h.testBit (l - 1 - (idx - 2 * l))
  else if idx < hdr then
    let body := idx - 3 * l
    let ew := 8 + l
    let ent := body / ew
    let bit := body % ew
    let q := ent / 48
    let rem := ent % 48
    let ds := tapeSymOfOrd (rem / 12)
    let ws := tapeSymOfOrd ((rem % 12) / 3)
    let wks := workSymOfOrd (rem % 3)
    let tr := symTrans q ds ws wks
    match bit with
    | 0 => (encodeWorkSym tr.writeWork).1
    | 1 => (encodeWorkSym tr.writeWork).2
    | 2 => (encodeTapeMove tr.moveData).1
    | 3 => (encodeTapeMove tr.moveData).2
    | 4 => (encodeTapeMove tr.moveWit).1
    | 5 => (encodeTapeMove tr.moveWit).2
    | 6 => (encodeTapeMove tr.moveWork).1
    | 7 => (encodeTapeMove tr.moveWork).2
    | m + 8 => tr.nextState.testBit (l - 1 - m)
  else if idx < hdr + d then data.getD (idx - hdr) false
  else false

/-- Encoder `encodeSymTermProgForQk k p xIn : Fin k → Bool` for `Q_k`. -/
def encodeSymTermProgForQk (k : ℕ) (p : SymbolicTermProg) (xIn : Fin p.numIn → Bool) :
    Fin k → Bool :=
  let data := encodeSymData k p xIn
  fun idx => encodeSymProgBit k data.length p.numHid data idx.val

lemma readFinBE_encodeSymProgBit {k d h : ℕ} {data : List Bool}
    (hh : h ≤ k) (htot : symHdrLen k + d ≤ k) :
    let x : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let l := Nat.clog 2 (k + 2)
    readFinBE x l 0 = vSymTM ∧ readFinBE x l l = d ∧ readFinBE x l (2 * l) = h := by
  intro x l
  have hpow : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hv_le : vSymTM ≤ symHdrLen k := by
    unfold symHdrLen
    dsimp only
    have hmul1 : vSymTM ≤ 48 * vSymTM := by omega
    have hmul2 : 48 * vSymTM ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hv_k : vSymTM ≤ k := Nat.le_trans hv_le (by omega)
  have hl3 : 3 * l ≤ symHdrLen k := by unfold symHdrLen; dsimp only; omega
  have hv_pow : vSymTM < 2 ^ l := by omega
  have hd_pow : d < 2 ^ l := by omega
  have hh_pow : h < 2 ^ l := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply readBigEndian_encode hv_pow
    intro j hj
    dsimp only [l] at hj
    have hjk : j < k := by omega
    rw [Nat.zero_add]
    simp only [x, encodeSymProgBit, dif_pos hjk, if_pos hj]
    rfl
  · apply readBigEndian_encode hd_pow
    intro j hj
    have hjk : l + j < k := by omega
    dsimp only [l] at hj
    have h1 : ¬ Nat.clog 2 (k + 2) + j < Nat.clog 2 (k + 2) := by omega
    have h2 : Nat.clog 2 (k + 2) + j < 2 * Nat.clog 2 (k + 2) := by omega
    simp only [dif_pos hjk, x, encodeSymProgBit]
    rw [if_neg h1, if_pos h2, Nat.add_sub_cancel_left]
  · apply readBigEndian_encode hh_pow
    intro j hj
    have hjk : 2 * l + j < k := by omega
    dsimp only [l] at hj
    have h1 : ¬ 2 * Nat.clog 2 (k + 2) + j < Nat.clog 2 (k + 2) := by omega
    have h2 : ¬ 2 * Nat.clog 2 (k + 2) + j < 2 * Nat.clog 2 (k + 2) := by omega
    have h3 : 2 * Nat.clog 2 (k + 2) + j < 3 * Nat.clog 2 (k + 2) := by omega
    simp only [dif_pos hjk, x, encodeSymProgBit]
    rw [if_neg h1, if_neg h2, if_pos h3]
    congr 1; omega

/-- Structural validity predicate ensuring `MicroOp` stays within `microStride` and `symProgLen`.
-/
def MicroOp.valid (n : ℕ) : MicroOp → Bool
  | .allocReg b => b ≤ 7
  | .branchData z o => z < n && o < n
  | .jump t => t < n
  | .branchFlag _ z o => z < n && o < n
  | .branchRegZero _ z nz => z < n && nz < n
  | .copyReg src dst => regBlock src < regBlock dst
  | _ => true

lemma list_all_split {α : Type*} (p : α → Bool) (n : ℕ) (l : List α)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

lemma symProg_valid : ∀ op ∈ symProg, op.valid symProgLen = true := by
  have hlen : symProgLen = 170 := rfl
  have h1 : (symProg.take 60).all (fun op => op.valid 170) = true := rfl
  have h2 : ((symProg.drop 60).take 60).all (fun op => op.valid 170) = true := rfl
  have h3 : ((symProg.drop 60).drop 60).all (fun op => op.valid 170) = true := rfl
  have h23 : (symProg.drop 60).all (fun op => op.valid 170) = true :=
    list_all_split _ 60 _ h2 h3
  have h : symProg.all (fun op => op.valid 170) = true := list_all_split _ 60 _ h1 h23
  intro op hop
  rw [hlen]
  exact List.all_eq_true.mp h op hop

def SymNext.bound (n m : ℕ) : SymNext → Prop
  | .internal s' => s' < m
  | .jumpOp t => t < n
  | .accept => True
  | .reject => True

lemma symStep_next_ite {c : Prop} [Decidable c] {a b : SymStep} {N M : ℕ}
    (ha : a.next.bound N M) (hb : b.next.bound N M) :
    (if c then a else b).next.bound N M := by
  by_cases h : c <;> simp [h, ha, hb]

lemma symNext_ite {c : Prop} [Decidable c] {a b : SymNext} {N M : ℕ}
    (ha : a.bound N M) (hb : b.bound N M) :
    (if c then a else b).bound N M := by
  by_cases h : c <;> simp [h, ha, hb]

lemma fwdChain_next {b d s : ℕ} {wks : WorkSym} {st : SymStep}
    (h : fwdChain b d s wks = some st) :
    ∃ s', st.next = .internal s' ∧ (s' < 2 * b ∨ s' = d) := by
  unfold fwdChain at h
  by_cases h1 : s < 2 * b
  · rw [if_pos h1] at h
    by_cases h2 : s % 2 = 0
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨s + 1, rfl, by omega⟩
    · rw [if_neg h2] at h
      by_cases h3 : wks = .blank
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h
        subst h
        by_cases h4 : s + 1 = 2 * b
        · simp [h4]
        · simp [h4]; omega
      · simp only [h3, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨s, rfl, by omega⟩
  · simp [h1] at h

lemma fwdChain_bound {b d s N M : ℕ} {wks : WorkSym} {body : SymStep}
    (hb : 2 * b < M) (hd : d < M) (hbody : body.next.bound N M) :
    (match fwdChain b d s wks with
      | some st => st
      | none => body).next.bound N M := by
  cases hf : fwdChain b d s wks with
  | none => exact hbody
  | some st =>
    obtain ⟨s', hs', hbd⟩ := fwdChain_next hf
    dsimp only [SymNext.bound] at *
    rw [hs']
    omega

lemma fwdChain_shift_bound {b d s off N M : ℕ} {wks : WorkSym}
    {f : SymStep → SymStep} {body : SymStep}
    (hf : ∀ st, (f st).next =
      match st.next with | .internal x => .internal (off + x) | o => o)
    (hb : off + 2 * b < M) (hd : off + d < M) (hbody : body.next.bound N M) :
    (match fwdChain b d s wks with
      | some st => f st
      | none => body).next.bound N M := by
  cases hfc : fwdChain b d s wks with
  | none => exact hbody
  | some st =>
    obtain ⟨s', hs', hbd⟩ := fwdChain_next hfc
    dsimp only
    rw [hf st, hs']
    dsimp only [SymNext.bound]
    omega

lemma retChain_bound {off b : ℕ} {dn : SymNext} {s N M : ℕ} {wks : WorkSym}
    (hb : off + 2 * b ≤ M) (hdn : dn.bound N M) :
    (retChain off b dn s wks).next.bound N M := by
  unfold retChain
  split_ifs with h1 h2 h3
  · dsimp only [SymNext.bound]; omega
  · by_cases hs' : s + 1 = 2 * b
    · simp only [hs', ↓reduceIte]; exact hdn
    · simp only [hs', ↓reduceIte, SymNext.bound]; omega
  · dsimp only [SymNext.bound]; omega
  · exact hdn

lemma writeFlagHelper_bound {off : ℕ} {f : Fin 5} {v : Bool} {dn : SymNext} {s N M : ℕ}
    {wks : WorkSym} (hf : off + 2 * (f.val + 1) < M) (hdn : dn.bound N M) :
    (writeFlagHelper off f v dn s wks).next.bound N M := by
  unfold writeFlagHelper
  dsimp only
  by_cases h1 : s < f.val + 1
  · simp only [h1, ↓reduceIte, SymNext.bound]; omega
  rw [if_neg h1]
  by_cases h2 : s = f.val + 1
  · simp only [h2, ↓reduceIte, SymNext.bound]; omega
  rw [if_neg h2]
  by_cases h3 : s - (f.val + 1 + 1) + 1 < f.val + 1
  · simp only [h3, ↓reduceIte, SymNext.bound]; omega
  · simp only [h3, ↓reduceIte]; exact hdn

lemma symStep_mk_bound {s' N M : ℕ}
    (h : s' < M) : (SymNext.internal s').bound N M := h

lemma symStep_next_ite_ctx {c : Prop} [Decidable c] {a b : SymStep} {N M : ℕ}
    (ha : c → a.next.bound N M) (hb : ¬ c → b.next.bound N M) :
    (if c then a else b).next.bound N M := by
  by_cases h : c <;> simp [h, ha, hb]

lemma symNext_ite_ctx {c : Prop} [Decidable c] {a b : SymNext} {N M : ℕ}
    (ha : c → a.bound N M) (hb : ¬ c → b.bound N M) :
    (if c then a else b).bound N M := by
  by_cases h : c <;> simp [h, ha, hb]

lemma copyReg_next_bound {opIdx s : ℕ} {src dst : Fin 7} {wks : WorkSym}
    (_hs : s < microStride) (hlt : regBlock src < regBlock dst) (hopIdx : opIdx + 1 < symProgLen) :
    (microStep opIdx (.copyReg src dst) s .leftEnd .leftEnd wks).next.bound
      symProgLen microStride := by
  have hbs : regBlock src ≤ 7 := by unfold regBlock; split_ifs <;> have := src.isLt <;> omega
  have hbd : regBlock dst ≤ 7 := by unfold regBlock; split_ifs <;> have := dst.isLt <;> omega
  dsimp only [microStep]
  refine fwdChain_bound (by change 2 * regBlock src < 256; omega)
    (by change 2 * regBlock src < 256; omega) ?_
  set s1 := 2 * regBlock src
  set d := regBlock dst - regBlock src
  set c1 := s1 + 4 + 2 * d
  set c2 := c1 + 4 + 2 * d
  by_cases hs1 : s = s1
  · simp only [hs1, ↓reduceIte, SymNext.bound]; change s1 + 1 < 256; omega
  rw [if_neg hs1]
  by_cases hs2 : s = s1 + 1
  · simp only [hs2, ↓reduceIte, SymNext.bound]; change s1 + 1 + 1 < 256; omega
  rw [if_neg hs2]
  by_cases hs3 : s = s1 + 2
  · simp only [hs3, ↓reduceIte, SymNext.bound]; change s1 + 2 + 1 < 256; omega
  rw [if_neg hs3]
  by_cases hs4 : s = s1 + 3
  · simp only [hs4, ↓reduceIte, SymNext.bound]; change s1 + 3 + 1 < 256; omega
  rw [if_neg hs4]
  by_cases hsc1 : s < c1
  · rw [if_pos hsc1]
    exact fwdChain_shift_bound (fun _ => rfl) (by change s1 + 4 + 2 * d < 256; omega)
      (by change s1 + 4 + 2 * d < 256; omega)
      (by dsimp only [SymNext.bound]; change c1 < 256; omega)
  rw [if_neg hsc1]
  by_cases hc10 : s = c1
  · simp only [hc10, ↓reduceIte, SymNext.bound]; change c1 + 1 < 256; omega
  rw [if_neg hc10]
  by_cases hc11 : s = c1 + 1
  · simp only [hc11, ↓reduceIte, SymNext.bound]; change c1 + 1 + 1 < 256; omega
  rw [if_neg hc11]
  by_cases hc12 : s = c1 + 2
  · simp only [hc12, ↓reduceIte, SymNext.bound]; change c1 + 2 + 1 < 256; omega
  rw [if_neg hc12]
  by_cases hc13 : s = c1 + 3
  · simp only [hc13, ↓reduceIte, SymNext.bound]; change c1 + 3 + 1 < 256; omega
  rw [if_neg hc13]
  by_cases hsc2 : s < c2
  · rw [if_pos hsc2]
    exact retChain_bound (by change c1 + 4 + 2 * d ≤ 256; omega)
      (by dsimp only [SymNext.bound]; change c2 < 256; omega)
  rw [if_neg hsc2]
  set c30 := c2 + 10
  set w0 := c30 + 2 * (d - 1)
  set c31 := w0 + 6
  set w1 := c31 + 2 * (d - 1)
  set adv := w1 + 6
  set doneSt := adv + 2 + 2 * d
  by_cases hsc30 : s < c30
  · have hoff : s - c2 = 0 ∨ s - c2 = 1 ∨ s - c2 = 2 ∨ s - c2 = 3 ∨ s - c2 = 4 ∨
        s - c2 = 5 ∨ s - c2 = 6 ∨ s - c2 = 7 ∨ s - c2 = 8 ∨ s - c2 = 9 := by omega
    rcases hoff with h | h | h | h | h | h | h | h | h | h <;>
      · simp only [h, ↓reduceIte, Nat.reduceEqDiff]
        try (apply symStep_next_ite <;> (dsimp only [SymNext.bound]; change _ < 256; omega))
        try (dsimp only [SymNext.bound]; change _ < 256; omega)
  have hc2_ge10 : c2 + 10 ≤ s := by omega
  have hne10 : ∀ j < 10, s - c2 ≠ j := fun j hj => by omega
  rw [if_neg (hne10 0 (by decide)), if_neg (hne10 1 (by decide)),
    if_neg (hne10 2 (by decide)), if_neg (hne10 3 (by decide)),
    if_neg (hne10 4 (by decide)), if_neg (hne10 5 (by decide)),
    if_neg (hne10 6 (by decide)), if_neg (hne10 7 (by decide)),
    if_neg (hne10 8 (by decide)), if_neg (hne10 9 (by decide))]
  by_cases hsw0 : s < w0
  · rw [if_pos hsw0]
    exact fwdChain_shift_bound (N := symProgLen) (M := microStride) (fun _ => rfl)
      (by change c30 + 2 * (d - 1) < 256; omega)
      (by change c30 + 2 * (d - 1) < 256; omega)
      (by dsimp only [SymNext.bound]; change w0 < 256; omega)
  by_cases hsc31 : s < c31
  · rw [if_neg hsw0, if_pos hsc31]
    have hk : s - w0 = 0 ∨ s - w0 = 1 ∨ s - w0 = 2 ∨ s - w0 = 3 ∨ s - w0 = 4 ∨ s - w0 = 5 := by
      omega
    rcases hk with h | h | h | h | h | h <;>
      · simp only [h, ↓reduceIte, Nat.reduceEqDiff]
        try (apply symStep_next_ite <;> (dsimp only [SymNext.bound]; change _ < 256; omega))
        try (dsimp only [SymNext.bound]; change _ < 256; omega)
  by_cases hsw1 : s < w1
  · rw [if_neg hsw0, if_neg hsc31, if_pos hsw1]
    exact fwdChain_shift_bound (N := symProgLen) (M := microStride) (fun _ => rfl)
      (by change c31 + 2 * (d - 1) < 256; omega)
      (by change c31 + 2 * (d - 1) < 256; omega)
      (by dsimp only [SymNext.bound]; change w1 < 256; omega)
  by_cases hsadv : s < adv
  · rw [if_neg hsw0, if_neg hsc31, if_neg hsw1, if_pos hsadv]
    have hk : s - w1 = 0 ∨ s - w1 = 1 ∨ s - w1 = 2 ∨ s - w1 = 3 ∨ s - w1 = 4 ∨ s - w1 = 5 := by
      omega
    rcases hk with h | h | h | h | h | h <;>
      · simp only [h, ↓reduceIte, Nat.reduceEqDiff]
        try (apply symStep_next_ite <;> (dsimp only [SymNext.bound]; change _ < 256; omega))
        try (dsimp only [SymNext.bound]; change _ < 256; omega)
  by_cases hsdone : s < doneSt
  · rw [if_neg hsw0, if_neg hsc31, if_neg hsw1, if_neg hsadv, if_pos hsdone]
    by_cases ha0 : s = adv
    · simp only [ha0, ↓reduceIte, SymNext.bound]; change adv + 1 < 256; omega
    rw [if_neg ha0]
    by_cases ha1 : s = adv + 1
    · simp only [ha1, ↓reduceIte]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg ha1]
    exact retChain_bound (N := symProgLen) (M := microStride)
      (by change adv + 2 + 2 * d ≤ 256; omega)
      (by dsimp only [SymNext.bound]; change c2 < 256; omega)
  · rw [if_neg hsw0, if_neg hsc31, if_neg hsw1, if_neg hsadv, if_neg hsdone,
      if_neg (by omega), if_neg (by omega)]
    exact retChain_bound (N := symProgLen) (M := microStride) (dn := .jumpOp (opIdx + 1))
      (by change doneSt + 2 * (regBlock dst + 1) ≤ 256; omega) hopIdx

lemma addR3ToR0_next_bound {opIdx s : ℕ} {wks : WorkSym}
    (hs : s < microStride) (hopIdx : opIdx + 1 < symProgLen) :
    (microStep opIdx .addR3ToR0 s .leftEnd .leftEnd wks).next.bound
      symProgLen microStride := by
  dsimp only [microStep]
  refine fwdChain_bound (by decide) (by decide) ?_
  by_cases h1 : s < 8
  · rw [if_pos h1]
    exact fwdChain_shift_bound (N := symProgLen) (M := microStride)
      (fun _ => rfl) (by decide) (by decide) (by dsimp only [SymNext.bound]; decide)
  rw [if_neg h1]
  by_cases h2 : s = 8
  · rw [if_pos h2]; exact symStep_mk_bound (by decide)
  rw [if_neg h2]
  by_cases h3 : s = 9
  · rw [if_pos h3]; exact symStep_mk_bound (by decide)
  rw [if_neg h3]
  by_cases h4 : s < 18
  · rw [if_pos h4]
    exact fwdChain_shift_bound (N := symProgLen) (M := microStride)
      (fun _ => rfl) (by decide) (by decide) (by dsimp only [SymNext.bound]; decide)
  rw [if_neg h4]
  by_cases h5 : s = 18
  · rw [if_pos h5]; exact symStep_mk_bound (by decide)
  rw [if_neg h5]
  by_cases h6 : s = 19
  · rw [if_pos h6]; exact symStep_mk_bound (by decide)
  rw [if_neg h6]
  by_cases h7 : s < 30
  · rw [if_pos h7]
    exact retChain_bound (N := symProgLen) (M := microStride)
      (by decide) (by dsimp only [SymNext.bound]; decide)
  rw [if_neg h7]
  by_cases h8 : s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33
  · rcases h8 with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, SymNext.bound]; decide
    · simp only [show ¬ (31 : ℕ) = 30 by decide, ↓reduceIte, SymNext.bound]; decide
    · simp only [show ¬ (32 : ℕ) = 30 by decide, show ¬ (32 : ℕ) = 31 by decide, ↓reduceIte]
      apply symStep_next_ite <;> (apply symStep_mk_bound; decide)
    · simp only [show ¬ (33 : ℕ) = 30 by decide, show ¬ (33 : ℕ) = 31 by decide,
        show ¬ (33 : ℕ) = 32 by decide, ↓reduceIte]
      apply symStep_next_ite <;> (apply symStep_mk_bound; decide)
  have hge34 : 34 ≤ s := by omega
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases h9 : s ≤ 37
  · rw [if_pos h9]
    apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
  rw [if_neg h9]
  by_cases h10 : s ≤ 41
  · rw [if_pos h10]; apply symStep_mk_bound; change _ < 256; omega
  rw [if_neg h10]
  by_cases h11 : s ≤ 45
  · rw [if_pos h11]
    apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
  rw [if_neg h11]
  by_cases h12 : s ≤ 49
  · rw [if_pos h12]
    apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
  rw [if_neg h12]
  by_cases h13 : s < 82
  · rw [if_pos h13]
    have hcb : (s - 50) / 8 < 4 := by omega
    exact fwdChain_shift_bound (fun _ => rfl)
      (by change 50 + 8 * ((s - 50) / 8) + 8 < 256; omega)
      (by change 50 + 8 * ((s - 50) / 8) + (32 - (s - 50) / 8) < 256; omega)
      (by dsimp only [SymNext.bound]; change 82 + 7 * ((s - 50) / 8) < 256; omega)
  rw [if_neg h13]
  by_cases h14 : s < 110
  · rw [if_pos h14]
    have hk : (s - 82) % 7 = 0 ∨ (s - 82) % 7 = 1 ∨ (s - 82) % 7 = 2 ∨
        (s - 82) % 7 = 3 ∨ (s - 82) % 7 = 4 ∨ (s - 82) % 7 = 5 ∨ (s - 82) % 7 = 6 := by omega
    rcases hk with hk | hk | hk | hk | hk | hk | hk <;>
      · simp only [hk, ↓reduceIte, Nat.reduceEqDiff]
        try (apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega))
        try (apply symStep_mk_bound; change _ < 256; (try split_ifs) <;> omega)
  rw [if_neg h14]
  by_cases h110 : s = 110
  · rw [if_pos h110]; exact symStep_mk_bound (by decide)
  rw [if_neg h110]
  by_cases h111 : s = 111
  · rw [if_pos h111]; exact symStep_mk_bound (by decide)
  rw [if_neg h111]
  by_cases h112 : s = 112
  · rw [if_pos h112]; apply symStep_next_ite <;> (refine symStep_mk_bound ?_; decide)
  rw [if_neg h112]
  by_cases h113 : s = 113
  · rw [if_pos h113]; apply symStep_next_ite <;> (refine symStep_mk_bound ?_; decide)
  rw [if_neg h113]
  by_cases h114 : s = 114
  · rw [if_pos h114]; apply symStep_next_ite <;> (dsimp only [SymNext.bound, microStride]; decide)
  rw [if_neg h114]
  by_cases h115 : s = 115
  · rw [if_pos h115]; apply symStep_next_ite <;> (dsimp only [SymNext.bound, microStride]; decide)
  rw [if_neg h115]
  by_cases h124 : s < 124
  · rw [if_pos h124]
    refine retChain_bound (N := symProgLen) (M := microStride) ?_ ?_
    · decide
    · dsimp only [SymNext.bound]; decide
  rw [if_neg h124]
  by_cases h138 : s < 138
  · rw [if_pos h138]
    refine retChain_bound (N := symProgLen) (M := microStride) ?_ ?_
    · decide
    · exact hopIdx
  rw [if_neg h138]
  refine retChain_bound (N := symProgLen) (M := microStride) ?_ ?_
  · decide
  · dsimp only [SymNext.bound]; decide

lemma appendLibWireFromB1_next_bound {opIdx s : ℕ} (hopIdx : opIdx + 1 < symProgLen)
    (ds ws : TapeSym) (wks : WorkSym) :
    (microStep opIdx .appendLibWireFromB1 s ds ws wks).next.bound symProgLen microStride := by
  dsimp only [microStep]
  by_cases hs13 : s < 13
  · rw [if_pos hs13]
    have hcases : s < 4 ∨ s = 4 ∨ (4 < s ∧ s < 9) ∨ (9 ≤ s ∧ s < 13) := by omega
    rcases hcases with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h]; apply symStep_mk_bound; change s + 1 < 256; omega
    · rw [if_neg (by omega), if_pos h]; apply symStep_mk_bound; split_ifs <;> decide
    · rw [if_neg (by omega), if_neg (by omega), if_pos h2]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
  rw [if_neg hs13]
  by_cases hs55 : s < 55
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hs55]
    refine fwdChain_shift_bound (N := symProgLen) (M := microStride)
      (fun _ => rfl) (by decide) (by decide) ?_
    by_cases ht0 : s - 13 - 18 = 0
    · rw [if_pos ht0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg ht0]
    by_cases ht1 : s - 13 - 18 = 1
    · rw [if_pos ht1]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg ht1]
    by_cases ht2 : s - 13 - 18 = 2
    · rw [if_pos ht2]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg ht2]
    exact retChain_bound (N := symProgLen) (M := microStride) (by decide) hopIdx
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hs55]
    refine fwdChain_shift_bound (N := symProgLen) (M := microStride)
      (fun _ => rfl) (by decide) (by decide) ?_
    by_cases ht0 : s - 55 - 18 = 0
    · rw [if_pos ht0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg ht0]
    by_cases ht1 : s - 55 - 18 = 1
    · rw [if_pos ht1]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg ht1]
    by_cases ht2 : s - 55 - 18 = 2
    · rw [if_pos ht2]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg ht2]
    exact retChain_bound (N := symProgLen) (M := microStride) (by decide) hopIdx

lemma readLastLibWireToB1_next_bound {opIdx s : ℕ} (hopIdx : opIdx + 1 < symProgLen)
    (ds ws : TapeSym) (wks : WorkSym) :
    (microStep opIdx .readLastLibWireToB1 s ds ws wks).next.bound symProgLen microStride := by
  dsimp only [microStep]
  refine fwdChain_bound (by decide) (by decide) ?_
  by_cases h18 : s < 18
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact retChain_bound (N := symProgLen) (M := microStride) (dn := .internal 61)
      (by decide) (by dsimp only [SymNext.bound]; decide)
  by_cases h43 : s < 43
  · by_cases h25 : s < 25
    · have hcases : s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [↓reduceIte, Nat.reduceEqDiff]
          try (apply symStep_next_ite <;> (refine symStep_mk_bound ?_; decide))
          try (refine symStep_mk_bound ?_; decide)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h43]
      exact retChain_bound (N := symProgLen) (M := microStride) (dn := .internal 61)
        (by decide) (by dsimp only [SymNext.bound]; decide)
  by_cases h61 : s < 61
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h43, if_pos h61]
    exact retChain_bound (N := symProgLen) (M := microStride) (dn := .internal 70)
      (by decide) (by dsimp only [SymNext.bound]; decide)
  by_cases h70 : s < 70
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h43, if_neg h61,
      if_pos h70]
    exact writeFlagHelper_bound (by decide) hopIdx
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h43, if_neg h61,
      if_neg h70]
    exact writeFlagHelper_bound (by decide) hopIdx

lemma evalGateTT_next_bound {opIdx s : ℕ} (hopIdx : opIdx + 1 < symProgLen)
    (ds ws : TapeSym) (wks : WorkSym) :
    (microStep opIdx .evalGateTT s ds ws wks).next.bound symProgLen microStride := by
  dsimp only [microStep]
  by_cases h4 : s < 4
  · rw [if_pos h4]; apply symStep_mk_bound; change s + 1 < 256; omega
  rw [if_neg h4]
  by_cases h4e : s = 4
  · rw [if_pos h4e]; apply symStep_mk_bound; split_ifs <;> decide
  rw [if_neg h4e]
  by_cases h5 : s = 5
  · rw [if_pos h5]; apply symStep_mk_bound; split_ifs <;> decide
  rw [if_neg h5]
  by_cases h6 : s = 6
  · rw [if_pos h6]; apply symStep_mk_bound; split_ifs <;> decide
  rw [if_neg h6]
  by_cases h23 : s < 23
  · rw [if_pos h23]
    by_cases hstep : (s - 7) % 4 < 3
    · rw [if_pos hstep]
      by_cases heq : (s - 7) % 4 = (s - 7) / 4
      · rw [if_pos heq]; apply symStep_mk_bound
        change _ < 256; split_ifs <;> omega
      · rw [if_neg heq]; apply symStep_mk_bound; change s + 1 < 256; omega
    · rw [if_neg hstep]
      by_cases hidx : (s - 7) / 4 = 3
      · rw [if_pos hidx]; apply symStep_mk_bound; split_ifs <;> decide
      · rw [if_neg hidx]; exact symStep_mk_bound (by decide)
  rw [if_neg h23]
  by_cases h26 : s < 26
  · rw [if_pos h26]
    apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
  rw [if_neg h26]
  by_cases h26e : s = 26
  · rw [if_pos h26e]; apply symStep_mk_bound; decide
  rw [if_neg h26e]
  by_cases h31 : s < 31
  · rw [if_pos h31]
    by_cases h30 : s < 30
    · rw [if_pos h30]; apply symStep_mk_bound; change s + 1 < 256; omega
    · rw [if_neg h30]; exact hopIdx
  rw [if_neg h31]
  by_cases h34 : s = 34
  · rw [if_pos h34]; apply symStep_mk_bound; decide
  rw [if_neg h34]
  by_cases h38 : s < 38
  · rw [if_pos h38]; apply symStep_mk_bound; change s + 1 < 256; omega
  · rw [if_neg h38]; exact hopIdx

lemma microStep_next_bound {opIdx : ℕ} {op : MicroOp} {s : ℕ} (hs : s < microStride)
    (hop : op.valid symProgLen = true) (hopIdx : opIdx + 1 < symProgLen)
    (ds ws : TapeSym) (wks : WorkSym) :
    (microStep opIdx op s ds ws wks).next.bound symProgLen microStride := by
  cases op with
  | initStart => exact hopIdx
  | initFlags =>
    dsimp only [microStep]
    by_cases h0 : s = 0
    · rw [if_pos h0]; exact symStep_mk_bound (by decide)
    rw [if_neg h0]
    by_cases h5 : s ≤ 5
    · rw [if_pos h5]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h5]
    exact retChain_bound (by decide) hopIdx
  | allocReg b =>
    have hb : b ≤ 7 := by simpa [MicroOp.valid] using hop
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * b < 256; omega) (by change 2 * b < 256; omega) ?_
    by_cases h0 : s - 2 * b = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - 2 * b = 1
    · rw [if_pos h1]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h1]
    by_cases h2 : s - 2 * b = 2
    · rw [if_pos h2]; apply symStep_mk_bound; change s - 1 < 256; omega
    rw [if_neg h2]
    by_cases h3 : s - 2 * b = 3
    · rw [if_pos h3]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h3]
    exact retChain_bound (by change 2 * b + 4 + 2 * (b + 1) ≤ 256; omega) hopIdx
  | skipUnaryL =>
    dsimp only [microStep]
    exact symStep_next_ite (symStep_mk_bound (by decide)) hopIdx
  | rewindToTrie =>
    dsimp only [microStep]
    by_cases h0 : s = 0
    · rw [if_pos h0]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h0]
    by_cases h1 : s = 1
    · rw [if_pos h1]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h1]
    refine fwdChain_shift_bound (N := symProgLen) (M := microStride) (off := 2)
      (fun st => by cases st.next <;> simp [Nat.add_comm]) (by decide) (by decide) ?_
    have hcases : s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 ∨
        (s ≠ 14 ∧ s ≠ 15 ∧ s ≠ 16 ∧ s ≠ 17 ∧ s ≠ 18) := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | ⟨a, b, c, d, e⟩
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte, Nat.reduceEqDiff]
      apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte, Nat.reduceEqDiff]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte, Nat.reduceEqDiff]
      apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte, Nat.reduceEqDiff]; exact symStep_mk_bound (by decide)
    · rw [if_neg a, if_neg b, if_neg c, if_neg d, if_neg e]
      refine retChain_bound ?_ ?_; · decide
      · exact hopIdx
  | skipL =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h12 : s = 12
    · rw [if_pos h12]; exact symStep_mk_bound (by decide)
    rw [if_neg h12]
    by_cases h13 : s = 13
    · rw [if_pos h13]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h13]
    by_cases h14 : s = 14
    · rw [if_pos h14]; exact symStep_mk_bound (by decide)
    rw [if_neg h14]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | skipTrieNode =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h12 : s = 12
    · rw [if_pos h12]; exact symStep_mk_bound (by decide)
    rw [if_neg h12]
    by_cases h13 : s = 13
    · rw [if_pos h13]; exact symStep_mk_bound (by decide)
    rw [if_neg h13]
    by_cases h14 : s = 14
    · rw [if_pos h14]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h14]
    by_cases h15 : s = 15
    · rw [if_pos h15]; exact symStep_mk_bound (by decide)
    rw [if_neg h15]
    by_cases h16 : s = 16
    · rw [if_pos h16]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | skipTrie =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h12 : s = 12
    · rw [if_pos h12]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h12]
    by_cases h13 : s = 13
    · rw [if_pos h13]; exact symStep_mk_bound (by decide)
    rw [if_neg h13]
    by_cases h14 : s = 14
    · rw [if_pos h14]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h14]
    by_cases h15 : s = 15
    · rw [if_pos h15]; exact symStep_mk_bound (by decide)
    rw [if_neg h15]
    by_cases h16 : s = 16
    · rw [if_pos h16]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | skipLibCkt =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h12 : s = 12
    · rw [if_pos h12]; exact symStep_mk_bound (by decide)
    rw [if_neg h12]
    by_cases h13 : s = 13
    · rw [if_pos h13]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h13]
    by_cases h14 : s = 14
    · rw [if_pos h14]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h14]
    by_cases h15 : s = 15
    · rw [if_pos h15]; exact symStep_mk_bound (by decide)
    rw [if_neg h15]
    by_cases h16 : s = 16
    · rw [if_pos h16]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h20 : s ≤ 20
    · rw [if_pos h20]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    exact retChain_bound (by decide) hopIdx
  | skipLib =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h12 : s = 12
    · rw [if_pos h12]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h12]
    by_cases h13 : s = 13
    · rw [if_pos h13]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h13]
    by_cases h14 : s = 14
    · rw [if_pos h14]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h14]
    by_cases h15 : s = 15
    · rw [if_pos h15]; exact symStep_mk_bound (by decide)
    rw [if_neg h15]
    by_cases h16 : s = 16
    · rw [if_pos h16]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h20 : s ≤ 20
    · rw [if_pos h20]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    exact retChain_bound (by decide) hopIdx
  | moveDataRight => exact hopIdx
  | branchData z o =>
    simp only [MicroOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hop
    exact symNext_ite hop.2 hop.1
  | jump t =>
    simpa [MicroOp.valid, microStep, SymNext.bound] using hop
  | setFlag f v =>
    have hf : 0 + 2 * (f.val + 1) < microStride := by
      have := f.isLt; change 0 + 2 * (f.val + 1) < 256; omega
    exact writeFlagHelper_bound hf hopIdx
  | readFlagFromData f =>
    have hf : 0 + 2 * (f.val + 1) < microStride := by
      have := f.isLt; change 0 + 2 * (f.val + 1) < 256; omega
    dsimp only [microStep]
    apply symStep_next_ite <;> exact writeFlagHelper_bound hf hopIdx
  | branchFlag f z o =>
    simp only [MicroOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hop
    have hf : f.val < 5 := f.isLt
    dsimp only [microStep]
    by_cases h1 : s < f.val + 1
    · rw [if_pos h1]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h1]
    by_cases h2 : s = f.val + 1
    · rw [if_pos h2]; apply symStep_mk_bound; change _ < 256; split_ifs <;> omega
    rw [if_neg h2]
    by_cases h3 : s = f.val + 1 + 1
    · rw [if_pos h3]
      apply symStep_next_ite
      · exact hop.1
      · apply symStep_mk_bound; change f.val + 1 + 1 < 256; omega
    rw [if_neg h3]
    apply symStep_next_ite
    · exact hop.2
    · apply symStep_mk_bound; change f.val + 1 + 2 < 256; omega
  | readReg r =>
    have hb : regBlock r ≤ 7 := by unfold regBlock; split_ifs <;> have := r.isLt <;> omega
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * regBlock r < 256; omega)
      (by change 2 * regBlock r < 256; omega) ?_
    by_cases h0 : s - 2 * regBlock r = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - 2 * regBlock r = 1
    · rw [if_pos h1]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h1]
    by_cases h2 : s - 2 * regBlock r = 2
    · rw [if_pos h2]; apply symStep_mk_bound; change s - 1 < 256; omega
    rw [if_neg h2]
    exact retChain_bound (by change 2 * regBlock r + 3 + 2 * (regBlock r + 1) ≤ 256; omega)
      hopIdx
  | zeroReg r =>
    have hb : regBlock r ≤ 7 := by unfold regBlock; split_ifs <;> have := r.isLt <;> omega
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * regBlock r < 256; omega)
      (by change 2 * regBlock r < 256; omega) ?_
    by_cases h0 : s - 2 * regBlock r = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - 2 * regBlock r = 1
    · rw [if_pos h1]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h1]
    exact retChain_bound (by change 2 * regBlock r + 2 + 2 * (regBlock r + 1) ≤ 256; omega)
      hopIdx
  | incReg r =>
    have hb : regBlock r ≤ 7 := by unfold regBlock; split_ifs <;> have := r.isLt <;> omega
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * (regBlock r + 1) < 256; omega)
      (by change 2 * regBlock r + 2 < 256; omega) ?_
    by_cases h0 : s - (2 * regBlock r + 2) = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - (2 * regBlock r + 2) = 1
    · rw [if_pos h1]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h1]
    by_cases h2 : s - (2 * regBlock r + 2) = 2
    · rw [if_pos h2]
      repeat (apply symStep_next_ite <;> try (apply symStep_mk_bound; change _ < 256; omega))
    rw [if_neg h2]
    by_cases h3 : s - (2 * regBlock r + 2) = 3
    · rw [if_pos h3]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h3]
    by_cases h4 : s - (2 * regBlock r + 2) = 4
    · rw [if_pos h4]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h4]
    exact retChain_bound (by change 2 * regBlock r + 7 + 2 * regBlock r ≤ 256; omega) hopIdx
  | decReg r =>
    have hb : regBlock r ≤ 7 := by unfold regBlock; split_ifs <;> have := r.isLt <;> omega
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * (regBlock r + 1) < 256; omega)
      (by change 2 * regBlock r + 2 < 256; omega) ?_
    by_cases h0 : s - (2 * regBlock r + 2) = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - (2 * regBlock r + 2) = 1
    · rw [if_pos h1]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h1]
    by_cases h2 : s - (2 * regBlock r + 2) = 2
    · rw [if_pos h2]
      repeat (apply symStep_next_ite <;> try (apply symStep_mk_bound; change _ < 256; omega))
    rw [if_neg h2]
    by_cases h3 : s - (2 * regBlock r + 2) = 3
    · rw [if_pos h3]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h3]
    by_cases h4 : s - (2 * regBlock r + 2) = 4
    · rw [if_pos h4]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h4]
    exact retChain_bound (by change 2 * regBlock r + 7 + 2 * regBlock r ≤ 256; omega) hopIdx
  | branchRegZero r z nz =>
    simp only [MicroOp.valid, Bool.and_eq_true, decide_eq_true_eq] at hop
    have hb : regBlock r ≤ 7 := by unfold regBlock; split_ifs <;> have := r.isLt <;> omega
    dsimp only [microStep]
    refine fwdChain_bound (by change 2 * regBlock r < 256; omega)
      (by change 2 * regBlock r < 256; omega) ?_
    by_cases h0 : s - 2 * regBlock r = 0
    · rw [if_pos h0]; apply symStep_mk_bound; change s + 1 < 256; omega
    rw [if_neg h0]
    by_cases h1 : s - 2 * regBlock r = 1
    · rw [if_pos h1]
      repeat (apply symStep_next_ite <;> try (apply symStep_mk_bound; change _ < 256; omega))
    rw [if_neg h1]
    by_cases h2 : s - 2 * regBlock r = 2
    · rw [if_pos h2]; apply symStep_mk_bound; change s - 1 < 256; omega
    rw [if_neg h2]
    by_cases h3 : s - 2 * regBlock r = 3
    · rw [if_pos h3]
      apply symStep_next_ite <;> (apply symStep_mk_bound; change _ < 256; omega)
    rw [if_neg h3]
    by_cases h4 : s - 2 * regBlock r ≤ 4 + 2 * (regBlock r + 1)
    · rw [if_pos h4]
      exact retChain_bound
        (by change 2 * regBlock r + 4 + 2 * (regBlock r + 1) ≤ 256; omega) hop.1
    · rw [if_neg h4]
      exact retChain_bound
        (by change 2 * regBlock r + 5 + 2 * (regBlock r + 1) + 2 * (regBlock r + 1) ≤ 256; omega)
        hop.2
  | copyReg src dst =>
    exact copyReg_next_bound hs (by simpa [MicroOp.valid] using hop) hopIdx
  | addR3ToR0 =>
    exact addR3ToR0_next_bound hs hopIdx
  | loadXInToBase =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | appendWitBitToBase =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    by_cases h22 : s = 22
    · rw [if_pos h22]; exact symStep_mk_bound (by decide)
    rw [if_neg h22]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | finishBaseTail =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | initBaseMark =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    by_cases h22 : s = 22
    · rw [if_pos h22]; exact symStep_mk_bound (by decide)
    rw [if_neg h22]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | advanceBaseMark =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | readMarkedBaseToB1 =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    by_cases h38 : s < 38
    · rw [if_pos h38]
      refine retChain_bound ?_ ?_; · decide
      · dsimp only [SymNext.bound]; decide
    rw [if_neg h38]
    by_cases h54 : s < 54
    · rw [if_pos h54]
      refine retChain_bound ?_ ?_; · decide
      · dsimp only [SymNext.bound]; decide
    rw [if_neg h54]
    by_cases h63 : s < 63
    · rw [if_pos h63]; exact writeFlagHelper_bound (by decide) hopIdx
    · rw [if_neg h63]; exact writeFlagHelper_bound (by decide) hopIdx
  | clearBaseMarks =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h16 : s = 16
    · rw [if_pos h16]; exact symStep_mk_bound (by decide)
    rw [if_neg h16]
    by_cases h17 : s = 17
    · rw [if_pos h17]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h17]
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | initLibMark =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | advanceLibMark =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    by_cases h22 : s = 22
    · rw [if_pos h22]; exact symStep_mk_bound (by decide)
    rw [if_neg h22]
    by_cases h23 : s = 23
    · rw [if_pos h23]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h23]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | readMarkedLibToFlag f =>
    have hf : 2 * (f.val + 1) < microStride := by
      have := f.isLt; change 2 * (f.val + 1) < 256; omega
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    by_cases h21 : s = 21
    · rw [if_pos h21]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h21]
    by_cases h22 : s = 22
    · rw [if_pos h22]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h22]
    by_cases h23 : s = 23
    · rw [if_pos h23]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h23]
    by_cases h42 : s < 42
    · rw [if_pos h42]
      refine retChain_bound ?_ ?_; · decide
      · dsimp only [SymNext.bound]; decide
    rw [if_neg h42]
    by_cases h60 : s < 60
    · rw [if_pos h60]
      refine retChain_bound ?_ ?_; · decide
      · dsimp only [SymNext.bound]; decide
    rw [if_neg h60]
    by_cases h71 : s < 71
    · rw [if_pos h71]
      exact writeFlagHelper_bound (by change 60 + 2 * (f.val + 1) < 256; omega) hopIdx
    · rw [if_neg h71]
      exact writeFlagHelper_bound (by change 71 + 2 * (f.val + 1) < 256; omega) hopIdx
  | clearLibMarks =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h18 : s = 18
    · rw [if_pos h18]; exact symStep_mk_bound (by decide)
    rw [if_neg h18]
    by_cases h19 : s = 19
    · rw [if_pos h19]; apply symStep_next_ite <;> exact symStep_mk_bound (by decide)
    rw [if_neg h19]
    by_cases h20 : s = 20
    · rw [if_pos h20]; exact symStep_mk_bound (by decide)
    rw [if_neg h20]
    refine retChain_bound ?_ ?_; · decide
    · exact hopIdx
  | appendLibWireFromB1 => exact appendLibWireFromB1_next_bound hopIdx ds ws wks
  | readLastLibWireToB1 => exact readLastLibWireToB1_next_bound hopIdx ds ws wks
  | clearLibWires =>
    dsimp only [microStep]
    refine fwdChain_bound (by decide) (by decide) ?_
    by_cases h18 : s < 18
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact retChain_bound (N := symProgLen) (M := microStride) (dn := .jumpOp (opIdx + 1))
        (by decide) hopIdx
    by_cases h21 : s < 21
    · have hcases : s = 18 ∨ s = 19 ∨ s = 20 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        · simp only [↓reduceIte, Nat.reduceEqDiff]
          try (apply symStep_next_ite <;> (refine symStep_mk_bound ?_; decide))
          try (refine symStep_mk_bound ?_; decide)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact retChain_bound (N := symProgLen) (M := microStride) (dn := .jumpOp (opIdx + 1))
        (by decide) hopIdx
  | evalGateTT => exact evalGateTT_next_bound hopIdx ds ws wks
  | initOpAccFromIsXor =>
    dsimp only [microStep]
    have hcases : s < 3 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ 8 ≤ s := by omega
    rcases hcases with h | rfl | rfl | rfl | rfl | rfl | h
    · rw [if_pos h]; apply symStep_mk_bound; change s + 1 < 256; omega
    · simp only [↓reduceIte]
      apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      exact hopIdx
  | combineOpAcc =>
    dsimp only [microStep]
    have hcases : s < 2 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
        s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ 14 ≤ s := by omega
    rcases hcases with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        h
    · rw [if_pos h]; apply symStep_mk_bound; change s + 1 < 256; omega
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact hopIdx
  | xorProgAcc =>
    dsimp only [microStep]
    have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ 6 ≤ s := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | h
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; apply symStep_mk_bound; split_ifs <;> decide
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · simp only [↓reduceIte]; exact symStep_mk_bound (by decide)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      exact hopIdx
  | haltAccept => trivial
  | haltReject => trivial

lemma symTrans_nextState_lt {q : ℕ} (hq : q < vSymTM) (ds ws : TapeSym)
    (wks : WorkSym) : (symTrans q ds ws wks).nextState < vSymTM + 2 := by
  unfold symTrans
  dsimp only
  set opIdx := q / microStride
  set s := q % microStride
  have hv : vSymTM = symProgLen * microStride := rfl
  have hm : microStride = 256 := rfl
  have hlen : symProgLen = 170 := rfl
  have hm0 : 0 < microStride := by rw [hm]; decide
  have hopIdx : opIdx < symProgLen := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hs : s < microStride := Nat.mod_lt q hm0
  have hmem : symProg.getD opIdx .haltReject ∈ symProg := by
    have hlt : opIdx < symProg.length := hopIdx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hop_valid := symProg_valid _ hmem
  by_cases hop_halt : opIdx = 169
  · have hlast : symProg.getD 169 .haltReject = .haltReject := rfl
    rw [hop_halt, hlast]
    dsimp only [microStep]
    omega
  · have hopIdx1 : opIdx + 1 < symProgLen := by
      have : opIdx < 170 := by rw [← hlen]; exact hopIdx
      rw [hlen]; omega
    have hb := microStep_next_bound hs hop_valid hopIdx1 ds ws wks
    cases hnx : (microStep opIdx (symProg.getD opIdx .haltReject) s ds ws wks).next with
    | internal s' =>
      rw [hnx] at hb
      dsimp only [SymNext.bound] at hb
      dsimp only
      have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hopIdx
      have h2 : (opIdx + 1) * microStride ≤ symProgLen * microStride :=
        Nat.mul_le_mul_right _ h1
      have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
        Nat.succ_mul _ _
      rw [hv]; omega
    | jumpOp t =>
      rw [hnx] at hb
      dsimp only [SymNext.bound] at hb
      dsimp only
      have h1 : t + 1 ≤ symProgLen := Nat.succ_le_of_lt hb
      have h2 : (t + 1) * microStride ≤ symProgLen * microStride :=
        Nat.mul_le_mul_right _ h1
      have h3 : (t + 1) * microStride = t * microStride + microStride :=
        Nat.succ_mul _ _
      rw [hv]; omega
    | accept => dsimp only; omega
    | reject => dsimp only; omega

lemma qRunVM_step_symTrans {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k)
    (xData yAssign : ℕ → Bool) (rem' q dh wh kh : ℕ) (hq : q < vSymTM)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let ds := readEndmarkedTape xData d dh
    let ws := readEndmarkedTape yAssign k wh
    let wks := if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank
    let tr := symTrans q ds ws wks
    qRunVM vSymTM d k prog xData yAssign (rem' + 1) ⟨q, dh, wh, kh, wt⟩ =
      if tr.nextState = vSymTM then
        match stepHead dh (d + 1) tr.moveData,
              stepHead wh (k + 1) tr.moveWit,
              stepHead kh k tr.moveWork with
        | some _, some _, some _ => true
        | _, _, _ => false
      else if tr.nextState = vSymTM + 1 then false
      else
        match stepHead dh (d + 1) tr.moveData,
              stepHead wh (k + 1) tr.moveWit,
              stepHead kh k tr.moveWork with
        | some dh', some wh', some kh' =>
          let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ tr.writeWork else wt
          qRunVM vSymTM d k prog xData yAssign rem' ⟨tr.nextState, dh', wh', kh', wt'⟩
        | _, _, _ => false := by
  intro prog ds ws wks tr
  have hq1 : q ≠ vSymTM := Nat.ne_of_lt hq
  have hq2 : q ≠ vSymTM + 1 := by omega
  rw [qRunVM]
  simp only [hq1, ↓reduceIte, hq2, hq]
  set l := Nat.clog 2 (k + 2)
  set entIdx := q * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
  set ew := 8 + l
  set off := 3 * l + entIdx * ew
  set f : ℕ → Bool := fun idx => if hidx : idx < k then prog ⟨idx, hidx⟩ else false
  have hds := tapeSymOrd_lt ds
  have hws := tapeSymOrd_lt ws
  have hwks := workSymOrd_lt wks
  have hent : entIdx < 48 * vSymTM := by dsimp only [entIdx]; omega
  have hv_le : vSymTM ≤ symHdrLen k := by
    unfold symHdrLen
    dsimp only
    have h1 : vSymTM ≤ 48 * vSymTM := by omega
    have h2 : 48 * vSymTM ≤ 48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hv_k : vSymTM ≤ k := Nat.le_trans hv_le (by omega)
  have hbit : ∀ j < ew, f (off + j) =
      match j with
      | 0 => (encodeWorkSym tr.writeWork).1
      | 1 => (encodeWorkSym tr.writeWork).2
      | 2 => (encodeTapeMove tr.moveData).1
      | 3 => (encodeTapeMove tr.moveData).2
      | 4 => (encodeTapeMove tr.moveWit).1
      | 5 => (encodeTapeMove tr.moveWit).2
      | 6 => (encodeTapeMove tr.moveWork).1
      | 7 => (encodeTapeMove tr.moveWork).2
      | m + 8 => tr.nextState.testBit (l - 1 - m) := by
    intro j hj
    have hlt_hdr : off + j < symHdrLen k := by
      dsimp only [off, ew, symHdrLen]
      dsimp only [ew] at hj
      have hsucc : entIdx + 1 ≤ 48 * vSymTM := Nat.succ_le_of_lt hent
      have hmul : (entIdx + 1) * (8 + Nat.clog 2 (k + 2)) ≤
          48 * vSymTM * (8 + Nat.clog 2 (k + 2)) :=
        Nat.mul_le_mul_right _ hsucc
      have hsm : (entIdx + 1) * (8 + Nat.clog 2 (k + 2)) =
          entIdx * (8 + Nat.clog 2 (k + 2)) + (8 + Nat.clog 2 (k + 2)) :=
        Nat.succ_mul _ _
      dsimp only [l] at hj ⊢
      omega
    have hlt_k : off + j < k := by omega
    have h1 : ¬ off + j < Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have h2 : ¬ off + j < 2 * Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have h3 : ¬ off + j < 3 * Nat.clog 2 (k + 2) := by dsimp only [off, l]; omega
    have hsub : off + j - 3 * l = j + ew * entIdx := by
      dsimp only [off]
      rw [Nat.mul_comm entIdx ew]
      omega
    have hew_pos : 0 < ew := by dsimp only [ew]; omega
    have hdiv : (off + j - 3 * l) / ew = entIdx := by
      rw [hsub, Nat.add_mul_div_left _ _ hew_pos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (off + j - 3 * l) % ew = j := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hq_div : entIdx / 48 = q := by dsimp only [entIdx]; omega
    have hrem : entIdx % 48 = tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks := by
      dsimp only [entIdx]; omega
    have hds_div : (entIdx % 48) / 12 = tapeSymOrd ds := by rw [hrem]; omega
    have hws_div : ((entIdx % 48) % 12) / 3 = tapeSymOrd ws := by rw [hrem]; omega
    have hwks_mod : (entIdx % 48) % 3 = workSymOrd wks := by rw [hrem]; omega
    dsimp only [f, prog, encodeSymProgBit]
    rw [dif_pos hlt_k, if_neg h1, if_neg h2, if_neg h3, if_pos hlt_hdr]
    have hmod' : (off + j - 3 * Nat.clog 2 (k + 2)) % (8 + Nat.clog 2 (k + 2)) = j := hmod
    have hdiv' : (off + j - 3 * Nat.clog 2 (k + 2)) / (8 + Nat.clog 2 (k + 2)) = entIdx := hdiv
    rw [hmod', hdiv', hq_div, hds_div, hws_div, hwks_mod,
      tapeSymOfOrd_tapeSymOrd, tapeSymOfOrd_tapeSymOrd, workSymOfOrd_workSymOrd]
  have hf0 : f off = (encodeWorkSym tr.writeWork).1 := by
    simpa using hbit 0 (by dsimp only [ew]; omega)
  have hf1 : f (off + 1) = (encodeWorkSym tr.writeWork).2 :=
    hbit 1 (by dsimp only [ew]; omega)
  have hf2 : f (off + 2) = (encodeTapeMove tr.moveData).1 :=
    hbit 2 (by dsimp only [ew]; omega)
  have hf3 : f (off + 3) = (encodeTapeMove tr.moveData).2 :=
    hbit 3 (by dsimp only [ew]; omega)
  have hf4 : f (off + 4) = (encodeTapeMove tr.moveWit).1 :=
    hbit 4 (by dsimp only [ew]; omega)
  have hf5 : f (off + 5) = (encodeTapeMove tr.moveWit).2 :=
    hbit 5 (by dsimp only [ew]; omega)
  have hf6 : f (off + 6) = (encodeTapeMove tr.moveWork).1 :=
    hbit 6 (by dsimp only [ew]; omega)
  have hf7 : f (off + 7) = (encodeTapeMove tr.moveWork).2 :=
    hbit 7 (by dsimp only [ew]; omega)
  have hns_lt : tr.nextState < vSymTM + 2 := symTrans_nextState_lt hq ds ws wks
  have hpow : tr.nextState < 2 ^ l := by
    have : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
    omega
  have hbe : readBigEndian l f (off + 8) = tr.nextState := by
    apply readBigEndian_encode hpow
    intro m hm
    have h := hbit (m + 8) (by dsimp only [ew]; omega)
    rw [show off + (m + 8) = off + 8 + m by omega] at h
    exact h
  change (match decodeWorkSym (f off) (f (off + 1)),
        decodeTapeMove (f (off + 2)) (f (off + 3)),
        decodeTapeMove (f (off + 4)) (f (off + 5)),
        decodeTapeMove (f (off + 6)) (f (off + 7)) with
    | some ww, some md, some mw, some mk =>
      let ns := readBigEndian l f (off + 8)
      if ns < vSymTM + 2 then
        match stepHead dh (d + 1) md,
              stepHead wh (k + 1) mw,
              stepHead kh k mk with
        | some dh', some wh', some kh' =>
          let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ ww else wt
          qRunVM vSymTM d k prog xData yAssign rem' ⟨ns, dh', wh', kh', wt'⟩
        | _, _, _ => false
      else false
    | _, _, _, _ => false) = _
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    decodeWorkSym_encodeWorkSym, decodeTapeMove_encodeTapeMove,
    decodeTapeMove_encodeTapeMove, decodeTapeMove_encodeTapeMove]
  dsimp only
  rw [hbe, if_pos hns_lt]
  by_cases hacc : tr.nextState = vSymTM
  · rw [if_pos hacc]
    cases stepHead dh (d + 1) tr.moveData <;> cases stepHead wh (k + 1) tr.moveWit <;>
      cases stepHead kh k tr.moveWork <;> (try rfl)
    dsimp only; rw [qRunVM.eq_def]; simp [hacc]
  · rw [if_neg hacc]
    by_cases hrej : tr.nextState = vSymTM + 1
    · rw [if_pos hrej]
      cases stepHead dh (d + 1) tr.moveData <;> cases stepHead wh (k + 1) tr.moveWit <;>
        cases stepHead kh k tr.moveWork <;> (try rfl)
      dsimp only; rw [qRunVM.eq_def]; simp [hrej]
    · rw [if_neg hrej]
      rfl

/-! ## Section 4: Work-Tape Model, MicroOp Simulation, and Program Correctness -/

/-- Bounded-step execution relation for `qRunVM` with `vSymTM`. -/
def Simulates (d k : ℕ) (prog : Fin k → Bool) (xData yAssign : ℕ → Bool)
    (cfg1 cfg2 : VMConfig k) (bound : ℕ) : Prop :=
  ∃ steps ≤ bound, ∀ rem,
    qRunVM vSymTM d k prog xData yAssign (steps + rem) cfg1 =
      qRunVM vSymTM d k prog xData yAssign rem cfg2

lemma Simulates.refl {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    (cfg : VMConfig k) : Simulates d k prog xData yAssign cfg cfg 0 :=
  ⟨0, le_rfl, fun _ => by simp⟩

lemma Simulates.trans {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {c1 c2 c3 : VMConfig k} {b1 b2 : ℕ}
    (h1 : Simulates d k prog xData yAssign c1 c2 b1)
    (h2 : Simulates d k prog xData yAssign c2 c3 b2) :
    Simulates d k prog xData yAssign c1 c3 (b1 + b2) := by
  rcases h1 with ⟨s1, hs1, h1⟩
  rcases h2 with ⟨s2, hs2, h2⟩
  exact ⟨s1 + s2, Nat.add_le_add hs1 hs2, fun rem => by rw [Nat.add_assoc, h1, h2]⟩

lemma Simulates.mono {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {c1 c2 : VMConfig k} {b1 b2 : ℕ} (hle : b1 ≤ b2)
    (h : Simulates d k prog xData yAssign c1 c2 b1) :
    Simulates d k prog xData yAssign c1 c2 b2 := by
  rcases h with ⟨s, hs, h⟩
  exact ⟨s, le_trans hs hle, h⟩

/-- Absolute `qRunVM` state index for `SymNext`. -/
def symNextAbs (opIdx : ℕ) : SymNext → ℕ
  | .internal s' => opIdx * microStride + s'
  | .jumpOp target => target * microStride
  | .accept => vSymTM
  | .reject => vSymTM + 1

lemma symNextAbs_internal_lt {opIdx x : ℕ} (hop : opIdx < symProgLen)
    (hx : x < microStride) : symNextAbs opIdx (.internal x) < vSymTM := by
  dsimp only [symNextAbs]
  have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
  have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
  have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride := Nat.succ_mul _ _
  omega

lemma symTrans_at {opIdx s : ℕ} (_hop : opIdx < symProgLen) (hs : s < microStride)
    (ds ws : TapeSym) (wks : WorkSym) :
    let st := microStep opIdx (symProg.getD opIdx .haltReject) s ds ws wks
    symTrans (opIdx * microStride + s) ds ws wks =
      ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork, symNextAbs opIdx st.next⟩ := by
  have hm0 : 0 < microStride := by unfold microStride; decide
  have hdiv : (opIdx * microStride + s) / microStride = opIdx := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hmod : (opIdx * microStride + s) % microStride = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  unfold symTrans
  dsimp only
  rw [hdiv, hmod]
  cases (microStep opIdx (symProg.getD opIdx .haltReject) s ds ws wks).next <;>
    simp [symNextAbs]

lemma simStep {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s dh wh kh dh' wh' kh' : ℕ} (hop : opIdx < symProgLen) (hs : s < microStride)
    (wt : Fin (k + 1) → WorkSym)
    (st : SymStep)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) = st)
    (hns : symNextAbs opIdx st.next < vSymTM)
    (hdh : stepHead dh (d + 1) st.moveData = some dh')
    (hwh : stepHead wh (k + 1) st.moveWit = some wh')
    (hkh : stepHead kh k st.moveWork = some kh') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt' := if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ st.writeWork else wt
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨symNextAbs opIdx st.next, dh', wh', kh', wt'⟩ 1 := by
  intro prog wt'
  refine ⟨1, le_rfl, fun rem => ?_⟩
  rw [Nat.add_comm 1 rem]
  have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
  have h2 : (opIdx + 1) * microStride ≤ symProgLen * microStride := Nat.mul_le_mul_right _ h1
  have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride := Nat.succ_mul _ _
  have hv : vSymTM = symProgLen * microStride := rfl
  have hq : opIdx * microStride + s < vSymTM := by rw [hv]; omega
  rw [qRunVM_step_symTrans htot xData yAssign rem (opIdx * microStride + s) dh wh kh hq wt]
  dsimp only
  have htr := symTrans_at hop hs (readEndmarkedTape xData d dh)
    (readEndmarkedTape yAssign k wh)
    (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank)
  rw [hst] at htr
  have hne1 : symNextAbs opIdx st.next ≠ vSymTM := Nat.ne_of_lt hns
  have hne2 : symNextAbs opIdx st.next ≠ vSymTM + 1 := by omega
  change (if (symTrans (opIdx * microStride + s) _ _ _).nextState = vSymTM then _
    else if (symTrans (opIdx * microStride + s) _ _ _).nextState = vSymTM + 1 then false
    else _) = _
  rw [htr]
  dsimp only
  rw [if_neg hne1, if_neg hne2, hdh, hwh, hkh]

lemma simStep_eq {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s dh wh kh dh' wh' kh' : ℕ} (hop : opIdx < symProgLen) (hs : s < microStride)
    (wt wt'' : Fin (k + 1) → WorkSym) (st : SymStep)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) = st)
    (hns : symNextAbs opIdx st.next < vSymTM)
    (hdh : stepHead dh (d + 1) st.moveData = some dh')
    (hwh : stepHead wh (k + 1) st.moveWit = some wh')
    (hkh : stepHead kh k st.moveWork = some kh')
    (hwt : (if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ st.writeWork else wt) = wt'') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨symNextAbs opIdx st.next, dh', wh', kh', wt''⟩ 1 := by
  subst hwt
  exact simStep htot xData yAssign hop hs wt st hst hns hdh hwh hkh

/-- Flat `WorkSym` tape backed by a list `cells`, `.blank` at `0` and past `cells.length`. -/
def symTapeOfList (k : ℕ) (cells : List WorkSym) : Fin (k + 1) → WorkSym := fun idx =>
  if idx.val = 0 then WorkSym.blank
  else if idx.val ≤ cells.length then cells.getD (idx.val - 1) WorkSym.blank
  else WorkSym.blank

lemma symTapeOfList_nil (k : ℕ) :
    symTapeOfList k [] = fun _ => WorkSym.blank := by
  funext idx
  unfold symTapeOfList
  by_cases h0 : idx.val = 0 <;> simp [h0]

lemma symTapeOfList_zero {k : ℕ} (cells : List WorkSym) :
    symTapeOfList k cells ⟨0, Nat.zero_lt_succ k⟩ = WorkSym.blank := by
  simp [symTapeOfList]

lemma symTapeOfList_at {k : ℕ} (cells : List WorkSym) {i : ℕ}
    (hi : i < cells.length) (hk1 : 1 + i < k + 1) :
    symTapeOfList k cells ⟨1 + i, hk1⟩ = cells[i] := by
  unfold symTapeOfList
  have hle : 1 + i ≤ cells.length := by omega
  simp [hle, List.getD_eq_getElem?_getD, hi]

lemma symTapeOfList_past {k : ℕ} (cells : List WorkSym) {i : ℕ}
    (hi : cells.length ≤ i) (hk1 : 1 + i < k + 1) :
    symTapeOfList k cells ⟨1 + i, hk1⟩ = WorkSym.blank := by
  unfold symTapeOfList
  have hgt : ¬ 1 + i ≤ cells.length := by omega
  simp [hgt]

lemma symTapeOfList_update_at {k : ℕ} (cells : List WorkSym) {i : ℕ}
    (hi : i < cells.length) (hk1 : 1 + i < k + 1) (w : WorkSym) :
    Function.update (symTapeOfList k cells) ⟨1 + i, hk1⟩ w =
      symTapeOfList k (cells.set i w) := by
  funext idx
  by_cases h : idx = ⟨1 + i, hk1⟩
  · subst h
    rw [Function.update_self]
    have hi' : i < (cells.set i w).length := by simpa using hi
    rw [symTapeOfList_at (cells.set i w) hi' hk1, List.getElem_set_self (by simpa using hi)]
  · rw [Function.update_of_ne h]
    have hne : idx.val ≠ 1 + i := fun heq => h (Fin.ext heq)
    unfold symTapeOfList
    by_cases h0 : idx.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.length_set]
      by_cases hle : idx.val ≤ cells.length
      · have hne' : i ≠ idx.val - 1 := by omega
        simp only [hle, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne']
      · simp [hle]

lemma symTapeOfList_update_append {k : ℕ} (cells : List WorkSym)
    (hk1 : 1 + cells.length < k + 1) (w : WorkSym) :
    Function.update (symTapeOfList k cells) ⟨1 + cells.length, hk1⟩ w =
      symTapeOfList k (cells ++ [w]) := by
  funext idx
  by_cases h : idx = ⟨1 + cells.length, hk1⟩
  · subst h
    rw [Function.update_self]
    unfold symTapeOfList
    have hle : 1 + cells.length ≤ (cells ++ [w]).length := by simp; omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, hle,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [Function.update_of_ne h]
    have hne : idx.val ≠ 1 + cells.length := fun heq => h (Fin.ext heq)
    unfold symTapeOfList
    by_cases h0 : idx.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
      by_cases hle : idx.val ≤ cells.length
      · have hlt : idx.val - 1 < cells.length := by omega
        have hle' : idx.val ≤ cells.length + 1 := by omega
        simp only [hle, ↓reduceIte, hle', List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
      · have hgt : ¬ idx.val ≤ cells.length + 1 := by omega
        simp [hle, hgt]

lemma symTapeOfList_update_dropLast {k : ℕ} (cells : List WorkSym) (w : WorkSym)
    (hk1 : 1 + cells.length < k + 1) :
    Function.update (symTapeOfList k (cells ++ [w])) ⟨1 + cells.length, hk1⟩ WorkSym.blank =
      symTapeOfList k cells := by
  funext idx
  by_cases h : idx = ⟨1 + cells.length, hk1⟩
  · subst h
    rw [Function.update_self, symTapeOfList_past cells le_rfl hk1]
  · rw [Function.update_of_ne h]
    have hne : idx.val ≠ 1 + cells.length := fun heq => h (Fin.ext heq)
    unfold symTapeOfList
    by_cases h0 : idx.val = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
      by_cases hle : idx.val ≤ cells.length
      · have hlt : idx.val - 1 < cells.length := by omega
        have hle' : idx.val ≤ cells.length + 1 := by omega
        simp only [hle, ↓reduceIte, hle', List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
      · have hgt : ¬ idx.val ≤ cells.length + 1 := by omega
        simp [hle, hgt]

/-- Concatenation of non-empty non-blank blocks separated by `.blank`. -/
def flattenBlocks : List (List WorkSym) → List WorkSym
  | [] => []
  | b :: bs => b ++ [WorkSym.blank] ++ flattenBlocks bs

/-- Index on `workTape` of the `.blank` immediately preceding block `i` (or after the last). -/
def blockStart : List (List WorkSym) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | b :: bs, i + 1 => b.length + 1 + blockStart bs i

def BlocksValid (blocks : List (List WorkSym)) : Prop :=
  ∀ b ∈ blocks, b ≠ [] ∧ ∀ w ∈ b, w ≠ WorkSym.blank

lemma flattenBlocks_length (blocks : List (List WorkSym)) :
    (flattenBlocks blocks).length = blockStart blocks blocks.length := by
  induction blocks with
  | nil => simp [flattenBlocks, blockStart]
  | cons b bs ih => simp [flattenBlocks, blockStart, ih]; omega

lemma blockStart_zero (blocks : List (List WorkSym)) : blockStart blocks 0 = 0 := by
  cases blocks <;> rfl

lemma blockStart_mono {blocks : List (List WorkSym)} {i j : ℕ} (hij : i ≤ j) :
    blockStart blocks i ≤ blockStart blocks j := by
  induction blocks generalizing i j with
  | nil => simp [blockStart]
  | cons b bs ih =>
    cases i with
    | zero => simp [blockStart]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [blockStart]
        have := ih (by omega : i' ≤ j')
        omega

lemma blockStart_succ {blocks : List (List WorkSym)} {i : ℕ}
    (hi : i < blocks.length) :
    blockStart blocks (i + 1) = blockStart blocks i + blocks[i].length + 1 := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [blockStart, blockStart_zero]
    | succ i' =>
      simp only [blockStart, List.getElem_cons_succ]
      have := ih (by simp at hi; omega)
      omega

lemma symTapeOfList_flatten_blank {k : ℕ} (blocks : List (List WorkSym)) {i : ℕ}
    (hi : i ≤ blocks.length) (hk1 : blockStart blocks i < k + 1) :
    symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks i, hk1⟩ = WorkSym.blank := by
  induction blocks generalizing i with
  | nil =>
    simp [blockStart, symTapeOfList]
  | cons b bs ih =>
    cases i with
    | zero => simp [blockStart, symTapeOfList]
    | succ i' =>
      have hi' : i' ≤ bs.length := by simp at hi; omega
      have hbs : blockStart bs i' < k + 1 := by
        simp only [blockStart] at hk1; omega
      cases i' with
      | zero =>
        simp only [blockStart, blockStart_zero, Nat.add_zero]
        unfold symTapeOfList
        have hpos : b.length + 1 ≠ 0 := by omega
        simp only [hpos, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
          flattenBlocks, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero, Option.getD_some]
        split_ifs <;> rfl
      | succ j =>
        have ih' := ih hi' hbs
        simp only [blockStart] at hk1 ⊢
        unfold symTapeOfList at ih' ⊢
        have hpos1 : b.length + 1 + blockStart bs (j + 1) ≠ 0 := by omega
        have hpos2 : blockStart bs (j + 1) ≠ 0 := by
          cases bs with
          | nil => simp at hi'
          | cons b' bs' => simp [blockStart]
        simp only [hpos1, ↓reduceIte, flattenBlocks, List.length_append, List.length_singleton]
        simp only [hpos2, ↓reduceIte] at ih'
        by_cases hle : blockStart bs (j + 1) ≤ (flattenBlocks bs).length
        · have hle' : b.length + 1 + blockStart bs (j + 1) ≤
              b.length + 1 + (flattenBlocks bs).length := by omega
          simp only [hle, ↓reduceIte] at ih'
          simp only [hle', ↓reduceIte, List.getD_eq_getElem?_getD] at ih' ⊢
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have hsub : b.length + 1 + blockStart bs (j + 1) - 1 - b.length =
              (blockStart bs (j + 1) - 1) + 1 := by omega
          rw [hsub, List.singleton_append, List.getElem?_cons_succ]
          exact ih'
        · have hle' : ¬ b.length + 1 + blockStart bs (j + 1) ≤
              b.length + 1 + (flattenBlocks bs).length := by omega
          simp only [hle, ↓reduceIte] at ih'
          rw [if_neg hle']

lemma symTapeOfList_flatten_cell {k : ℕ} (blocks : List (List WorkSym)) {i j : ℕ}
    (hi : i < blocks.length) (hj : j < blocks[i].length)
    (hk1 : blockStart blocks i + 1 + j < k + 1) :
    symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks i + 1 + j, hk1⟩ =
      blocks[i][j] := by
  induction blocks generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [blockStart, Nat.zero_add, List.getElem_cons_zero] at hk1 hj ⊢
      have hlen : j < (flattenBlocks (b :: bs)).length := by
        simp [flattenBlocks]; omega
      rw [symTapeOfList_at _ hlen hk1]
      simp [flattenBlocks, List.append_assoc, List.getElem_append_left hj]
    | succ i' =>
      have hi' : i' < bs.length := by simp at hi; omega
      have hj' : j < bs[i'].length := by simpa using hj
      simp only [blockStart, List.getElem_cons_succ] at hk1 ⊢
      have hlt_bs : blockStart bs i' + 1 + j < k + 1 := by omega
      have ih' := ih hi' hj' hlt_bs
      have hlt_flat : b.length + 1 + (blockStart bs i' + j) <
          (flattenBlocks (b :: bs)).length := by
        rw [flattenBlocks_length]
        have h1 : blockStart bs i' + bs[i'].length + 1 = blockStart bs (i' + 1) :=
          (blockStart_succ hi').symm
        have h2 : blockStart bs (i' + 1) ≤ blockStart bs bs.length :=
          blockStart_mono (Nat.succ_le_of_lt hi')
        simp only [blockStart, List.length_cons]
        omega
      have hfin1 : (⟨b.length + 1 + blockStart bs i' + 1 + j, hk1⟩ : Fin (k + 1)) =
          ⟨1 + (b.length + 1 + (blockStart bs i' + j)), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin1, symTapeOfList_at _ hlt_flat]
      have hlt_bs_flat : blockStart bs i' + j < (flattenBlocks bs).length := by
        rw [flattenBlocks_length]
        have h1 := (blockStart_succ hi').symm
        have h2 := blockStart_mono (blocks := bs) (by omega : i' + 1 ≤ bs.length)
        omega
      have hfin2 : (⟨blockStart bs i' + 1 + j, hlt_bs⟩ : Fin (k + 1)) =
          ⟨1 + (blockStart bs i' + j), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin2, symTapeOfList_at _ hlt_bs_flat] at ih'
      rw [← ih']
      simp only [flattenBlocks, List.append_assoc,
        List.getElem_append_right (by omega : b.length ≤ b.length + 1 + (blockStart bs i' + j)),
        List.singleton_append]
      have hsub : b.length + 1 + (blockStart bs i' + j) - b.length =
          (blockStart bs i' + j) + 1 := by omega
      simp [hsub]

lemma flattenBlocks_set {blocks : List (List WorkSym)} {i j : ℕ}
    (hi : i < blocks.length) (hj : j < blocks[i].length) (w : WorkSym) :
    (flattenBlocks blocks).set (blockStart blocks i + j) w =
      flattenBlocks (blocks.set i (blocks[i].set j w)) := by
  induction blocks generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [blockStart, Nat.zero_add, List.set_cons_zero, flattenBlocks,
        List.getElem_cons_zero] at hj ⊢
      rw [List.set_append_left _ _ (by rw [List.length_append, List.length_singleton]; omega),
        List.set_append_left _ _ hj]
    | succ i' =>
      have hi' : i' < bs.length := by simp at hi; omega
      have hj' : j < bs[i'].length := by simpa using hj
      simp only [blockStart, List.getElem_cons_succ, List.set_cons_succ, flattenBlocks]
      rw [show b.length + 1 + blockStart bs i' + j =
          (b ++ [WorkSym.blank]).length + (blockStart bs i' + j) by
        rw [List.length_append, List.length_singleton]; omega]
      rw [List.set_append_right _ _ (by omega)]
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel_left]
      rw [ih hi' hj']

lemma run_fwdChain {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (off n doneState : ℕ) (hoff : off + 2 * n < microStride)
    (hdn : off + doneState < microStride)
    (hstep : ∀ s < 2 * n, ∀ ds ws wks st,
      fwdChain n doneState s wks = some st →
      microStep opIdx op (off + s) ds ws wks =
        ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
          match st.next with | .internal x => .internal (off + x) | o => o⟩)
    (blocks : List (List WorkSym)) (hv : BlocksValid blocks)
    {a : ℕ} (ha : a + n ≤ blocks.length) (hk_len : blockStart blocks (a + n) ≤ k)
    (dh wh : ℕ) (_hdh : dh ≤ d + 1) (_hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    let tgt := if n = 0 then off else off + doneState
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, blockStart blocks a, wt⟩
      ⟨opIdx * microStride + tgt, dh, wh, blockStart blocks (a + n), wt⟩
      (2 * (blockStart blocks (a + n) - blockStart blocks a) + 2 * n + 1) := by
  intro prog wt tgt
  dsimp only [tgt]
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.add_zero]
    exact (Simulates.refl _).mono (by omega)
  | succ n' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hrun_m : ∀ (m : ℕ), m ≤ n' + 1 →
        let tgtM := if m = n' + 1 then off + doneState else off + 2 * m
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + off, dh, wh, blockStart blocks a, wt⟩
          ⟨opIdx * microStride + tgtM, dh, wh, blockStart blocks (a + m), wt⟩
          (2 * (blockStart blocks (a + m) - blockStart blocks a) + 2 * m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.add_zero, Nat.zero_ne_add_one, ↓reduceIte]
        exact (Simulates.refl _).mono (by omega)
      | succ m' ih =>
        intro hm'
        have hm_lt : m' < n' + 1 := by omega
        have hih := ih (Nat.le_of_lt hm_lt)
        simp only [Nat.ne_of_lt hm_lt, ↓reduceIte] at hih
        have hbm : a + m' < blocks.length := by omega
        set B := blocks[a + m']
        have hBv := hv B (List.getElem_mem hbm)
        have hk_m : blockStart blocks (a + m') < k + 1 :=
          Nat.lt_of_le_of_lt (blockStart_mono (by omega : a + m' ≤ a + (n' + 1)))
            (Nat.lt_succ_of_le hk_len)
        have hk_m1 : blockStart blocks (a + m' + 1) ≤ k :=
          le_trans (blockStart_mono (by omega : a + m' + 1 ≤ a + (n' + 1))) hk_len
        have hkh_m : blockStart blocks (a + m') < k := by
          have hsucc := blockStart_succ hbm
          have hne := hBv.1
          have hpos : 0 < B.length := List.length_pos_of_ne_nil hne
          omega
        have hs0_lt : 2 * m' < 2 * (n' + 1) := by omega
        have hs0_str : off + 2 * m' < microStride := by omega
        have hfc0 : fwdChain (n' + 1) doneState (2 * m')
            (if hk1 : blockStart blocks (a + m') < k + 1 then
              wt ⟨blockStart blocks (a + m'), hk1⟩ else .blank) =
            some ⟨WorkSym.blank, .stay, .stay, .right, .internal (2 * m' + 1)⟩ := by
          rw [dif_pos hk_m]
          have hwb : wt ⟨blockStart blocks (a + m'), hk_m⟩ = .blank :=
            symTapeOfList_flatten_blank blocks (by omega) hk_m
          rw [hwb]
          unfold fwdChain
          rw [if_pos hs0_lt, if_pos (by omega)]
        have hst0 := hstep (2 * m') hs0_lt (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh) _ _ hfc0
        rw [← hop_eq] at hst0
        have hstep0 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (off + 2 * m'), dh, wh, blockStart blocks (a + m'), wt⟩
            ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
              blockStart blocks (a + m') + 1, wt⟩ 1 := by
          refine simStep_eq (h := h) (data := data) htot xData yAssign hop hs0_str wt wt _ hst0
            ?_ rfl rfl (by simp [stepHead, hkh_m]) ?_
          · dsimp only [symNextAbs]
            have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
            have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
            have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
              Nat.succ_mul _ _
            omega
          · rw [dif_pos hk_m]
            have hwb : wt ⟨blockStart blocks (a + m'), hk_m⟩ = .blank :=
              symTapeOfList_flatten_blank blocks (by omega) hk_m
            rw [← hwb, Function.update_eq_self]
        -- Scan across `B` of length `B.length`
        have hscan : ∀ j ≤ B.length,
            Simulates d k prog xData yAssign
              ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
                blockStart blocks (a + m') + 1, wt⟩
              ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
                blockStart blocks (a + m') + 1 + j, wt⟩ j := by
          intro j
          induction j with
          | zero => intro _; exact Simulates.refl _
          | succ j' ihj =>
            intro hj'
            have hj_lt : j' < B.length := by omega
            have hihj := ihj (Nat.le_of_lt hj_lt)
            have hk_j : blockStart blocks (a + m') + 1 + j' < k + 1 := by
              have hsucc_m := blockStart_succ hbm
              have hBlen : B.length = blocks[a + m'].length := rfl
              omega
            have hkh_j : blockStart blocks (a + m') + 1 + j' < k := by
              have hsucc_m := blockStart_succ hbm
              have hBlen : B.length = blocks[a + m'].length := rfl
              omega
            have hcell : wt ⟨blockStart blocks (a + m') + 1 + j', hk_j⟩ = B[j'] :=
              symTapeOfList_flatten_cell blocks hbm hj_lt hk_j
            have hnb : B[j'] ≠ .blank := hBv.2 _ (List.getElem_mem hj_lt)
            have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
            have hs1_str : off + (2 * m' + 1) < microStride := by omega
            have hfc1 : fwdChain (n' + 1) doneState (2 * m' + 1)
                (if hk1 : blockStart blocks (a + m') + 1 + j' < k + 1 then
                  wt ⟨blockStart blocks (a + m') + 1 + j', hk1⟩ else .blank) =
                some ⟨B[j'], .stay, .stay, .right, .internal (2 * m' + 1)⟩ := by
              rw [dif_pos hk_j, hcell]
              unfold fwdChain
              rw [if_pos hs1_lt, if_neg (by omega), if_neg hnb]
            have hst1 := hstep (2 * m' + 1) hs1_lt (readEndmarkedTape xData d dh)
              (readEndmarkedTape yAssign k wh) _ _ hfc1
            rw [← hop_eq] at hst1
            have hkh_j' : stepHead (blockStart blocks (a + m') + 1 + j') k .right =
                some (blockStart blocks (a + m') + 1 + j' + 1) := by
              simp [stepHead, hkh_j]
            have hstepj := simStep_eq (h := h) (data := data) htot xData yAssign hop hs1_str wt wt
              _ hst1
              (by
                dsimp only [symNextAbs]
                have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
                have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
                have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
                  Nat.succ_mul _ _
                omega)
              rfl rfl hkh_j'
              (by dsimp only; rw [dif_pos hk_j, ← hcell, Function.update_eq_self])
            rw [show blockStart blocks (a + m') + 1 + (j' + 1) =
                blockStart blocks (a + m') + 1 + j' + 1 by omega]
            exact hihj.trans hstepj
        have hscan_end := hscan B.length le_rfl
        have hsucc_eq : blockStart blocks (a + m') + 1 + B.length =
            blockStart blocks (a + (m' + 1)) := by
          have hBlen : B.length = blocks[a + m'].length := rfl
          rw [show a + (m' + 1) = a + m' + 1 by omega, blockStart_succ hbm]
          omega
        rw [hsucc_eq] at hscan_end
        -- Step at `.blank` at `blockStart blocks (a + (m' + 1))`
        have hk_end : blockStart blocks (a + (m' + 1)) < k + 1 :=
          Nat.lt_succ_of_le (by rw [show a + (m' + 1) = a + m' + 1 by omega]; exact hk_m1)
        have hwb_end : wt ⟨blockStart blocks (a + (m' + 1)), hk_end⟩ = .blank :=
          symTapeOfList_flatten_blank blocks (by omega) hk_end
        have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
        have hs1_str : off + (2 * m' + 1) < microStride := by omega
        have hfc_end : fwdChain (n' + 1) doneState (2 * m' + 1)
            (if hk1 : blockStart blocks (a + m' + 1) < k + 1 then
              wt ⟨blockStart blocks (a + m' + 1), hk1⟩ else .blank) =
            some ⟨.blank, .stay, .stay, .stay,
              .internal (if 2 * m' + 1 + 1 = 2 * (n' + 1) then doneState
                else 2 * m' + 1 + 1)⟩ := by
          have hidx_eq : a + (m' + 1) = a + m' + 1 := by omega
          rw [← hidx_eq, dif_pos hk_end, hwb_end]
          unfold fwdChain
          rw [if_pos hs1_lt, if_neg (by omega), if_pos rfl]
        have hst_end := hstep (2 * m' + 1) hs1_lt (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh) _ _ hfc_end
        rw [← hop_eq] at hst_end
        have hstep_end := simStep_eq (h := h) (data := data) htot xData yAssign hop hs1_str wt wt
          _ hst_end
          (by
            dsimp only [symNextAbs]
            have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
            have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
            have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
              Nat.succ_mul _ _
            by_cases heq : 2 * m' + 1 + 1 = 2 * (n' + 1)
            · simp only [heq, ↓reduceIte]; omega
            · simp only [heq, ↓reduceIte]; omega)
          rfl rfl rfl
          (by
            dsimp only
            have hidx_eq : a + (m' + 1) = a + m' + 1 := by omega
            simp_rw [← hidx_eq]
            rw [dif_pos hk_end, ← hwb_end, Function.update_eq_self])
        have hnext_eq : (if 2 * m' + 1 + 1 = 2 * (n' + 1) then doneState else 2 * m' + 1 + 1) =
            if m' + 1 = n' + 1 then doneState else 2 * (m' + 1) := by
          split_ifs with h1 h2 <;> first | rfl | omega
        have hstep_end' : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
              blockStart blocks (a + (m' + 1)), wt⟩
            ⟨opIdx * microStride + (if m' + 1 = n' + 1 then off + doneState
              else off + 2 * (m' + 1)), dh, wh, blockStart blocks (a + (m' + 1)), wt⟩ 1 := by
          have hst_eq : symNextAbs opIdx (match SymNext.internal (if 2 * m' + 1 + 1 = 2 * (n' + 1)
              then doneState else 2 * m' + 1 + 1) with
              | .internal x => .internal (off + x) | o => o) =
              opIdx * microStride + (if m' + 1 = n' + 1 then off + doneState
                else off + 2 * (m' + 1)) := by
            dsimp only [symNextAbs]
            split_ifs <;> omega
          have hpos_eq : blockStart blocks (a + m' + 1) = blockStart blocks (a + (m' + 1)) := by
            rw [Nat.add_assoc]
          rw [hst_eq, hpos_eq] at hstep_end
          exact hstep_end
        have hcomb := (hih.trans hstep0).trans (hscan_end.trans hstep_end')
        refine hcomb.mono ?_
        have hmono := blockStart_mono (blocks := blocks) (by omega : a ≤ a + m')
        have hsucc2 : blockStart blocks (a + (m' + 1)) =
            blockStart blocks (a + m') + B.length + 1 := by
          rw [show a + (m' + 1) = a + m' + 1 by omega, blockStart_succ hbm]
        omega
    have hfin := hrun_m (n' + 1) le_rfl
    simp only [↓reduceIte] at hfin
    exact hfin.mono (by omega)

lemma run_retChain {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (off n : ℕ) (dn : SymNext) (hoff : off + 2 * n < microStride)
    (hdn : symNextAbs opIdx dn < vSymTM)
    (hstep : ∀ s ≤ 2 * n, ∀ ds ws wks,
      microStep opIdx op (off + s) ds ws wks = retChain off n dn s wks)
    (blocks : List (List WorkSym)) (hv : BlocksValid blocks)
    {a : ℕ} (ha : a + n ≤ blocks.length) (hk_len : blockStart blocks (a + n) ≤ k)
    (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, blockStart blocks (a + n), wt⟩
      ⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩
      (2 * (blockStart blocks (a + n) - blockStart blocks a) + 2 * n + 1) := by
  intro prog wt
  cases n with
  | zero =>
    have h0 : off < microStride := by omega
    have hst := hstep 0 le_rfl (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks a < k + 1 then wt ⟨blockStart blocks a, hk1⟩ else .blank)
    rw [← hop_eq] at hst
    unfold retChain at hst
    simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte] at hst
    have hsim := simStep_eq (h := h) (data := data) htot xData yAssign hop h0 wt wt _ hst hdn
      rfl rfl rfl
      (by
        dsimp only
        by_cases hk1 : blockStart blocks a < k + 1
        · rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self]
        · rw [dif_neg hk1])
    exact hsim.mono (by omega)
  | succ n' =>
    have hrun_m : ∀ (m : ℕ), m ≤ n' + 1 →
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + off, dh, wh, blockStart blocks (a + (n' + 1)), wt⟩
          (if m = n' + 1 then ⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩
           else ⟨opIdx * microStride + (off + 2 * m), dh, wh,
             blockStart blocks (a + (n' + 1 - m)), wt⟩)
          (2 * (blockStart blocks (a + (n' + 1)) - blockStart blocks (a + (n' + 1 - m))) +
            2 * m) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, Nat.add_zero,
          Nat.sub_self]
        exact Simulates.refl _
      | succ m' ih =>
        intro hm'
        have hm_lt : m' < n' + 1 := by omega
        have hih := ih (Nat.le_of_lt hm_lt)
        simp only [Nat.ne_of_lt hm_lt, ↓reduceIte] at hih
        set idx := a + (n' + 1 - m' - 1)
        have hidx_eq : a + (n' + 1 - m') = idx + 1 := by omega
        have hbm : idx < blocks.length := by omega
        set B := blocks[idx]
        have hBv := hv B (List.getElem_mem hbm)
        have hk_idx1 : blockStart blocks (idx + 1) < k + 1 :=
          Nat.lt_succ_of_le (le_trans (blockStart_mono (by omega)) hk_len)
        have hwb_idx1 : wt ⟨blockStart blocks (idx + 1), hk_idx1⟩ = .blank :=
          symTapeOfList_flatten_blank blocks (by omega) hk_idx1
        have hpos_idx1 : 0 < blockStart blocks (idx + 1) := by
          rw [blockStart_succ hbm]; omega
        have hs0_le : 2 * m' ≤ 2 * (n' + 1) := by omega
        have hs0_lt : 2 * m' < 2 * (n' + 1) := by omega
        have hs0_str : off + 2 * m' < microStride := by omega
        have hst0 := hstep (2 * m') hs0_le (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks (idx + 1) < k + 1 then
            wt ⟨blockStart blocks (idx + 1), hk1⟩ else .blank)
        rw [← hop_eq] at hst0
        unfold retChain at hst0
        rw [if_pos hs0_lt, if_pos (by omega)] at hst0
        have hkh0 : stepHead (blockStart blocks (idx + 1)) k .left =
            some (blockStart blocks idx + B.length) := by
          have hBlen : B.length = blocks[idx].length := rfl
          rw [blockStart_succ hbm]
          simp [stepHead]
          omega
        have hstep0 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (off + 2 * m'), dh, wh, blockStart blocks (idx + 1), wt⟩
            ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
              blockStart blocks idx + B.length, wt⟩ 1 := by
          refine simStep_eq (h := h) (data := data) htot xData yAssign hop hs0_str wt wt _ hst0
            (by
              dsimp only [symNextAbs]
              have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
              have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
              have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
                Nat.succ_mul _ _
              omega)
            rfl rfl hkh0
            (by dsimp only; rw [dif_pos hk_idx1, dif_pos hk_idx1, Function.update_eq_self])
        have hscan : ∀ j ≤ B.length,
            Simulates d k prog xData yAssign
              ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
                blockStart blocks idx + B.length, wt⟩
              ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
                blockStart blocks idx + (B.length - j), wt⟩ j := by
          intro j
          induction j with
          | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
          | succ j' ihj =>
            intro hj'
            have hj_lt : j' < B.length := by omega
            have hihj := ihj (Nat.le_of_lt hj_lt)
            set p := B.length - j' - 1
            have hp_lt : p < B.length := by omega
            have hp_eq : B.length - j' = p + 1 := by omega
            have hk_p : blockStart blocks idx + 1 + p < k + 1 := by
              have hBlen : B.length = blocks[idx].length := rfl
              have := blockStart_succ hbm
              have := blockStart_mono (blocks := blocks) (by omega : idx + 1 ≤ a + (n' + 1))
              omega
            have hcell : wt ⟨blockStart blocks idx + 1 + p, hk_p⟩ = B[p] :=
              symTapeOfList_flatten_cell blocks hbm hp_lt hk_p
            have hnb : B[p] ≠ .blank := hBv.2 _ (List.getElem_mem hp_lt)
            have hs1_le : 2 * m' + 1 ≤ 2 * (n' + 1) := by omega
            have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
            have hs1_str : off + (2 * m' + 1) < microStride := by omega
            have hst1 := hstep (2 * m' + 1) hs1_le (readEndmarkedTape xData d dh)
              (readEndmarkedTape yAssign k wh)
              (if hk1 : blockStart blocks idx + 1 + p < k + 1 then
                wt ⟨blockStart blocks idx + 1 + p, hk1⟩ else .blank)
            rw [← hop_eq] at hst1
            have hst1_rhs : retChain off (n' + 1) dn (2 * m' + 1)
                (if hk1 : blockStart blocks idx + 1 + p < k + 1 then
                  wt ⟨blockStart blocks idx + 1 + p, hk1⟩ else .blank) =
                ⟨B[p], .stay, .stay, .left, .internal (off + (2 * m' + 1))⟩ := by
              rw [dif_pos hk_p, hcell]
              unfold retChain
              rw [if_pos hs1_lt, if_neg (by omega), if_neg hnb]
            rw [hst1_rhs] at hst1
            have hkh_p : stepHead (blockStart blocks idx + 1 + p) k .left =
                some (blockStart blocks idx + p) := by
              simp [stepHead]
            have hstepj := simStep_eq (h := h) (data := data) htot xData yAssign
              (dh := dh) (wh := wh) (kh := blockStart blocks idx + 1 + p) hop hs1_str wt wt
              ⟨B[p], .stay, .stay, .left, .internal (off + (2 * m' + 1))⟩
              hst1 (symNextAbs_internal_lt hop hs1_str) rfl rfl hkh_p
              (by dsimp only; rw [dif_pos hk_p, ← hcell, Function.update_eq_self])
            rw [hp_eq, show blockStart blocks idx + (p + 1) =
                blockStart blocks idx + 1 + p by omega] at hihj
            rw [show B.length - (j' + 1) = p by omega]
            exact hihj.trans hstepj
        have hscan_end := hscan B.length le_rfl
        simp only [Nat.sub_self, Nat.add_zero] at hscan_end
        have hk_idx : blockStart blocks idx < k + 1 :=
          Nat.lt_succ_of_le (le_trans (blockStart_mono (by omega)) hk_len)
        have hwb_idx : wt ⟨blockStart blocks idx, hk_idx⟩ = .blank :=
          symTapeOfList_flatten_blank blocks (by omega) hk_idx
        have hs1_le : 2 * m' + 1 ≤ 2 * (n' + 1) := by omega
        have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
        have hs1_str : off + (2 * m' + 1) < microStride := by omega
        have hst_end := hstep (2 * m' + 1) hs1_le (readEndmarkedTape xData d dh)
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks idx < k + 1 then
            wt ⟨blockStart blocks idx, hk1⟩ else .blank)
        rw [← hop_eq] at hst_end
        have hst_end_rhs : retChain off (n' + 1) dn (2 * m' + 1)
            (if hk1 : blockStart blocks idx < k + 1 then
              wt ⟨blockStart blocks idx, hk1⟩ else .blank) =
            ⟨.blank, .stay, .stay, .stay,
              if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
              else .internal (off + (2 * m' + 1 + 1))⟩ := by
          rw [dif_pos hk_idx, hwb_idx]
          unfold retChain
          rw [if_pos hs1_lt, if_neg (by omega), if_pos rfl]
        rw [hst_end_rhs] at hst_end
        have hnext_lt : symNextAbs opIdx
            (if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
             else .internal (off + (2 * m' + 1 + 1))) < vSymTM := by
          split_ifs
          · exact hdn
          · dsimp only [symNextAbs]
            have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
            have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
            have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
              Nat.succ_mul _ _
            omega
        have hstep_end := simStep_eq (h := h) (data := data) htot xData yAssign
          (dh := dh) (wh := wh) (kh := blockStart blocks idx) hop hs1_str wt wt
          ⟨.blank, .stay, .stay, .stay,
            if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
            else .internal (off + (2 * m' + 1 + 1))⟩
          hst_end hnext_lt rfl rfl rfl
          (by dsimp only; rw [dif_pos hk_idx, ← hwb_idx, Function.update_eq_self])
        rw [hidx_eq] at hih
        have hcomb := (hih.trans hstep0).trans (hscan_end.trans hstep_end)
        have htarget :
            (⟨symNextAbs opIdx (if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
              else .internal (off + (2 * m' + 1 + 1))),
             dh, wh, blockStart blocks idx, wt⟩ : VMConfig k) =
            (if m' + 1 = n' + 1 then
              (⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩ : VMConfig k)
             else ⟨opIdx * microStride + (off + 2 * (m' + 1)), dh, wh,
               blockStart blocks (a + (n' + 1 - (m' + 1))), wt⟩) := by
          split_ifs with h1 h2
          · have : idx = a := by omega
            rw [this]
          · omega
          · omega
          · have : a + (n' + 1 - (m' + 1)) = idx := by omega
            have hs_eq : symNextAbs opIdx (.internal (off + (2 * m' + 1 + 1))) =
                opIdx * microStride + (off + 2 * (m' + 1)) := by
              dsimp only [symNextAbs]; omega
            rw [this, hs_eq]
        rw [htarget] at hcomb
        refine hcomb.mono ?_
        have hmono := blockStart_mono (blocks := blocks) (by omega : idx + 1 ≤ a + (n' + 1))
        have hsucc2 : blockStart blocks (idx + 1) = blockStart blocks idx + B.length + 1 :=
          blockStart_succ hbm
        have hsub_eq : a + (n' + 1 - (m' + 1)) = idx := by omega
        rw [hsub_eq]
        omega
    have hfin := hrun_m (n' + 1) le_rfl
    simp only [↓reduceIte, Nat.sub_self, Nat.add_zero] at hfin
    exact hfin.mono (by omega)

/-- Logical machine state between `MicroOp`s. -/
structure SymTMState where
  flags : Fin 5 → Bool
  regs : Fin 7 → ℕ
  base : List Bool
  lib : List Bool

/-- 5-cell block encoding `flags : Fin 5 → Bool`. -/
def flagsBlock (flags : Fin 5 → Bool) : List WorkSym :=
  List.ofFn (fun i : Fin 5 => if flags i then WorkSym.one else WorkSym.zero)

lemma flagsBlock_length (flags : Fin 5 → Bool) : (flagsBlock flags).length = 5 := by
  simp [flagsBlock]

lemma flagsBlock_valid (flags : Fin 5 → Bool) :
    flagsBlock flags ≠ [] ∧ ∀ w ∈ flagsBlock flags, w ≠ WorkSym.blank := by
  refine ⟨by intro h; have := congrArg List.length h; simp [flagsBlock_length] at this, ?_⟩
  intro w hw
  simp only [flagsBlock, List.mem_ofFn] at hw
  rcases hw with ⟨i, rfl⟩
  cases flags i <;> decide

/-- `2 * l`-cell register block storing `val` in big-endian `(bit, 0)` pairs. -/
def regBlockList (l val : ℕ) : List WorkSym :=
  (List.range l).flatMap (fun i =>
    [if val.testBit (l - 1 - i) then WorkSym.one else WorkSym.zero, WorkSym.zero])

lemma regBlockList_length (l val : ℕ) : (regBlockList l val).length = 2 * l := by
  unfold regBlockList
  induction l with
  | zero => simp
  | succ l' ih =>
    simp [List.range_succ]
    omega

lemma regBlockList_valid {l : ℕ} (hl : 1 ≤ l) (val : ℕ) :
    regBlockList l val ≠ [] ∧ ∀ w ∈ regBlockList l val, w ≠ WorkSym.blank := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [regBlockList_length, List.length_nil] at this
    omega
  · intro w hw
    simp only [regBlockList, List.mem_flatMap, List.mem_range] at hw
    rcases hw with ⟨i, _, hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · cases val.testBit (l - 1 - i) <;> decide
    · decide

/-- `2 * (ws.length + 1)`-cell `baseWires` block with optional spacer mark at `m?`. -/
def baseBlockList (ws : List Bool) (tailOne : Bool) (mark? : Option ℕ) : List WorkSym :=
  (List.range ws.length).flatMap (fun i =>
    [if ws.getD i false then WorkSym.one else WorkSym.zero,
      if mark? = some i then WorkSym.one else WorkSym.zero]) ++
    [WorkSym.zero, if tailOne || mark? = some ws.length then WorkSym.one else WorkSym.zero]

lemma baseBlockList_length (ws : List Bool) (tailOne : Bool) (mark? : Option ℕ) :
    (baseBlockList ws tailOne mark?).length = 2 * (ws.length + 1) := by
  unfold baseBlockList
  have hflat : ∀ n, ((List.range n).flatMap (fun i =>
      [if ws.getD i false then WorkSym.one else WorkSym.zero,
        if mark? = some i then WorkSym.one else WorkSym.zero])).length = 2 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n' ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
        List.length_nil]
      omega
  rw [List.length_append, hflat, List.length_cons, List.length_singleton]
  omega

lemma baseBlockList_valid (ws : List Bool) (tailOne : Bool) (mark? : Option ℕ) :
    baseBlockList ws tailOne mark? ≠ [] ∧
      ∀ w ∈ baseBlockList ws tailOne mark?, w ≠ WorkSym.blank := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [baseBlockList_length, List.length_nil] at this
    omega
  · intro w hw
    simp only [baseBlockList, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨i, _, hw'⟩ | rfl | rfl
    · rcases hw' with rfl | rfl
      · cases ws.getD i false <;> decide
      · by_cases hm : mark? = some i <;> simp [hm]
    · decide
    · cases tailOne || decide (mark? = some ws.length) <;> decide

/-- `2 * ls.length`-cell `libWires` block with optional spacer mark at `m?`. -/
def libBlockList (ls : List Bool) (mark? : Option ℕ) : List WorkSym :=
  (List.range ls.length).flatMap (fun i =>
    [if ls.getD i false then WorkSym.one else WorkSym.zero,
      if mark? = some i then WorkSym.one else WorkSym.zero])

lemma libBlockList_length (ls : List Bool) (mark? : Option ℕ) :
    (libBlockList ls mark?).length = 2 * ls.length := by
  unfold libBlockList
  have hflat : ∀ n, ((List.range n).flatMap (fun i =>
      [if ls.getD i false then WorkSym.one else WorkSym.zero,
        if mark? = some i then WorkSym.one else WorkSym.zero])).length = 2 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n' ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
        List.length_nil]
      omega
  exact hflat ls.length

lemma libBlockList_valid {ls : List Bool} (hls : ls ≠ []) (mark? : Option ℕ) :
    libBlockList ls mark? ≠ [] ∧ ∀ w ∈ libBlockList ls mark?, w ≠ WorkSym.blank := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [libBlockList_length, List.length_nil] at this
    have hpos : 0 < ls.length := List.length_pos_of_ne_nil hls
    omega
  · intro w hw
    simp only [libBlockList, List.mem_flatMap, List.mem_range] at hw
    rcases hw with ⟨i, _, hw'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · cases ls.getD i false <;> decide
    · by_cases hm : mark? = some i <;> simp [hm]

/-- Full block list representing `(st, tailOne, baseMark?, libMark?)`. -/
def SymTMState.toBlocks (l : ℕ) (st : SymTMState) (tailOne : Bool := false)
    (baseMark? libMark? : Option ℕ := none) : List (List WorkSym) :=
  [flagsBlock st.flags,
    regBlockList l (st.regs 1), regBlockList l (st.regs 2), regBlockList l (st.regs 3),
    regBlockList l (st.regs 4), regBlockList l (st.regs 5), regBlockList l (st.regs 6),
    regBlockList l (st.regs 0),
    baseBlockList st.base tailOne baseMark?] ++
    (if st.lib = [] then [] else [libBlockList st.lib libMark?])

lemma SymTMState.toBlocks_valid {l : ℕ} (hl : 1 ≤ l) (st : SymTMState)
    (tailOne : Bool) (baseMark? libMark? : Option ℕ) :
    BlocksValid (st.toBlocks l tailOne baseMark? libMark?) := by
  intro b hb
  simp only [SymTMState.toBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hb
  · exact flagsBlock_valid _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact regBlockList_valid hl _
  · exact baseBlockList_valid _ _ _
  · split_ifs at hb with hlib
    · simp at hb
    · simp only [List.mem_singleton] at hb
      subst hb
      exact libBlockList_valid hlib _

lemma SymTMState.blockStart_total {l : ℕ} (st : SymTMState) (tailOne : Bool)
    (baseMark? libMark? : Option ℕ) :
    let blocks := st.toBlocks l tailOne baseMark? libMark?
    blockStart blocks blocks.length ≤
      7 + 7 * (2 * l + 1) + 2 * (st.base.length + 1) + 1 + 2 * st.lib.length := by
  dsimp only
  unfold SymTMState.toBlocks
  by_cases hlib : st.lib = []
  · simp [hlib, blockStart, flagsBlock_length, regBlockList_length, baseBlockList_length]
    omega
  · simp [hlib, blockStart, flagsBlock_length, regBlockList_length, baseBlockList_length,
      libBlockList_length]
    omega

lemma run_writeFlagHelper {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (off : ℕ) (f : Fin 5) (v : Bool) (dn : SymNext)
    (hoff : off + 2 * (f.val + 1) < microStride)
    (hdn : symNextAbs opIdx dn < vSymTM)
    (hstep : ∀ s ≤ 2 * (f.val + 1), ∀ ds ws wks,
      microStep opIdx op (off + s) ds ws wks = writeFlagHelper off f v dn s wks)
    (flags : Fin 5 → Bool) (rest : List (List WorkSym))
    (hk_len : 6 ≤ k) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (flagsBlock flags :: rest))
    let wt' := symTapeOfList k (flattenBlocks (flagsBlock (Function.update flags f v) :: rest))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, 0, wt⟩
      ⟨symNextAbs opIdx dn, dh, wh, 0, wt'⟩
      (2 * (f.val + 1) + 1) := by
  intro prog wt wt'
  set n := f.val + 1
  have hn1 : 1 ≤ n := by omega
  have hn5 : n ≤ 5 := by have := f.isLt; omega
  have hfwd : ∀ m ≤ n,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + off, dh, wh, 0, wt⟩
        ⟨opIdx * microStride + (off + m), dh, wh, m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hs_le : m' ≤ 2 * n := by omega
      have hs_str : off + m' < microStride := by omega
      have hk1 : m' < k + 1 := by omega
      have hkh : m' < k := by omega
      have hst := hstep m' hs_le (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh) (if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank)
      rw [← hop_eq] at hst
      unfold writeFlagHelper at hst
      dsimp only at hst
      rw [if_pos hm_lt] at hst
      have hkh_step : stepHead m' k .right = some (m' + 1) := by simp [stepHead, hkh]
      have hsim := simStep_eq (h := h) (data := data) htot xData yAssign
        (dh := dh) (wh := wh) (kh := m') (kh' := m' + 1) hop hs_str
        wt wt ⟨if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank, .stay, .stay, .right,
          .internal (off + m' + 1)⟩ hst
        (symNextAbs_internal_lt hop (by omega : off + m' + 1 < microStride))
        rfl rfl hkh_step
        (by dsimp only; rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      have hsim' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (off + m'), dh, wh, m', wt⟩
          ⟨opIdx * microStride + (off + (m' + 1)), dh, wh, m' + 1, wt⟩ 1 := by
        dsimp only [symNextAbs] at hsim
        rw [show off + (m' + 1) = off + m' + 1 by omega]
        exact hsim
      exact hih.trans hsim'
  have hfwd_n := hfwd n le_rfl
  -- Step at s = n: write flag f at kh = n = 1 + f.val, move left to n - 1
  have hk_n : n < k + 1 := by omega
  have hst_w := hstep n (by omega) (readEndmarkedTape xData d dh)
    (readEndmarkedTape yAssign k wh) (if hk1' : n < k + 1 then wt ⟨n, hk1'⟩ else .blank)
  rw [← hop_eq] at hst_w
  unfold writeFlagHelper at hst_w
  dsimp only at hst_w
  rw [if_neg (lt_irrefl n), if_pos rfl] at hst_w
  have hwt_upd : (if hk1' : n < k + 1 then
      Function.update wt ⟨n, hk1'⟩ (if v then WorkSym.one else WorkSym.zero) else wt) = wt' := by
    rw [dif_pos hk_n]
    have hfv : f.val < (flagsBlock flags).length := by rw [flagsBlock_length]; exact f.isLt
    have hfin_n : (⟨n, hk_n⟩ : Fin (k + 1)) =
        ⟨1 + (blockStart (flagsBlock flags :: rest) 0 + f.val), by simp [blockStart]; omega⟩ :=
      Fin.ext (by simp [blockStart, n]; omega)
    rw [hfin_n]
    change Function.update (symTapeOfList k (flattenBlocks (flagsBlock flags :: rest)))
      ⟨1 + (blockStart (flagsBlock flags :: rest) 0 + f.val), _⟩ _ = _
    have hflat_lt : blockStart (flagsBlock flags :: rest) 0 + f.val <
        (flattenBlocks (flagsBlock flags :: rest)).length := by
      rw [flattenBlocks_length]
      have h0 : blockStart (flagsBlock flags :: rest) 0 + (flagsBlock flags).length + 1 =
          blockStart (flagsBlock flags :: rest) 1 := (blockStart_succ (by simp)).symm
      have h1 : blockStart (flagsBlock flags :: rest) 1 ≤
          blockStart (flagsBlock flags :: rest) (flagsBlock flags :: rest).length :=
        blockStart_mono (by simp)
      simp [blockStart, flagsBlock_length] at h0 h1 ⊢
      omega
    rw [symTapeOfList_update_at _ hflat_lt, flattenBlocks_set (by simp) hfv]
    congr 2
    simp only [List.set_cons_zero]
    congr 1
    apply List.ext_getElem
    · simp [flagsBlock]
    · intro i hi1 hi2
      simp only [flagsBlock, List.length_set, List.length_ofFn] at hi1 hi2
      by_cases hif : i = f.val
      · subst hif
        rw [List.getElem_set_self (by simp [flagsBlock])]
        simp only [flagsBlock, List.getElem_ofFn, Function.update_self]
      · rw [List.getElem_set_ne (by omega)]
        have hne : (⟨i, by omega⟩ : Fin 5) ≠ f := Fin.ne_of_val_ne hif
        simp only [flagsBlock, List.getElem_cons_zero, List.getElem_ofFn]
        rw [Function.update_of_ne hne]
  have hkh_w : stepHead n k .left = some (n - 1) := by
    simp [stepHead, show n ≠ 0 by omega]
  have hsim_w := simStep_eq (h := h) (data := data) htot xData yAssign hop
    (by omega : off + n < microStride) wt wt' _ hst_w
    (by
      dsimp only [symNextAbs]
      have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
      have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
      have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride := Nat.succ_mul _ _
      omega)
    rfl rfl hkh_w hwt_upd
  have hsim_w' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (off + n), dh, wh, n, wt⟩
      ⟨opIdx * microStride + (off + (n + 1)), dh, wh, n - 1, wt'⟩ 1 := hsim_w
  -- Walk left n - 1 steps from kh = n - 1 to kh = 0, then 1 final step to dn
  have hback : ∀ m ≤ n - 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (off + (n + 1)), dh, wh, n - 1, wt'⟩
        ⟨opIdx * microStride + (off + (n + 1 + m)), dh, wh, n - 1 - m, wt'⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n - 1 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : n - 1 - m' < k + 1 := by omega
      have hst_b := hstep (n + 1 + m') (by omega) (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh)
        (if hk1' : n - 1 - m' < k + 1 then wt' ⟨n - 1 - m', hk1'⟩ else .blank)
      rw [← hop_eq] at hst_b
      unfold writeFlagHelper at hst_b
      dsimp only at hst_b
      rw [if_neg (by omega), if_neg (by omega),
        show n + 1 + m' - (n + 1) = m' by omega, if_pos (by omega)] at hst_b
      have hkh_b : stepHead (n - 1 - m') k .left = some (n - 1 - m' - 1) := by
        simp [stepHead, show n - 1 - m' ≠ 0 by omega]
      have hsim_b := simStep_eq (h := h) (data := data) htot xData yAssign hop
        (by omega : off + (n + 1 + m') < microStride) wt' wt' _ hst_b
        (by
          dsimp only [symNextAbs]
          have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
          have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
          have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
            Nat.succ_mul _ _
          omega)
        rfl rfl hkh_b
        (by dsimp only; rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      have hcomb := hih.trans hsim_b
      rw [show n + 1 + (m' + 1) = n + 1 + m' + 1 by omega,
        show n - 1 - (m' + 1) = n - 1 - m' - 1 by omega]
      exact hcomb
  have hback_end := hback (n - 1) le_rfl
  simp only [Nat.sub_self] at hback_end
  have hk0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hst_fin := hstep (n + 1 + (n - 1)) (by omega) (readEndmarkedTape xData d dh)
    (readEndmarkedTape yAssign k wh) (if hk1' : 0 < k + 1 then wt' ⟨0, hk1'⟩ else .blank)
  rw [← hop_eq] at hst_fin
  unfold writeFlagHelper at hst_fin
  dsimp only at hst_fin
  rw [if_neg (by omega), if_neg (by omega),
    show n + 1 + (n - 1) - (n + 1) = n - 1 by omega, if_neg (by omega)] at hst_fin
  have hsim_fin := simStep_eq (h := h) (data := data) htot xData yAssign hop
    (by omega : off + (n + 1 + (n - 1)) < microStride) wt' wt' _ hst_fin hdn
    rfl rfl rfl
    (by dsimp only; rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
  exact (((hfwd_n.trans hsim_w').trans hback_end).trans hsim_fin).mono (by omega)

/-! ### Part 4A: Tape, Block-Layout, and Register Representation Helpers -/

lemma hl_pos_of_htot {k d : ℕ} (htot : symHdrLen k + d ≤ k) :
    1 ≤ Nat.clog 2 (k + 2) ∧ 48 ≤ k ∧ 6 ≤ k := by
  have hlen : symProgLen = 170 := rfl
  have hv : vSymTM = 170 * 256 := by unfold vSymTM microStride; rw [hlen]
  have hhdr : 16711680 ≤ symHdrLen k := by
    unfold symHdrLen
    dsimp only
    rw [hv]
    have h1 : 8 ≤ 8 + Nat.clog 2 (k + 2) := by omega
    have h2 : 48 * (170 * 256) * 8 ≤ 48 * (170 * 256) * (8 + Nat.clog 2 (k + 2)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have hk2 : 2 ≤ k := by omega
  have hclog : 1 ≤ Nat.clog 2 (k + 2) := by
    by_contra h0
    have hz : Nat.clog 2 (k + 2) = 0 := by omega
    have hpow : k + 2 ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by decide) (k + 2)
    rw [hz, pow_zero] at hpow
    omega
  exact ⟨hclog, by omega, by omega⟩

lemma readEndmarkedTape_zero (bits : ℕ → Bool) (m : ℕ) :
    readEndmarkedTape bits m 0 = TapeSym.leftEnd := by
  simp [readEndmarkedTape]

lemma readEndmarkedTape_at {bits : ℕ → Bool} {m pos : ℕ} (hpos : pos < m) :
    readEndmarkedTape bits m (1 + pos) =
      if bits pos then TapeSym.bit1 else TapeSym.bit0 := by
  have hle : 1 + pos ≤ m := by omega
  simp [readEndmarkedTape, hle]

lemma readEndmarkedTape_end (bits : ℕ → Bool) (m : ℕ) :
    readEndmarkedTape bits m (1 + m) = TapeSym.rightEnd := by
  simp [readEndmarkedTape]

lemma symTapeOfList_append_blank (k : ℕ) (cells : List WorkSym) :
    symTapeOfList k (cells ++ [WorkSym.blank]) = symTapeOfList k cells := by
  funext idx
  unfold symTapeOfList
  by_cases h0 : idx.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
    by_cases hle : idx.val ≤ cells.length
    · have hle' : idx.val ≤ cells.length + 1 := by omega
      have hlt : idx.val - 1 < cells.length := by omega
      simp only [hle, ↓reduceIte, hle', List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt]
    · have hgt1 : ¬ cells.length + 1 ≤ cells.length := by omega
      by_cases heq : idx.val = cells.length + 1
      · simp [heq, hgt1, List.getD_eq_getElem?_getD]
      · have hgt : ¬ idx.val ≤ cells.length + 1 := by omega
        simp [hle, hgt]

lemma symTapeOfList_append_blanks (k : ℕ) (cells : List WorkSym) (n : ℕ) :
    symTapeOfList k (cells ++ List.replicate n WorkSym.blank) = symTapeOfList k cells := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [List.replicate_succ', ← List.append_assoc, symTapeOfList_append_blank, ih]

lemma flattenBlocks_append_singleton (bs : List (List WorkSym)) (b : List WorkSym) :
    flattenBlocks (bs ++ [b]) = flattenBlocks bs ++ b ++ [WorkSym.blank] := by
  induction bs with
  | nil => simp [flattenBlocks]
  | cons a as ih => simp [flattenBlocks, ih, List.append_assoc]

lemma symTapeOfList_flatten_append_singleton (k : ℕ)
    (bs : List (List WorkSym)) (b : List WorkSym) :
    symTapeOfList k (flattenBlocks (bs ++ [b])) =
      symTapeOfList k (flattenBlocks bs ++ b) := by
  rw [flattenBlocks_append_singleton, symTapeOfList_append_blank]

lemma blockStart_append_singleton (bs : List (List WorkSym)) (b : List WorkSym)
    {i : ℕ} (hi : i ≤ bs.length) :
    blockStart (bs ++ [b]) i = blockStart bs i := by
  induction bs generalizing i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [List.cons_append, blockStart]
      rw [ih (by simp at hi; omega)]

lemma blockStart_append_singleton_end (bs : List (List WorkSym)) (b : List WorkSym) :
    blockStart (bs ++ [b]) (bs.length + 1) =
      blockStart bs bs.length + b.length + 1 := by
  induction bs with
  | nil => simp [blockStart]
  | cons a as ih =>
    simp only [List.cons_append, List.length_cons, blockStart, ih]
    omega

lemma regBlock_pos (r : Fin 7) : 1 ≤ regBlock r ∧ regBlock r ≤ 7 := by
  unfold regBlock
  split_ifs <;> have := r.isLt <;> omega

lemma toBlocks_length (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) :
    (st.toBlocks l t bm lm).length = if st.lib = [] then 9 else 10 := by
  unfold SymTMState.toBlocks
  split_ifs <;> simp

lemma toBlocks_regBlock (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (r : Fin 7) :
    (st.toBlocks l t bm lm)[regBlock r]'(by
      have := regBlock_pos r
      rw [toBlocks_length]; split_ifs <;> omega) = regBlockList l (st.regs r) := by
  fin_cases r <;> rfl

lemma blockStart_toBlocks_le8 (l : ℕ) (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) {b : ℕ} (hb : b ≤ 8) :
    blockStart (st.toBlocks l t bm lm) b =
      if b = 0 then 0 else 6 + (b - 1) * (2 * l + 1) := by
  unfold SymTMState.toBlocks
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨
      b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8) with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    simp [blockStart, flagsBlock_length, regBlockList_length] <;> omega

lemma blockStart_toBlocks_9 (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) :
    blockStart (st.toBlocks l t bm lm) 9 =
      6 + 7 * (2 * l + 1) + 2 * (st.base.length + 1) + 1 := by
  unfold SymTMState.toBlocks
  simp [blockStart, blockStart_zero, flagsBlock_length, regBlockList_length, baseBlockList_length]
  omega

lemma blockStart_toBlocks_10 {l : ℕ} {st : SymTMState} (hlib : st.lib ≠ [])
    (t : Bool) (bm lm : Option ℕ) :
    blockStart (st.toBlocks l t bm lm) 10 =
      6 + 7 * (2 * l + 1) + 2 * (st.base.length + 1) + 1 + 2 * st.lib.length + 1 := by
  unfold SymTMState.toBlocks
  simp [hlib, blockStart, flagsBlock_length, regBlockList_length,
    baseBlockList_length, libBlockList_length]
  omega

lemma blockStart_toBlocks_le_work {p : SymbolicTermProg} {k : ℕ}
    (hwork : symWorkCells p k ≤ k) {st : SymTMState}
    (hbase : st.base.length ≤ p.numIn + p.numHid)
    (hlib : st.lib.length ≤ maxLibWires p)
    (t : Bool) (bm lm : Option ℕ) {i : ℕ}
    (hi : i ≤ (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm).length) :
    blockStart (st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) i ≤ k := by
  have h1 := blockStart_mono (blocks := st.toBlocks (Nat.clog 2 (k + 2)) t bm lm) hi
  have h2 := st.blockStart_total (l := Nat.clog 2 (k + 2)) t bm lm
  have h3 : 7 + 7 * (2 * Nat.clog 2 (k + 2) + 1) + 2 * (st.base.length + 1) + 1 +
      2 * st.lib.length ≤ symWorkCells p k := by
    unfold symWorkCells
    dsimp only
    omega
  omega

lemma toBlocks_set_flags (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (flags' : Fin 5 → Bool) :
    (st.toBlocks l t bm lm).set 0 (flagsBlock flags') =
      ({ st with flags := flags' } : SymTMState).toBlocks l t bm lm := by
  unfold SymTMState.toBlocks
  simp

lemma toBlocks_set_reg (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (r : Fin 7) (v : ℕ) :
    (st.toBlocks l t bm lm).set (regBlock r) (regBlockList l v) =
      ({ st with regs := Function.update st.regs r v } : SymTMState).toBlocks l t bm lm := by
  fin_cases r <;> simp [SymTMState.toBlocks, regBlock, Function.update]

lemma toBlocks_set_base (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (base' : List Bool) (t' : Bool) (bm' : Option ℕ) :
    (st.toBlocks l t bm lm).set 8 (baseBlockList base' t' bm') =
      ({ st with base := base' } : SymTMState).toBlocks l t' bm' lm := by
  unfold SymTMState.toBlocks
  simp

lemma toBlocks_set_lib {l : ℕ} {st : SymTMState} (hlib : st.lib ≠ [])
    (t : Bool) (bm lm : Option ℕ) (lib' : List Bool) (hlib' : lib' ≠ []) (lm' : Option ℕ) :
    (st.toBlocks l t bm lm).set 9 (libBlockList lib' lm') =
      ({ st with lib := lib' } : SymTMState).toBlocks l t bm lm' := by
  unfold SymTMState.toBlocks
  simp [hlib, hlib']

lemma flatMap_pair_length (f : ℕ → WorkSym) (c : WorkSym) :
    ∀ l : ℕ, ((List.range l).flatMap (fun j => [f j, c])).length = 2 * l
  | 0 => by simp
  | l' + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_pair_length f c l']
    simp [List.flatMap_cons, List.flatMap_nil]
    omega

lemma regBlockList_getElem_even_gen (f : ℕ → WorkSym) (c : WorkSym) :
    ∀ (l i : ℕ) (hi : i < l),
      ((List.range l).flatMap (fun j => [f j, c]))[2 * i]'(by
        rw [flatMap_pair_length]; omega) = f i := by
  intro l
  induction l with
  | zero => intro i hi; omega
  | succ l' ih =>
    intro i hi
    have hlen := flatMap_pair_length f c l'
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hil : i < l'
    · rw [List.getElem_append_left (by rw [hlen]; omega)]
      exact ih i hil
    · have hie : i = l' := by omega
      subst hie
      rw [List.getElem_append_right (by rw [hlen])]
      simp [hlen]

lemma regBlockList_getElem_even {l val i : ℕ} (hi : i < l) :
    (regBlockList l val)[2 * i]'(by rw [regBlockList_length]; omega) =
      if val.testBit (l - 1 - i) then WorkSym.one else WorkSym.zero :=
  regBlockList_getElem_even_gen
    (fun j => if val.testBit (l - 1 - j) then WorkSym.one else WorkSym.zero)
    WorkSym.zero l i hi

lemma regBlockList_getElem_odd_gen (f : ℕ → WorkSym) (c : WorkSym) :
    ∀ (l i : ℕ) (hi : i < l),
      ((List.range l).flatMap (fun j => [f j, c]))[2 * i + 1]'(by
        rw [flatMap_pair_length]; omega) = c := by
  intro l
  induction l with
  | zero => intro i hi; omega
  | succ l' ih =>
    intro i hi
    have hlen := flatMap_pair_length f c l'
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    by_cases hil : i < l'
    · rw [List.getElem_append_left (by rw [hlen]; omega)]
      exact ih i hil
    · have hie : i = l' := by omega
      subst hie
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

lemma regBlockList_getElem_odd {l val i : ℕ} (hi : i < l) :
    (regBlockList l val)[2 * i + 1]'(by rw [regBlockList_length]; omega) = WorkSym.zero :=
  regBlockList_getElem_odd_gen
    (fun j => if val.testBit (l - 1 - j) then WorkSym.one else WorkSym.zero)
    WorkSym.zero l i hi

lemma regBlockList_congr {l a b : ℕ}
    (h : ∀ i < l, a.testBit i = b.testBit i) :
    regBlockList l a = regBlockList l b := by
  apply List.ext_getElem
  · simp [regBlockList_length]
  · intro j hj1 hj2
    rw [regBlockList_length] at hj1
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < l := by omega
      have hL := regBlockList_getElem_even (l := l) (val := a) hi
      have hR := regBlockList_getElem_even (l := l) (val := b) hi
      have hbit := h (l - 1 - i) (by omega)
      simpa [show i + i = 2 * i by omega, hbit] using hL.trans (by rw [hbit]; exact hR.symm)
    · have hi : i < l := by omega
      have hL := regBlockList_getElem_odd (l := l) (val := a) hi
      have hR := regBlockList_getElem_odd (l := l) (val := b) hi
      simpa using hL.trans hR.symm

lemma regBlockList_eq_of_mod {l a b : ℕ} (h : a % 2 ^ l = b % 2 ^ l) :
    regBlockList l a = regBlockList l b := by
  apply regBlockList_congr
  intro i hi
  have ha := Nat.testBit_mod_two_pow a l i
  have hb := Nat.testBit_mod_two_pow b l i
  rw [h] at ha
  simp only [hi, decide_true, Bool.true_and] at ha hb
  rw [← ha, hb]

/-! ### Part 4B: Simple, Flag, Gate-TT, and AllocReg MicroOp Simulation Lemmas -/

lemma symNextAbs_jumpOp_lt {opIdx t : ℕ} (ht : t < symProgLen) :
    symNextAbs opIdx (.jumpOp t) < vSymTM := by
  dsimp only [symNextAbs]
  have hv : vSymTM = symProgLen * microStride := rfl
  rw [hv]
  exact Nat.mul_lt_mul_of_pos_right ht (by unfold microStride; decide)

lemma simStep_int {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s s' dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (hs : s < microStride) (hs' : s' < microStride)
    (wt wt'' : Fin (k + 1) → WorkSym)
    (w : WorkSym) (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) =
      ⟨w, md, mw, mk, .internal s'⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh')
    (hwt : (if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ w else wt) = wt'') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨opIdx * microStride + s', dh', wh', kh', wt''⟩ 1 := by
  have hsim := simStep_eq (h := h) (data := data) htot xData yAssign hop hs wt wt'' _ hst
    (symNextAbs_internal_lt hop hs') hdh hwh hkh hwt
  dsimp only [symNextAbs] at hsim
  exact hsim

lemma simStep0_int {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s' dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (hs' : s' < microStride)
    (wt wt'' : Fin (k + 1) → WorkSym)
    (w : WorkSym) (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) =
      ⟨w, md, mw, mk, .internal s'⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh')
    (hwt : (if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ w else wt) = wt'') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, kh, wt⟩
      ⟨opIdx * microStride + s', dh', wh', kh', wt''⟩ 1 := by
  simpa only [Nat.add_zero] using
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (by unfold microStride; decide) hs' wt wt'' w md mw mk hst hdh hwh hkh hwt

lemma simStep_jumpOp {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s tgt dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (hs : s < microStride) (htgt : tgt < symProgLen)
    (wt wt'' : Fin (k + 1) → WorkSym)
    (w : WorkSym) (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) =
      ⟨w, md, mw, mk, .jumpOp tgt⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh')
    (hwt : (if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ w else wt) = wt'') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨tgt * microStride, dh', wh', kh', wt''⟩ 1 := by
  have hsim := simStep_eq (h := h) (data := data) htot xData yAssign hop hs wt wt'' _ hst
    (symNextAbs_jumpOp_lt htgt) hdh hwh hkh hwt
  dsimp only [symNextAbs] at hsim
  exact hsim

lemma simStep0_jumpOp {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx tgt dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (htgt : tgt < symProgLen)
    (wt wt'' : Fin (k + 1) → WorkSym)
    (w : WorkSym) (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else WorkSym.blank) =
      ⟨w, md, mw, mk, .jumpOp tgt⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh')
    (hwt : (if hk1 : kh < k + 1 then Function.update wt ⟨kh, hk1⟩ w else wt) = wt'') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, kh, wt⟩
      ⟨tgt * microStride, dh', wh', kh', wt''⟩ 1 := by
  simpa only [Nat.add_zero] using
    simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
      (by unfold microStride; decide) htgt wt wt'' w md mw mk hst hdh hwh hkh hwt

lemma run_initStart {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .initStart)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 0, 0, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1, 1, 0, wt⟩ 1 := by
  intro prog
  have ⟨_, hk48, _⟩ := hl_pos_of_htot htot
  have hd_pos : 0 < d + 1 := Nat.zero_lt_succ d
  have hkh_pos : 0 < k + 1 := Nat.zero_lt_succ k
  have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d 0) (readEndmarkedTape yAssign k 0)
      (if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank) =
      ⟨if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank,
        .right, .right, .stay, .jumpOp (opIdx + 1)⟩ := by
    rw [hop_eq]; rfl
  exact simStep0_jumpOp (h := h) (data := data) htot xData yAssign hop hop1 wt wt
    _ .right .right .stay hst
    (by simp [stepHead, hd_pos]) (by simp [stepHead, hkh_pos]) (by simp [stepHead])
    (by simp [Function.update_eq_self])

lemma run_moveDataRight {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .moveDataRight)
    {dh : ℕ} (hdh : dh < d + 1) (wh kh : ℕ) (hkh : kh < k + 1)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, kh, wt⟩
      ⟨(opIdx + 1) * microStride, dh + 1, wh, kh, wt⟩ 1 := by
  intro prog
  have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank) =
      ⟨if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank,
        .right, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by
    rw [hop_eq]; rfl
  exact simStep0_jumpOp (h := h) (data := data) htot xData yAssign hop hop1 wt wt
    _ .right .stay .stay hst
    (by simp [stepHead, hdh]) rfl rfl (by rw [dif_pos hkh, dif_pos hkh, Function.update_eq_self])

lemma run_jump {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx target : ℕ} (hop : opIdx < symProgLen) (htgt : target < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .jump target)
    (dh wh kh : ℕ) (hkh : kh < k + 1) (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, kh, wt⟩
      ⟨target * microStride, dh, wh, kh, wt⟩ 1 := by
  intro prog
  have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank) =
      ⟨if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank,
        .stay, .stay, .stay, .jumpOp target⟩ := by
    rw [hop_eq]; rfl
  exact simStep0_jumpOp (h := h) (data := data) htot xData yAssign hop htgt wt wt
    _ .stay .stay .stay hst rfl rfl rfl (by rw [dif_pos hkh, dif_pos hkh, Function.update_eq_self])

lemma run_branchData {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx onZero onOne : ℕ} (hop : opIdx < symProgLen)
    (hz : onZero < symProgLen) (ho : onOne < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .branchData onZero onOne)
    {pos : ℕ} (hpos : pos < d) (wh kh : ℕ) (hkh : kh < k + 1)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let tgt := if xData pos then onOne else onZero
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, kh, wt⟩
      ⟨tgt * microStride, 1 + pos, wh, kh, wt⟩ 1 := by
  intro prog tgt
  have htgt : tgt < symProgLen := by dsimp only [tgt]; split_ifs <;> assumption
  have hds := readEndmarkedTape_at (bits := xData) hpos
  have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank) =
      ⟨if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank,
        .stay, .stay, .stay, .jumpOp tgt⟩ := by
    rw [hop_eq, hds]
    dsimp only [microStep, tgt]
    cases xData pos <;> simp
  exact simStep0_jumpOp (h := h) (data := data) htot xData yAssign hop htgt wt wt
    _ .stay .stay .stay hst rfl rfl rfl (by rw [dif_pos hkh, dif_pos hkh, Function.update_eq_self])

lemma run_initFlags {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .initFlags)
    (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks' := [flagsBlock (fun _ => false)]
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k []⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks blocks')⟩ 21 := by
  intro prog blocks'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  have hk1_0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : 0 < k + 1 then symTapeOfList k [] ⟨0, hk1⟩ else .blank) =
      ⟨.blank, .stay, .stay, .right, .internal 1⟩ := by
    rw [hop_eq, symTapeOfList_nil]; rfl
  have hsim0 := simStep0_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; decide) (symTapeOfList k []) (symTapeOfList k [])
    .blank .stay .stay .right hst0 rfl rfl (kh' := 1)
    (by simp [stepHead, show 0 < k by omega])
    (by rw [dif_pos hk1_0, symTapeOfList_nil, Function.update_eq_self])
  have hzeros : ∀ m ≤ 5,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, dh, wh, 1, symTapeOfList k []⟩
        ⟨opIdx * microStride + (1 + m), dh, wh, 1 + m,
          symTapeOfList k (List.replicate m WorkSym.zero)⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, List.replicate_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < 5 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hlen : (List.replicate m' WorkSym.zero).length = m' := List.length_replicate
      have hk1 : 1 + m' < k + 1 := by omega
      have hkh : 1 + m' < k := by omega
      have hs_str : 1 + m' < microStride := by unfold microStride; omega
      have hst_m : microStep opIdx (symProg.getD opIdx .haltReject) (1 + m')
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1' : 1 + m' < k + 1 then
            symTapeOfList k (List.replicate m' WorkSym.zero) ⟨1 + m', hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal (1 + m' + 1)⟩ := by
        rw [hop_eq]
        dsimp only [microStep]
        rw [if_neg (by omega), if_pos (by omega)]
      have hwt_m : (if hk1' : 1 + m' < k + 1 then
          Function.update (symTapeOfList k (List.replicate m' WorkSym.zero))
            ⟨1 + m', hk1'⟩ WorkSym.zero else symTapeOfList k (List.replicate m' WorkSym.zero)) =
          symTapeOfList k (List.replicate (m' + 1) WorkSym.zero) := by
        rw [dif_pos hk1]
        have hlen' : 1 + (List.replicate m' WorkSym.zero).length < k + 1 := by
          simp only [List.length_replicate]; exact hk1
        have hfin : (⟨1 + m', hk1⟩ : Fin (k + 1)) =
            ⟨1 + (List.replicate m' WorkSym.zero).length, hlen'⟩ :=
          Fin.ext (by simp)
        rw [hfin, symTapeOfList_update_append _ _ WorkSym.zero, List.replicate_succ']
      have hsim_m := simStep_int (h := h) (data := data) htot xData yAssign hop hs_str
        (by unfold microStride; omega) _ _ .zero .stay .stay .right hst_m
        rfl rfl (kh' := 1 + m' + 1) (by simp [stepHead, hkh]) hwt_m
      have hsim_m' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (1 + m'), dh, wh, 1 + m',
            symTapeOfList k (List.replicate m' WorkSym.zero)⟩
          ⟨opIdx * microStride + (1 + (m' + 1)), dh, wh, 1 + (m' + 1),
            symTapeOfList k (List.replicate (m' + 1) WorkSym.zero)⟩ 1 := by
        rw [show 1 + (m' + 1) = 1 + m' + 1 by omega]
        exact hsim_m
      exact hih.trans hsim_m'
  have h5 := hzeros 5 le_rfl
  have hblocks_eq : symTapeOfList k (List.replicate 5 WorkSym.zero) =
      symTapeOfList k (flattenBlocks blocks') := by
    have hfb : flagsBlock (fun _ => false) = List.replicate 5 WorkSym.zero := by
      apply List.ext_getElem
      · simp [flagsBlock_length]
      · intro i hi1 hi2
        simp [flagsBlock]
    dsimp only [blocks']
    rw [flattenBlocks, flattenBlocks, List.append_nil, hfb, symTapeOfList_append_blank]
  have hvalid : BlocksValid blocks' := by
    intro b hb
    simp only [blocks', List.mem_singleton] at hb
    subst hb
    exact flagsBlock_valid _
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 6 1 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [if_neg (by omega), if_neg (by omega), show 6 + s - 6 = s by omega])
    blocks' hvalid (a := 0) (by simp [blocks'])
    (by simp [blocks', blockStart, flagsBlock_length]; omega) dh wh
  have hbs0 : blockStart blocks' 0 = 0 := rfl
  have hbs1 : blockStart blocks' 1 = 6 := by simp [blocks', blockStart, flagsBlock_length]
  rw [hbs0, hbs1] at hret
  dsimp only [symNextAbs] at hret
  rw [hblocks_eq] at h5
  exact ((hsim0.trans h5).trans hret).mono (by omega)

lemma run_setFlag {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    {f : Fin 5} {v : Bool}
    (hop_eq : symProg.getD opIdx .haltReject = .setFlag f v)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags f v }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * (f.val + 1) + 1) := by
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  have hf_lt : 0 + 2 * (f.val + 1) < microStride := by
    have := f.isLt; unfold microStride; omega
  have hwf := run_writeFlagHelper (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 f v (.jumpOp (opIdx + 1)) hf_lt (symNextAbs_jumpOp_lt hop1)
    (fun s _ _ _ wks => by rw [Nat.zero_add]; rfl)
    st.flags (st.toBlocks l t bm lm).tail hk6 dh wh
  simpa [SymTMState.toBlocks, symNextAbs] using hwf

lemma flagsBlock_getElem (fl : Fin 5 → Bool) {i : ℕ} (hi : i < 5) :
    (flagsBlock fl)[i]'(by rw [flagsBlock_length]; exact hi) =
      if fl ⟨i, hi⟩ then WorkSym.one else WorkSym.zero := by
  interval_cases i <;> rfl

lemma toBlocks_read_flag {k l : ℕ} (hk6 : 6 ≤ k) (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) (f : Fin 5) :
    symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
      ⟨1 + f.val, by have := f.isLt; omega⟩ =
      if st.flags f then WorkSym.one else WorkSym.zero := by
  have h0lt : 0 < (st.toBlocks l t bm lm).length := by rw [toBlocks_length]; split_ifs <;> omega
  have hfv : f.val < ((st.toBlocks l t bm lm)[0]'h0lt).length := by
    simp [SymTMState.toBlocks, flagsBlock_length, f.isLt]
  have hk1' : blockStart (st.toBlocks l t bm lm) 0 + 1 + f.val < k + 1 := by
    have := blockStart_zero (st.toBlocks l t bm lm)
    have := f.isLt
    omega
  have hfin : (⟨1 + f.val, by have := f.isLt; omega⟩ : Fin (k + 1)) =
      ⟨blockStart (st.toBlocks l t bm lm) 0 + 1 + f.val, hk1'⟩ :=
    Fin.ext (by simp [blockStart_zero])
  rw [hfin, symTapeOfList_flatten_cell _ h0lt hfv]
  have h0_eq : (st.toBlocks l t bm lm)[0]'h0lt = flagsBlock st.flags := by
    simp [SymTMState.toBlocks]
  simp_rw [h0_eq]
  rw [flagsBlock_getElem st.flags f.isLt]

lemma toBlocks_update_flag {k l : ℕ} (hk6 : 6 ≤ k) (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) (f : Fin 5) (v : Bool) :
    Function.update (symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm)))
      ⟨1 + f.val, by have := f.isLt; omega⟩ (if v then WorkSym.one else WorkSym.zero) =
      symTapeOfList k (flattenBlocks
        (({ st with flags := Function.update st.flags f v } : SymTMState).toBlocks l t bm lm)) := by
  have hfv : f.val < (flagsBlock st.flags).length := by rw [flagsBlock_length]; exact f.isLt
  have hk1' : 1 + (blockStart (st.toBlocks l t bm lm) 0 + f.val) < k + 1 := by
    have := blockStart_zero (st.toBlocks l t bm lm)
    have := f.isLt
    omega
  have hfin : (⟨1 + f.val, by have := f.isLt; omega⟩ : Fin (k + 1)) =
      ⟨1 + (blockStart (st.toBlocks l t bm lm) 0 + f.val), hk1'⟩ :=
    Fin.ext (by simp [blockStart_zero])
  have hflat_lt : blockStart (st.toBlocks l t bm lm) 0 + f.val <
      (flattenBlocks (st.toBlocks l t bm lm)).length := by
    rw [flattenBlocks_length]
    have h0 : blockStart (st.toBlocks l t bm lm) 0 + (flagsBlock st.flags).length + 1 =
        blockStart (st.toBlocks l t bm lm) 1 := by
      have := (blockStart_succ (blocks := st.toBlocks l t bm lm) (i := 0)
        (by rw [toBlocks_length]; split_ifs <;> omega)).symm
      simpa [SymTMState.toBlocks] using this
    have h1 : blockStart (st.toBlocks l t bm lm) 1 ≤
        blockStart (st.toBlocks l t bm lm) (st.toBlocks l t bm lm).length :=
      blockStart_mono (by rw [toBlocks_length]; split_ifs <;> omega)
    simp [blockStart_zero, flagsBlock_length] at h0 h1 ⊢
    omega
  rw [hfin, symTapeOfList_update_at _ hflat_lt,
    flattenBlocks_set (by rw [toBlocks_length]; split_ifs <;> omega)
      (by simpa [SymTMState.toBlocks] using hfv)]
  have hset0 : (st.toBlocks l t bm lm)[0]'(by rw [toBlocks_length]; split_ifs <;> omega) =
      flagsBlock st.flags := by simp [SymTMState.toBlocks]
  have hfb_set : (flagsBlock st.flags).set f.val (if v then WorkSym.one else WorkSym.zero) =
      flagsBlock (Function.update st.flags f v) := by
    apply List.ext_getElem
    · simp [flagsBlock]
    · intro i hi1 hi2
      simp only [flagsBlock, List.length_set, List.length_ofFn] at hi1 hi2
      by_cases hif : i = f.val
      · subst hif
        rw [List.getElem_set_self (by simp [flagsBlock]), flagsBlock_getElem _ f.isLt]
        simp [Function.update_self]
      · rw [List.getElem_set_ne (by omega), flagsBlock_getElem _ hi1, flagsBlock_getElem _ hi2]
        have hne : (⟨i, hi2⟩ : Fin 5) ≠ f := Fin.ne_of_val_ne hif
        simp [Function.update_of_ne hne]
  rw [hset0, hfb_set, toBlocks_set_flags]

lemma run_readFlagFromData {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    {f : Fin 5}
    (hop_eq : symProg.getD opIdx .haltReject = .readFlagFromData f)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) {pos : ℕ} (hpos : pos < d)
    (wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags f (xData pos) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + 1), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * (f.val + 1) + 1) := by
  intro prog st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set n := f.val + 1
  have hn1 : 1 ≤ n := by omega
  have hn5 : n ≤ 5 := by have := f.isLt; omega
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  set wt' := symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
  have hfwd : ∀ m ≤ n,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
        ⟨opIdx * microStride + m, 1 + pos, wh, m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n := by omega
      have hm_f : m' < f.val + 1 := hm_lt
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : m' < k + 1 := by omega
      have hkh : m' < k := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) m'
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank) =
          ⟨if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank,
            .stay, .stay, .right, .internal (m' + 1)⟩ := by
        rw [hop_eq]
        dsimp only [microStep]
        rw [if_neg (by omega)]
        simp [writeFlagHelper, hm_f]
      have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; omega) (by unfold microStride; omega) wt wt
        _ .stay .stay .right hst rfl rfl (kh' := m' + 1) (by simp [stepHead, hkh])
        (by rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      exact hih.trans hsim
  have hfwd_n := hfwd n le_rfl
  have hk_n : n < k + 1 := by omega
  have hds := readEndmarkedTape_at (bits := xData) hpos
  have hst_w : microStep opIdx (symProg.getD opIdx .haltReject) n
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (if hk1' : n < k + 1 then wt ⟨n, hk1'⟩ else .blank) =
      ⟨if xData pos then .one else .zero, .right, .stay, .left, .internal (n + 1)⟩ := by
    rw [hop_eq, hds]
    dsimp only [microStep]
    rw [if_pos rfl]
    cases xData pos <;> simp [writeFlagHelper, n]
  have hwt_upd : (if hk1' : n < k + 1 then
      Function.update wt ⟨n, hk1'⟩ (if xData pos then WorkSym.one else WorkSym.zero) else wt) =
      wt' := by
    rw [dif_pos hk_n]
    have hfn : (⟨n, hk_n⟩ : Fin (k + 1)) = ⟨1 + f.val, by have := f.isLt; omega⟩ :=
      Fin.ext (by simp [n, Nat.add_comm])
    rw [hfn]
    exact toBlocks_update_flag (l := l) hk6 st t bm lm f (xData pos)
  have hdh_w : stepHead (1 + pos) (d + 1) .right = some (1 + (pos + 1)) := by
    simp [stepHead]; omega
  have hkh_w : stepHead n k .left = some (n - 1) := by
    simp [stepHead, show n ≠ 0 by omega]
  have hsim_w := simStep_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; omega) (by unfold microStride; omega) wt wt'
    _ .right .stay .left hst_w hdh_w rfl hkh_w hwt_upd
  have hback : ∀ m ≤ n - 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (n + 1), 1 + (pos + 1), wh, n - 1, wt'⟩
        ⟨opIdx * microStride + (n + 1 + m), 1 + (pos + 1), wh, n - 1 - m, wt'⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n - 1 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : n - 1 - m' < k + 1 := by omega
      have hst_b : microStep opIdx (symProg.getD opIdx .haltReject) (n + 1 + m')
          (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1' : n - 1 - m' < k + 1 then wt' ⟨n - 1 - m', hk1'⟩ else .blank) =
          ⟨if hk1' : n - 1 - m' < k + 1 then wt' ⟨n - 1 - m', hk1'⟩ else .blank,
            .stay, .stay, .left, .internal (n + 1 + m' + 1)⟩ := by
        rw [hop_eq]
        dsimp only [microStep]
        rw [if_neg (by omega)]
        unfold writeFlagHelper
        dsimp only
        rw [if_neg (by omega), if_neg (by omega),
          show n + 1 + m' - (n + 1) = m' by omega, if_pos (by omega), Nat.zero_add]
      have hsim_b := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; omega) (by unfold microStride; omega) wt' wt'
        _ .stay .stay .left hst_b rfl rfl (kh' := n - 1 - m' - 1)
        (by simp [stepHead, show n - 1 - m' ≠ 0 by omega])
        (by simp [hk1])
      have hcomb := hih.trans hsim_b
      rw [show n + 1 + (m' + 1) = n + 1 + m' + 1 by omega,
        show n - 1 - (m' + 1) = n - 1 - m' - 1 by omega]
      exact hcomb
  have hback_end := hback (n - 1) le_rfl
  simp only [Nat.sub_self] at hback_end
  have hk0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hst_fin : microStep opIdx (symProg.getD opIdx .haltReject) (n + 1 + (n - 1))
      (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
      (if hk1' : 0 < k + 1 then wt' ⟨0, hk1'⟩ else .blank) =
      ⟨if hk1' : 0 < k + 1 then wt' ⟨0, hk1'⟩ else .blank,
        .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by
    rw [hop_eq]
    dsimp only [microStep]
    rw [if_neg (by omega)]
    unfold writeFlagHelper
    dsimp only
    rw [if_neg (by omega), if_neg (by omega),
      show n + 1 + (n - 1) - (n + 1) = n - 1 by omega, if_neg (by omega)]
  have hsim_fin := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; omega) hop1 wt' wt' _ .stay .stay .stay hst_fin rfl rfl rfl
    (by rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
  exact (((hfwd_n.trans hsim_w).trans hback_end).trans hsim_fin).mono (by omega)

lemma run_branchFlag {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx onZero onOne : ℕ} (hop : opIdx < symProgLen)
    (hz : onZero < symProgLen) (ho : onOne < symProgLen)
    {f : Fin 5}
    (hop_eq : symProg.getD opIdx .haltReject = .branchFlag f onZero onOne)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let tgt := if st.flags f then onOne else onZero
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨tgt * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      (2 * f.val + 3) := by
  intro prog tgt
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set n := f.val + 1
  have hn5 : n ≤ 5 := by have := f.isLt; omega
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  have hfwd : ∀ m ≤ n,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, dh, wh, 0, wt⟩
        ⟨opIdx * microStride + m, dh, wh, m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : m' < k + 1 := by omega
      have hkh : m' < k := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) m'
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank) =
          ⟨if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank,
            .stay, .stay, .right, .internal (m' + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]; rw [if_pos hm_lt]
      have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; omega) (by unfold microStride; omega) wt wt
        _ .stay .stay .right hst rfl rfl (kh' := m' + 1) (by simp [stepHead, hkh])
        (by rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      exact hih.trans hsim
  have hfwd_n := hfwd n le_rfl
  have hk_n : n < k + 1 := by omega
  have hread_f : wt ⟨n, hk_n⟩ = if st.flags f then WorkSym.one else WorkSym.zero := by
    simpa [n, Nat.add_comm] using toBlocks_read_flag (l := l) hk6 st t bm lm f
  set sBranch := if st.flags f then n + 2 else n + 1
  have hsBranch_lt : sBranch < microStride := by
    unfold microStride; cases hfl : st.flags f <;> simp [sBranch, hfl] <;> omega
  have hst_r : microStep opIdx (symProg.getD opIdx .haltReject) n
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1' : n < k + 1 then wt ⟨n, hk1'⟩ else .blank) =
      ⟨if hk1' : n < k + 1 then wt ⟨n, hk1'⟩ else .blank,
        .stay, .stay, .left, .internal sBranch⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [if_neg (lt_irrefl n), if_pos rfl, dif_pos hk_n, hread_f]
    cases hfl : st.flags f <;> simp [sBranch, hfl, n]
  have hsim_r := simStep_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; omega) hsBranch_lt wt wt _ .stay .stay .left hst_r
    rfl rfl (kh' := f.val) (by simp [stepHead, show n ≠ 0 by omega]; omega)
    (by rw [dif_pos hk_n, dif_pos hk_n, Function.update_eq_self])
  have hback : ∀ m ≤ f.val,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + sBranch, dh, wh, f.val, wt⟩
        ⟨opIdx * microStride + sBranch, dh, wh, f.val - m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < f.val := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : f.val - m' < k + 1 := by omega
      have hpos_cell : 0 < f.val - m' := by omega
      have hread_cell : wt ⟨f.val - m', hk1⟩ ≠ WorkSym.blank := by
        have h0lt : 0 < (st.toBlocks l t bm lm).length := by
          rw [toBlocks_length]; split_ifs <;> omega
        have hidx_lt : f.val - m' - 1 < ((st.toBlocks l t bm lm)[0]'h0lt).length := by
          simp [SymTMState.toBlocks, flagsBlock_length]; omega
        have hk1' : blockStart (st.toBlocks l t bm lm) 0 + 1 + (f.val - m' - 1) < k + 1 := by
          rw [blockStart_zero]; omega
        have hfin : (⟨f.val - m', hk1⟩ : Fin (k + 1)) =
            ⟨blockStart (st.toBlocks l t bm lm) 0 + 1 + (f.val - m' - 1), hk1'⟩ :=
          Fin.ext (by simp [blockStart_zero]; omega)
        rw [hfin]
        dsimp only [wt]
        rw [symTapeOfList_flatten_cell _ h0lt hidx_lt]
        have hval := flagsBlock_valid st.flags
        exact hval.2 _ (by
          simp only [SymTMState.toBlocks] at hidx_lt
          exact List.getElem_mem hidx_lt)
      have hst_b : microStep opIdx (symProg.getD opIdx .haltReject) sBranch
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1' : f.val - m' < k + 1 then wt ⟨f.val - m', hk1'⟩ else .blank) =
          ⟨if hk1' : f.val - m' < k + 1 then wt ⟨f.val - m', hk1'⟩ else .blank,
            .stay, .stay, .left, .internal sBranch⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [dif_pos hk1]
        cases hfl : st.flags f <;> simp only [sBranch, hfl, ↓reduceIte, Bool.false_eq_true]
        · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg hread_cell]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hread_cell]
      have hsim_b := simStep_int (h := h) (data := data) htot xData yAssign hop
        hsBranch_lt hsBranch_lt wt wt _ .stay .stay .left hst_b
        rfl rfl (kh' := f.val - m' - 1)
        (by simp [stepHead, show f.val - m' ≠ 0 by omega])
        (by rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      rw [show f.val - (m' + 1) = f.val - m' - 1 by omega]
      exact hih.trans hsim_b
  have hback_end := hback f.val le_rfl
  simp only [Nat.sub_self] at hback_end
  have hk0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hwb0 : wt ⟨0, hk0⟩ = WorkSym.blank := symTapeOfList_zero _
  have htgt_lt : tgt < symProgLen := by dsimp only [tgt]; split_ifs <;> assumption
  have hst_fin : microStep opIdx (symProg.getD opIdx .haltReject) sBranch
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1' : 0 < k + 1 then wt ⟨0, hk1'⟩ else .blank) =
      ⟨WorkSym.blank, .stay, .stay, .stay, .jumpOp tgt⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [dif_pos hk0, hwb0]
    cases hfl : st.flags f <;> dsimp only [sBranch, tgt] <;>
      simp only [hfl, ↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> first | omega | rfl
  have hsim_fin := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
    hsBranch_lt htgt_lt wt wt .blank .stay .stay .stay hst_fin
    rfl rfl rfl (by rw [← hwb0]; exact Function.update_eq_self ⟨0, hk0⟩ wt)
  exact (((hfwd_n.trans hsim_r).trans hback_end).trans hsim_fin).mono (by omega)

lemma run_initOpAccFromIsXor {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .initOpAccFromIsXor)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with flags := Function.update st.flags 1 !(st.flags 2) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩ 8 := by
  intro prog st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  set wt' := symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
  have hwalk : ∀ m ≤ 3,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, dh, wh, 0, wt⟩
        ⟨opIdx * microStride + m, dh, wh, m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < 3 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : m' < k + 1 := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) m'
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank) =
          ⟨if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank,
            .stay, .stay, .right, .internal (m' + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]; rw [if_pos hm_lt]
      have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; omega) (by unfold microStride; omega) wt wt
        _ .stay .stay .right hst rfl rfl (kh' := m' + 1) (by simp [stepHead, show m' < k by omega])
        (by rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      exact hih.trans hsim
  have h3 := hwalk 3 le_rfl
  have hr2 := toBlocks_read_flag (l := l) hk6 st t bm lm 2
  change wt ⟨3, by omega⟩ = _ at hr2
  have hwt_upd : Function.update wt ⟨2, by omega⟩
      (if !(st.flags 2) then WorkSym.one else WorkSym.zero) = wt' :=
    toBlocks_update_flag (l := l) hk6 st t bm lm 1 !(st.flags 2)
  have h8 : ∀ wt0,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 8, dh, wh, 0, wt0⟩
        ⟨(opIdx + 1) * microStride, dh, wh, 0, wt0⟩ 1 := by
    intro wt0
    have hs8 : microStep opIdx (symProg.getD opIdx .haltReject) 8
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank) =
        ⟨if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank,
          .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by
      rw [hop_eq]; rfl
    exact simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
      (by unfold microStride; decide) hop1 wt0 wt0 _ .stay .stay .stay hs8 rfl rfl rfl
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  cases hfl : st.flags 2
  · have hs3 : microStep opIdx (symProg.getD opIdx .haltReject) 3
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 6⟩ := by
      rw [hop_eq, dif_pos (by omega), hr2, hfl]; rfl
    have hsim3 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 3) (s' := 6) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      .zero .stay .stay .left hs3 rfl rfl (kh := 3) (kh' := 2) (by simp [stepHead])
      (by have h3z : wt ⟨3, by omega⟩ = .zero := by rw [hr2, hfl]; rfl
          rw [dif_pos (by omega), ← h3z]; exact Function.update_eq_self ⟨3, by omega⟩ wt)
    have hs6 : microStep opIdx (symProg.getD opIdx .haltReject) 6
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 7⟩ := by rw [hop_eq]; rfl
    have hsim6 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 6) (s' := 7) (by unfold microStride; decide) (by unfold microStride; decide) wt wt'
      .one .stay .stay .left hs6 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
      (by rw [dif_pos (by omega), ← hwt_upd, hfl]; rfl)
    have hs7 : microStep opIdx (symProg.getD opIdx .haltReject) 7
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt' ⟨1, hk1'⟩ else .blank) =
        ⟨if hk1' : 1 < k + 1 then wt' ⟨1, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 8⟩ := by rw [hop_eq]; rfl
    have hsim7 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 7) (s' := 8) (by unfold microStride; decide) (by unfold microStride; decide) wt' wt'
      _ .stay .stay .left hs7 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact ((((h3.trans hsim3).trans hsim6).trans hsim7).trans (h8 wt')).mono (by omega)
  · have hs3 : microStep opIdx (symProg.getD opIdx .haltReject) 3
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 4⟩ := by
      rw [hop_eq, dif_pos (by omega), hr2, hfl]; rfl
    have hsim3 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 3) (s' := 4) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      .one .stay .stay .left hs3 rfl rfl (kh := 3) (kh' := 2) (by simp [stepHead])
      (by have h3o : wt ⟨3, by omega⟩ = .one := by rw [hr2, hfl]; rfl
          rw [dif_pos (by omega), ← h3o]; exact Function.update_eq_self ⟨3, by omega⟩ wt)
    have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 5⟩ := by rw [hop_eq]; rfl
    have hsim4 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 4) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt'
      .zero .stay .stay .left hs4 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
      (by rw [dif_pos (by omega), ← hwt_upd, hfl]; rfl)
    have hs5 : microStep opIdx (symProg.getD opIdx .haltReject) 5
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt' ⟨1, hk1'⟩ else .blank) =
        ⟨if hk1' : 1 < k + 1 then wt' ⟨1, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 8⟩ := by rw [hop_eq]; rfl
    have hsim5 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 5) (s' := 8) (by unfold microStride; decide) (by unfold microStride; decide) wt' wt'
      _ .stay .stay .left hs5 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact ((((h3.trans hsim3).trans hsim4).trans hsim5).trans (h8 wt')).mono (by omega)

lemma run_xorProgAcc {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .xorProgAcc)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let v := st.flags 0 || !(st.flags 1)
    let st' : SymTMState := { st with flags := Function.update st.flags 0 v }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩ 5 := by
  intro prog v st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  have hr0 := toBlocks_read_flag (l := l) hk6 st t bm lm 0
  have hr1 := toBlocks_read_flag (l := l) hk6 st t bm lm 1
  change wt ⟨1, by omega⟩ = _ at hr0
  change wt ⟨2, by omega⟩ = _ at hr1
  have hs0 : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1' : 0 < k + 1 then wt ⟨0, hk1'⟩ else .blank) =
      ⟨if hk1' : 0 < k + 1 then wt ⟨0, hk1'⟩ else .blank,
        .stay, .stay, .right, .internal 1⟩ := by rw [hop_eq]; rfl
  have hsim0 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, wt⟩
      ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩ 1 :=
    simStep0_int (h := h) (data := data) htot xData yAssign hop
      (s' := 1) (by unfold microStride; decide) wt wt _ .stay .stay .right hs0
      rfl rfl (kh' := 1) (by simp [stepHead, show (0 : ℕ) < k by omega])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  have htail0 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 4, dh, wh, 1, wt⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (({ st with flags := Function.update st.flags 0 false } :
          SymTMState).toBlocks l t bm lm))⟩ 2 := by
    have hu := toBlocks_update_flag (l := l) hk6 st t bm lm 0 false
    set wt0 := symTapeOfList k (flattenBlocks
      (({ st with flags := Function.update st.flags 0 false } : SymTMState).toBlocks l t bm lm))
    have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 6⟩ := by rw [hop_eq]; rfl
    have hsim4 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 4, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 6, dh, wh, 0, wt0⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 4) (s' := 6) (by unfold microStride; decide) (by unfold microStride; decide) wt wt0
        .zero .stay .stay .left hs4 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
        (by rw [dif_pos (by omega)]; exact hu)
    have hs6 : microStep opIdx (symProg.getD opIdx .haltReject) 6
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank) =
        ⟨if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank,
          .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
    have hsim6 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 6, dh, wh, 0, wt0⟩
        ⟨(opIdx + 1) * microStride, dh, wh, 0, wt0⟩ 1 :=
      simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
        (s := 6) (by unfold microStride; decide) hop1 wt0 wt0 _ .stay .stay .stay hs6
        rfl rfl rfl (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact hsim4.trans hsim6
  have htail1 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 5, dh, wh, 1, wt⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (({ st with flags := Function.update st.flags 0 true } :
          SymTMState).toBlocks l t bm lm))⟩ 2 := by
    have hu := toBlocks_update_flag (l := l) hk6 st t bm lm 0 true
    set wt1 := symTapeOfList k (flattenBlocks
      (({ st with flags := Function.update st.flags 0 true } : SymTMState).toBlocks l t bm lm))
    have hs5 : microStep opIdx (symProg.getD opIdx .haltReject) 5
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 6⟩ := by rw [hop_eq]; rfl
    have hsim5 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 5, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 6, dh, wh, 0, wt1⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 5) (s' := 6) (by unfold microStride; decide) (by unfold microStride; decide) wt wt1
        .one .stay .stay .left hs5 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
        (by rw [dif_pos (by omega)]; exact hu)
    have hs6 : microStep opIdx (symProg.getD opIdx .haltReject) 6
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 0 < k + 1 then wt1 ⟨0, hk1'⟩ else .blank) =
        ⟨if hk1' : 0 < k + 1 then wt1 ⟨0, hk1'⟩ else .blank,
          .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
    have hsim6 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 6, dh, wh, 0, wt1⟩
        ⟨(opIdx + 1) * microStride, dh, wh, 0, wt1⟩ 1 :=
      simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
        (s := 6) (by unfold microStride; decide) hop1 wt1 wt1 _ .stay .stay .stay hs6
        rfl rfl rfl (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact hsim5.trans hsim6
  cases hf0 : st.flags 0 <;> cases hf1 : st.flags 1
  · have hs1 : microStep opIdx (symProg.getD opIdx .haltReject) 1
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .right, .internal 2⟩ := by
      rw [hop_eq, dif_pos (by omega), hr0, hf0]; rfl
    have hsim1 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 1) (s' := 2) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .zero .stay .stay .right hs1 rfl rfl (kh := 1) (kh' := 2)
        (by simp [stepHead, show 1 < k by omega])
        (by have h1z : wt ⟨1, by omega⟩ = .zero := by rw [hr0, hf0]; rfl
            rw [dif_pos (by omega), ← h1z]; exact Function.update_eq_self ⟨1, by omega⟩ wt)
    have hs2 : microStep opIdx (symProg.getD opIdx .haltReject) 2
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 5⟩ := by
      rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl
    have hsim2 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 5, dh, wh, 1, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .zero .stay .stay .left hs2 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
        (by have h2z : wt ⟨2, by omega⟩ = .zero := by rw [hr1, hf1]; rfl
            rw [dif_pos (by omega), ← h2z]; exact Function.update_eq_self ⟨2, by omega⟩ wt)
    have hst' : st' = { st with flags := Function.update st.flags 0 true } := by
      simp [st', v, hf0, hf1]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hsim2).trans htail1
  · have hs1 : microStep opIdx (symProg.getD opIdx .haltReject) 1
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .right, .internal 2⟩ := by
      rw [hop_eq, dif_pos (by omega), hr0, hf0]; rfl
    have hsim1 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 1) (s' := 2) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .zero .stay .stay .right hs1 rfl rfl (kh := 1) (kh' := 2)
        (by simp [stepHead, show 1 < k by omega])
        (by have h1z : wt ⟨1, by omega⟩ = .zero := by rw [hr0, hf0]; rfl
            rw [dif_pos (by omega), ← h1z]; exact Function.update_eq_self ⟨1, by omega⟩ wt)
    have hs2 : microStep opIdx (symProg.getD opIdx .haltReject) 2
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 4⟩ := by
      rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl
    have hsim2 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 4, dh, wh, 1, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2) (s' := 4) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .one .stay .stay .left hs2 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
        (by have h2o : wt ⟨2, by omega⟩ = .one := by rw [hr1, hf1]; rfl
            rw [dif_pos (by omega), ← h2o]; exact Function.update_eq_self ⟨2, by omega⟩ wt)
    have hst' : st' = { st with flags := Function.update st.flags 0 false } := by
      simp [st', v, hf0, hf1]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hsim2).trans htail0
  · have hs1 : microStep opIdx (symProg.getD opIdx .haltReject) 1
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .right, .internal 3⟩ := by
      rw [hop_eq, dif_pos (by omega), hr0, hf0]; rfl
    have hsim1 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 3, dh, wh, 2, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 1) (s' := 3) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .one .stay .stay .right hs1 rfl rfl (kh := 1) (kh' := 2)
        (by simp [stepHead, show 1 < k by omega])
        (by have h1o : wt ⟨1, by omega⟩ = .one := by rw [hr0, hf0]; rfl
            rw [dif_pos (by omega), ← h1o]; exact Function.update_eq_self ⟨1, by omega⟩ wt)
    have hs3 : microStep opIdx (symProg.getD opIdx .haltReject) 3
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 5⟩ := by
      rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl
    have hsim3 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 3, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 5, dh, wh, 1, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 3) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .zero .stay .stay .left hs3 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
        (by have h2z : wt ⟨2, by omega⟩ = .zero := by rw [hr1, hf1]; rfl
            rw [dif_pos (by omega), ← h2z]; exact Function.update_eq_self ⟨2, by omega⟩ wt)
    have hst' : st' = { st with flags := Function.update st.flags 0 true } := by
      simp [st', v, hf0, hf1]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hsim3).trans htail1
  · have hs1 : microStep opIdx (symProg.getD opIdx .haltReject) 1
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .right, .internal 3⟩ := by
      rw [hop_eq, dif_pos (by omega), hr0, hf0]; rfl
    have hsim1 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩
        ⟨opIdx * microStride + 3, dh, wh, 2, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 1) (s' := 3) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .one .stay .stay .right hs1 rfl rfl (kh := 1) (kh' := 2)
        (by simp [stepHead, show 1 < k by omega])
        (by have h1o : wt ⟨1, by omega⟩ = .one := by rw [hr0, hf0]; rfl
            rw [dif_pos (by omega), ← h1o]; exact Function.update_eq_self ⟨1, by omega⟩ wt)
    have hs3 : microStep opIdx (symProg.getD opIdx .haltReject) 3
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 5⟩ := by
      rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl
    have hsim3 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 3, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 5, dh, wh, 1, wt⟩ 1 :=
      simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 3) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        .one .stay .stay .left hs3 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
        (by have h2o : wt ⟨2, by omega⟩ = .one := by rw [hr1, hf1]; rfl
            rw [dif_pos (by omega), ← h2o]; exact Function.update_eq_self ⟨2, by omega⟩ wt)
    have hst' : st' = { st with flags := Function.update st.flags 0 true } := by
      simp [st', v, hf0, hf1]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hsim3).trans htail1

lemma symTrans_haltAccept (ds ws : TapeSym) (wks : WorkSym) :
    symTrans (168 * microStride) ds ws wks = ⟨wks, .stay, .stay, .stay, vSymTM⟩ := by
  have h168 : symProg.getD 168 .haltReject = .haltAccept := rfl
  have hm0 : 0 < microStride := by unfold microStride; decide
  unfold symTrans
  dsimp only
  rw [Nat.mul_div_left _ hm0, Nat.mul_mod_left _ _, h168]
  rfl

lemma symTrans_haltReject (ds ws : TapeSym) (wks : WorkSym) :
    symTrans (169 * microStride) ds ws wks = ⟨wks, .stay, .stay, .stay, vSymTM + 1⟩ := by
  have h169 : symProg.getD 169 .haltReject = .haltReject := rfl
  have hm0 : 0 < microStride := by unfold microStride; decide
  unfold symTrans
  dsimp only
  rw [Nat.mul_div_left _ hm0, Nat.mul_mod_left _ _, h169]
  rfl

lemma run_finish {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    {dh wh : ℕ} (_hdh : dh ≤ d + 1) (_hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    ∃ steps ≤ 4, ∀ rem,
      qRunVM vSymTM d k prog xData yAssign (steps + rem)
        ⟨lblFinish * microStride, dh, wh, 0, wt⟩ = !(st.flags 0) := by
  intro prog wt
  have hspl : symProgLen = 170 := rfl
  have h167 : lblFinish < symProgLen := by rw [hspl]; unfold lblFinish; decide
  have h168 : 168 < symProgLen := by rw [hspl]; decide
  have h169 : 169 < symProgLen := by rw [hspl]; decide
  have hop167 : symProg.getD lblFinish .haltReject = .branchFlag 0 168 169 := rfl
  have hbf := run_branchFlag (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    h167 h168 h169 hop167 l st t bm lm dh wh
  rcases hbf with ⟨s1, hs1, hrun1⟩
  refine ⟨s1 + 1, by omega, fun rem => ?_⟩
  rw [Nat.add_assoc, hrun1]
  have hq : (if st.flags 0 then 169 else 168) * microStride < vSymTM := by
    have hv : vSymTM = symProgLen * microStride := rfl
    have hlt : (if st.flags 0 then 169 else 168) < symProgLen := by
      rw [hspl]; cases st.flags 0 <;> decide
    rw [hv]
    exact Nat.mul_lt_mul_of_pos_right hlt (by unfold microStride; decide)
  rw [Nat.add_comm 1 rem,
    qRunVM_step_symTrans (h := h) (data := data) htot xData yAssign rem
      ((if st.flags 0 then 169 else 168) * microStride) dh wh 0 hq wt]
  dsimp only
  cases hfl : st.flags 0
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [symTrans_haltAccept]
    dsimp only
    rw [if_pos rfl]
    have hdh_s : stepHead dh (d + 1) .stay = some dh := rfl
    have hwh_s : stepHead wh (k + 1) .stay = some wh := rfl
    have hkh_s : stepHead 0 k .stay = some 0 := rfl
    rw [hdh_s, hwh_s, hkh_s]
  · simp only [↓reduceIte, Bool.not_true]
    rw [symTrans_haltReject]
    dsimp only
    have hne : vSymTM + 1 ≠ vSymTM := by omega
    rw [if_neg hne, if_pos rfl]

lemma run_combineOpAcc {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .combineOpAcc)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ) (dh wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let v := if st.flags 2 then Bool.xor (st.flags 1) (st.flags 3) else st.flags 1 && st.flags 3
    let st' : SymTMState := { st with flags := Function.update st.flags 1 v }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩ 9 := by
  intro prog v st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  have hr1 := toBlocks_read_flag (l := l) hk6 st t bm lm 1
  have hr2 := toBlocks_read_flag (l := l) hk6 st t bm lm 2
  have hr3 := toBlocks_read_flag (l := l) hk6 st t bm lm 3
  change wt ⟨2, by omega⟩ = _ at hr1
  change wt ⟨3, by omega⟩ = _ at hr2
  change wt ⟨4, by omega⟩ = _ at hr3
  have hs0 : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1' : 0 < k + 1 then wt ⟨0, hk1'⟩ else .blank) =
      ⟨if hk1' : 0 < k + 1 then wt ⟨0, hk1'⟩ else .blank,
        .stay, .stay, .right, .internal 1⟩ := by rw [hop_eq]; rfl
  have hsim0 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, wt⟩
      ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩ 1 :=
    simStep0_int (h := h) (data := data) htot xData yAssign hop
      (s' := 1) (by unfold microStride; decide) wt wt _ .stay .stay .right hs0
      rfl rfl (kh' := 1) (by simp [stepHead, show (0 : ℕ) < k by omega])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  have hs1 : microStep opIdx (symProg.getD opIdx .haltReject) 1
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank) =
      ⟨if hk1' : 1 < k + 1 then wt ⟨1, hk1'⟩ else .blank,
        .stay, .stay, .right, .internal 2⟩ := by rw [hop_eq]; rfl
  have hsim1 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 1, dh, wh, 1, wt⟩
      ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 1) (s' := 2) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      _ .stay .stay .right hs1 rfl rfl (kh := 1) (kh' := 2)
      (by simp [stepHead, show 1 < k by omega])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  have htail0 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 9, dh, wh, 3, wt⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (({ st with flags := Function.update st.flags 1 false } :
          SymTMState).toBlocks l t bm lm))⟩ 4 := by
    have hu := toBlocks_update_flag (l := l) hk6 st t bm lm 1 false
    set wt0 := symTapeOfList k (flattenBlocks
      (({ st with flags := Function.update st.flags 1 false } : SymTMState).toBlocks l t bm lm))
    have hs9 : microStep opIdx (symProg.getD opIdx .haltReject) 9
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank) =
        ⟨if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 10⟩ := by rw [hop_eq]; rfl
    have hsim9 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 9) (s' := 10) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      _ .stay .stay .left hs9 rfl rfl (kh := 3) (kh' := 2) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    have hs10 : microStep opIdx (symProg.getD opIdx .haltReject) 10
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.zero, .stay, .stay, .left, .internal 13⟩ := by rw [hop_eq]; rfl
    have hsim10 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 10) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide) wt wt0
      .zero .stay .stay .left hs10 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
      (by rw [dif_pos (by omega)]; exact hu)
    have hs13 : microStep opIdx (symProg.getD opIdx .haltReject) 13
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt0 ⟨1, hk1'⟩ else .blank) =
        ⟨if hk1' : 1 < k + 1 then wt0 ⟨1, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 14⟩ := by rw [hop_eq]; rfl
    have hsim13 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 13) (s' := 14) (by unfold microStride; decide) (by unfold microStride; decide) wt0 wt0
      _ .stay .stay .left hs13 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    have hs14 : microStep opIdx (symProg.getD opIdx .haltReject) 14
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank) =
        ⟨if hk1' : 0 < k + 1 then wt0 ⟨0, hk1'⟩ else .blank,
          .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
    have hsim14 := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
      (s := 14) (by unfold microStride; decide) hop1 wt0 wt0 _ .stay .stay .stay hs14 rfl rfl rfl
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact ((hsim9.trans hsim10).trans hsim13).trans hsim14
  have htail1 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 11, dh, wh, 3, wt⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (({ st with flags := Function.update st.flags 1 true } :
          SymTMState).toBlocks l t bm lm))⟩ 4 := by
    have hu := toBlocks_update_flag (l := l) hk6 st t bm lm 1 true
    set wt1 := symTapeOfList k (flattenBlocks
      (({ st with flags := Function.update st.flags 1 true } : SymTMState).toBlocks l t bm lm))
    have hs11 : microStep opIdx (symProg.getD opIdx .haltReject) 11
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank) =
        ⟨if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 12⟩ := by rw [hop_eq]; rfl
    have hsim11 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 11) (s' := 12) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      _ .stay .stay .left hs11 rfl rfl (kh := 3) (kh' := 2) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    have hs12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨WorkSym.one, .stay, .stay, .left, .internal 13⟩ := by rw [hop_eq]; rfl
    have hsim12 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 12) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide) wt wt1
      .one .stay .stay .left hs12 rfl rfl (kh := 2) (kh' := 1) (by simp [stepHead])
      (by rw [dif_pos (by omega)]; exact hu)
    have hs13 : microStep opIdx (symProg.getD opIdx .haltReject) 13
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 1 < k + 1 then wt1 ⟨1, hk1'⟩ else .blank) =
        ⟨if hk1' : 1 < k + 1 then wt1 ⟨1, hk1'⟩ else .blank,
          .stay, .stay, .left, .internal 14⟩ := by rw [hop_eq]; rfl
    have hsim13 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 13) (s' := 14) (by unfold microStride; decide) (by unfold microStride; decide) wt1 wt1
      _ .stay .stay .left hs13 rfl rfl (kh := 1) (kh' := 0) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    have hs14 : microStep opIdx (symProg.getD opIdx .haltReject) 14
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 0 < k + 1 then wt1 ⟨0, hk1'⟩ else .blank) =
        ⟨if hk1' : 0 < k + 1 then wt1 ⟨0, hk1'⟩ else .blank,
          .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
    have hsim14 := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
      (s := 14) (by unfold microStride; decide) hop1 wt1 wt1 _ .stay .stay .stay hs14 rfl rfl rfl
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    exact ((hsim11.trans hsim12).trans hsim13).trans hsim14
  have hstep3 : ∀ (s2 : ℕ) (w2 : WorkSym) (s2n s3 : ℕ) (w3 : WorkSym) (s3n : ℕ)
      (w4 : WorkSym) (sfin : ℕ),
      s2 < microStride → s2n < microStride → s3 < microStride → s3n < microStride →
      sfin < microStride →
      microStep opIdx (symProg.getD opIdx .haltReject) 2
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 2 < k + 1 then wt ⟨2, hk1'⟩ else .blank) =
        ⟨w2, .stay, .stay, .right, .internal s2⟩ →
      microStep opIdx (symProg.getD opIdx .haltReject) s2
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 3 < k + 1 then wt ⟨3, hk1'⟩ else .blank) =
        ⟨w3, .stay, .stay, .right, .internal s3⟩ →
      microStep opIdx (symProg.getD opIdx .haltReject) s3
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
        ⟨w4, .stay, .stay, .left, .internal sfin⟩ →
      wt ⟨2, by omega⟩ = w2 → wt ⟨3, by omega⟩ = w3 → wt ⟨4, by omega⟩ = w4 →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + sfin, dh, wh, 3, wt⟩ 3 := by
    intro s2 w2 _ s3 w3 _ w4 sfin hs2 _ hs3 _ hsfin hm2 hms2 hms3 hw2 hw3 hw4
    have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2) (s' := s2) (by unfold microStride; decide) hs2 wt wt w2 .stay .stay .right hm2
      rfl rfl (kh := 2) (kh' := 3) (by simp [stepHead, show 2 < k by omega])
      (by rw [dif_pos (by omega), ← hw2]; exact Function.update_eq_self ⟨2, by omega⟩ wt)
    have hsims2 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := s2) (s' := s3) hs2 hs3 wt wt w3 .stay .stay .right hms2
      rfl rfl (kh := 3) (kh' := 4) (by simp [stepHead, show 3 < k by omega])
      (by rw [dif_pos (by omega), ← hw3]; exact Function.update_eq_self ⟨3, by omega⟩ wt)
    have hsims3 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := s3) (s' := sfin) hs3 hsfin wt wt w4 .stay .stay .left hms3
      rfl rfl (kh := 4) (kh' := 3) (by simp [stepHead])
      (by rw [dif_pos (by omega), ← hw4]; exact Function.update_eq_self ⟨4, by omega⟩ wt)
    exact (hsim2.trans hsims2).trans hsims3
  have hmid : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
      ⟨opIdx * microStride + (if v then 11 else 9), dh, wh, 3, wt⟩ 3 := by
    cases hf1 : st.flags 1 <;> cases hf2 : st.flags 2 <;> cases hf3 : st.flags 3
    · rw [show (if v then 11 else 9) = 9 by simp [v, hf1, hf2, hf3]]
      exact hstep3 3 .zero 3 4 .zero 4 .zero 9
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 9 by simp [v, hf1, hf2, hf3]]
      exact hstep3 3 .zero 3 4 .zero 4 .one 9
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 9 by simp [v, hf1, hf2, hf3]]
      exact hstep3 3 .zero 3 7 .one 7 .zero 9
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 11 by simp [v, hf1, hf2, hf3]]
      exact hstep3 3 .zero 3 7 .one 7 .one 11
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 9 by simp [v, hf1, hf2, hf3]]
      exact hstep3 5 .one 5 6 .zero 6 .zero 9
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 11 by simp [v, hf1, hf2, hf3]]
      exact hstep3 5 .one 5 6 .zero 6 .one 11
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 11 by simp [v, hf1, hf2, hf3]]
      exact hstep3 5 .one 5 8 .one 8 .zero 11
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
    · rw [show (if v then 11 else 9) = 9 by simp [v, hf1, hf2, hf3]]
      exact hstep3 5 .one 5 8 .one 8 .one 9
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide) (by unfold microStride; decide)
        (by unfold microStride; decide)
        (by rw [hop_eq, dif_pos (by omega), hr1, hf1]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr2, hf2]; rfl)
        (by rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl)
        (by rw [hr1, hf1]; rfl) (by rw [hr2, hf2]; rfl) (by rw [hr3, hf3]; rfl)
  cases hv : v
  · have hmid0 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 9, dh, wh, 3, wt⟩ 3 := by
      rw [show (9 : ℕ) = if v then 11 else 9 by rw [hv]; rfl]
      exact hmid
    have hst' : st' = { st with flags := Function.update st.flags 1 false } := by simp [st', hv]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hmid0).trans htail0
  · have hmid1 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 2, dh, wh, 2, wt⟩
        ⟨opIdx * microStride + 11, dh, wh, 3, wt⟩ 3 := by
      rw [show (11 : ℕ) = if v then 11 else 9 by rw [hv]; rfl]
      exact hmid
    have hst' : st' = { st with flags := Function.update st.flags 1 true } := by simp [st', hv]
    rw [hst']
    exact ((hsim0.trans hsim1).trans hmid1).trans htail1

lemma run_evalGateTT {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .evalGateTT)
    (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    {pos : ℕ} (hpos4 : pos + 4 ≤ d) (wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let idx := (if st.flags 3 then 2 else 0) + (if st.flags 4 then 1 else 0)
    let st' : SymTMState := { st with flags := Function.update st.flags 3 (xData (pos + idx)) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0,
        symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + 4), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩ 15 := by
  intro prog idx st'
  have ⟨_, _, hk6⟩ := hl_pos_of_htot htot
  set wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
  set wt' := symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
  have hr3 := toBlocks_read_flag (l := l) hk6 st t bm lm 3
  have hr4 := toBlocks_read_flag (l := l) hk6 st t bm lm 4
  change wt ⟨4, by omega⟩ = _ at hr3
  change wt ⟨5, by omega⟩ = _ at hr4
  have hwalk4 : ∀ m ≤ 4,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
        ⟨opIdx * microStride + m, 1 + pos, wh, m, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < 4 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1 : m' < k + 1 := by omega
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) m'
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank) =
          ⟨if hk1' : m' < k + 1 then wt ⟨m', hk1'⟩ else .blank,
            .stay, .stay, .right, .internal (m' + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]; rw [if_pos hm_lt]
      have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := m') (s' := m' + 1) (by unfold microStride; omega) (by unfold microStride; omega)
        wt wt _ .stay .stay .right hst rfl rfl (kh := m') (kh' := m' + 1)
        (by simp [stepHead, show m' < k by omega])
        (by rw [dif_pos hk1, dif_pos hk1, Function.update_eq_self])
      exact hih.trans hsim
  have h4 := hwalk4 4 le_rfl
  have htail : ∀ (b : Bool),
      let wtB := symTapeOfList k (flattenBlocks
        (({ st with flags := Function.update st.flags 3 b } : SymTMState).toBlocks l t bm lm))
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if b then 34 else 26), 1 + (pos + 4), wh, 4, wt⟩
        ⟨(opIdx + 1) * microStride, 1 + (pos + 4), wh, 0, wtB⟩ 5 := by
    intro b wtB
    have hu : Function.update wt ⟨4, by omega⟩ (if b then WorkSym.one else WorkSym.zero) = wtB :=
      toBlocks_update_flag (l := l) hk6 st t bm lm 3 b
    have hback : ∀ (base : ℕ), base = 27 ∨ base = 35 →
        ∀ m ≤ 3,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + base, 1 + (pos + 4), wh, 3, wtB⟩
            ⟨opIdx * microStride + (base + m), 1 + (pos + 4), wh, 3 - m, wtB⟩ m := by
      intro base hbase m
      induction m with
      | zero => intro _; simp only [Nat.add_zero, Nat.sub_zero]; exact Simulates.refl _
      | succ m' ih =>
        intro hm'
        have hm_lt : m' < 3 := by omega
        have hih := ih (Nat.le_of_lt hm_lt)
        have hk1 : 3 - m' < k + 1 := by omega
        have hst : microStep opIdx (symProg.getD opIdx .haltReject) (base + m')
            (readEndmarkedTape xData d (1 + (pos + 4))) (readEndmarkedTape yAssign k wh)
            (if hk1' : 3 - m' < k + 1 then wtB ⟨3 - m', hk1'⟩ else .blank) =
            ⟨if hk1' : 3 - m' < k + 1 then wtB ⟨3 - m', hk1'⟩ else .blank,
              .stay, .stay, .left, .internal (base + m' + 1)⟩ := by
          rw [hop_eq]; dsimp only [microStep]
          rcases hbase with rfl | rfl <;>
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_neg (by omega), if_neg (by omega)]
              try (rw [if_pos (by omega), if_pos (by omega)])
              try (rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
        have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
          (by unfold microStride; rcases hbase with rfl | rfl <;> omega)
          (by unfold microStride; rcases hbase with rfl | rfl <;> omega)
          wtB wtB _ .stay .stay .left hst rfl rfl (kh' := 3 - m' - 1)
          (by simp [stepHead, show 3 - m' ≠ 0 by omega])
          (by simp [hk1])
        have htr := hih.trans hsim
        rw [show base + (m' + 1) = base + m' + 1 by omega]
        exact htr
    cases b
    · have hs26 : microStep opIdx (symProg.getD opIdx .haltReject) 26
          (readEndmarkedTape xData d (1 + (pos + 4))) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .left, .internal 27⟩ := by rw [hop_eq]; rfl
      have hsim26 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 26) (s' := 27) (by unfold microStride; decide) (by unfold microStride; decide) wt wtB
        .zero .stay .stay .left hs26 rfl rfl (kh := 4) (kh' := 3) (by simp [stepHead])
        (by rw [dif_pos (by omega)]; exact hu)
      have hb3 := hback 27 (Or.inl rfl) 3 le_rfl
      simp only [Nat.sub_self] at hb3
      have hs30 : microStep opIdx (symProg.getD opIdx .haltReject) 30
          (readEndmarkedTape xData d (1 + (pos + 4))) (readEndmarkedTape yAssign k wh)
          (if hk1' : 0 < k + 1 then wtB ⟨0, hk1'⟩ else .blank) =
          ⟨if hk1' : 0 < k + 1 then wtB ⟨0, hk1'⟩ else .blank,
            .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
      have hsim30 := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
        (s := 30) (by unfold microStride; decide) hop1 wtB wtB _ .stay .stay .stay hs30
        rfl rfl (kh := 0) rfl
        (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
      exact (hsim26.trans hb3).trans hsim30
    · have hs34 : microStep opIdx (symProg.getD opIdx .haltReject) 34
          (readEndmarkedTape xData d (1 + (pos + 4))) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.one, .stay, .stay, .left, .internal 35⟩ := by rw [hop_eq]; rfl
      have hsim34 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 34) (s' := 35) (by unfold microStride; decide) (by unfold microStride; decide) wt wtB
        .one .stay .stay .left hs34 rfl rfl (kh := 4) (kh' := 3) (by simp [stepHead])
        (by rw [dif_pos (by omega)]; exact hu)
      have hb3 := hback 35 (Or.inr rfl) 3 le_rfl
      simp only [Nat.sub_self] at hb3
      have hs38 : microStep opIdx (symProg.getD opIdx .haltReject) 38
          (readEndmarkedTape xData d (1 + (pos + 4))) (readEndmarkedTape yAssign k wh)
          (if hk1' : 0 < k + 1 then wtB ⟨0, hk1'⟩ else .blank) =
          ⟨if hk1' : 0 < k + 1 then wtB ⟨0, hk1'⟩ else .blank,
            .stay, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by rw [hop_eq]; rfl
      have hsim38 := simStep_jumpOp (h := h) (data := data) htot xData yAssign hop
        (s := 38) (by unfold microStride; decide) hop1 wtB wtB _ .stay .stay .stay hs38
        rfl rfl (kh := 0) rfl
        (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
      exact (hsim34.trans hb3).trans hsim38
  have hskip_one : ∀ (s s' : ℕ) (p : ℕ), p < d → (s = 23 ∨ s = 24) → s' = s + 1 →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + s, 1 + p, wh, 5, wt⟩
        ⟨opIdx * microStride + s', 1 + (p + 1), wh, 5, wt⟩ 1 := by
    intro s s' p hp hsm hs'
    have hs_lt : s < microStride := by
      unfold microStride; rcases hsm with rfl | rfl <;> decide
    have hs'_lt : s' < microStride := by
      unfold microStride; subst hs'; rcases hsm with rfl | rfl <;> decide
    have hst : microStep opIdx (symProg.getD opIdx .haltReject) s
        (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
        (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
        ⟨if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank,
          .right, .stay, .stay, .internal s'⟩ := by
      rw [hop_eq, hs']; dsimp only [microStep]
      rcases hsm with rfl | rfl <;> simp
    exact simStep_int (h := h) (data := data) htot xData yAssign (s := s) (s' := s')
      (dh := 1 + p) (wh := wh) (kh := 5) hop hs_lt hs'_lt wt wt
      _ .right .stay .stay hst (dh' := 1 + (p + 1))
      (by simp [stepHead, show 1 + p < d + 1 by omega]; omega) rfl rfl
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  have hskip25 : ∀ p, p < d →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 25, 1 + p, wh, 5, wt⟩
        ⟨opIdx * microStride + 34, 1 + (p + 1), wh, 4, wt⟩ 1 := by
    intro p hp
    have hst : microStep opIdx (symProg.getD opIdx .haltReject) 25
        (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
        (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
        ⟨if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank,
          .right, .stay, .left, .internal 34⟩ := by rw [hop_eq]; rfl
    exact simStep_int (h := h) (data := data) htot xData yAssign (s := 25) (s' := 34)
      (dh := 1 + p) (wh := wh) (kh := 5) hop
      (by unfold microStride; decide) (by unfold microStride; decide) wt wt
      _ .right .stay .left hst (dh' := 1 + (p + 1))
      (by simp [stepHead, show 1 + p < d + 1 by omega]; omega)
      rfl (kh' := 4) (by simp [stepHead])
      (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
  have hscan : ∀ j ≤ 3, idx = j →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (7 + 4 * j), 1 + pos, wh, 5, wt⟩
        ⟨opIdx * microStride + (if xData (pos + j) then 34 else 26),
          1 + (pos + 4), wh, 4, wt⟩ 4 := by
    intro j hj3 hij
    have hd_step : ∀ (s s' : ℕ) (p : ℕ), p < d → 7 ≤ s → s < 23 → s' < microStride →
        microStep opIdx (symProg.getD opIdx .haltReject) s
          (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank,
            .right, .stay, .stay, .internal s'⟩ →
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + s, 1 + p, wh, 5, wt⟩
          ⟨opIdx * microStride + s', 1 + (p + 1), wh, 5, wt⟩ 1 := by
      intro s s' p hp hs7 hs23 hs' hm
      exact simStep_int (h := h) (data := data) htot xData yAssign (s := s) (s' := s')
        (dh := 1 + p) (wh := wh) (kh := 5) hop (by unfold microStride; omega) hs' wt wt
        _ .right .stay .stay hm (dh' := 1 + (p + 1))
        (by simp [stepHead, show 1 + p < d + 1 by omega]; omega) rfl rfl
        (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    have hd_end : ∀ (s s' : ℕ) (p : ℕ), p < d → 7 ≤ s → s < 23 → s' < microStride →
        microStep opIdx (symProg.getD opIdx .haltReject) s
          (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank,
            .right, .stay, .left, .internal s'⟩ →
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + s, 1 + p, wh, 5, wt⟩
          ⟨opIdx * microStride + s', 1 + (p + 1), wh, 4, wt⟩ 1 := by
      intro s s' p hp hs7 hs23 hs' hm
      exact simStep_int (h := h) (data := data) htot xData yAssign (s := s) (s' := s')
        (dh := 1 + p) (wh := wh) (kh := 5) hop (by unfold microStride; omega) hs' wt wt
        _ .right .stay .left hm (dh' := 1 + (p + 1))
        (by simp [stepHead, show 1 + p < d + 1 by omega]; omega) rfl (kh' := 4)
        (by simp [stepHead])
        (by rw [dif_pos (by omega), dif_pos (by omega), Function.update_eq_self])
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · have ha : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 7, 1 + pos, wh, 5, wt⟩
          ⟨opIdx * microStride + (if xData (pos + 0) then 23 else 8),
            1 + (pos + 1), wh, 5, wt⟩ 1 := by
        refine hd_step 7 _ pos (by omega) (by omega) (by omega)
          (by unfold microStride; cases xData (pos + 0) <;> decide) ?_
        have hds := readEndmarkedTape_at (bits := xData) (show pos < d by omega)
        rw [hop_eq, hds]
        dsimp only [microStep]; cases xData (pos + 0) <;> simp
      cases hx : xData (pos + 0)
      · have ha0 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 7, 1 + pos, wh, 5, wt⟩
            ⟨opIdx * microStride + 8, 1 + (pos + 1), wh, 5, wt⟩ 1 := by
          rw [show (8 : ℕ) = if xData (pos + 0) then 23 else 8 by rw [hx]; rfl]
          exact ha
        have hb := hd_step 8 9 (pos + 1) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        have hc := hd_step 9 10 (pos + 2) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        have hd := hd_end 10 26 (pos + 3) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        rw [show pos + 4 = pos + 1 + 1 + 1 + 1 by omega]
        exact ((ha0.trans hb).trans hc).trans hd
      · have ha1 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 7, 1 + pos, wh, 5, wt⟩
            ⟨opIdx * microStride + 23, 1 + (pos + 1), wh, 5, wt⟩ 1 := by
          rw [show (23 : ℕ) = if xData (pos + 0) then 23 else 8 by rw [hx]; rfl]
          exact ha
        have hb := hskip_one 23 24 (pos + 1) (by omega) (Or.inl rfl) rfl
        have hc := hskip_one 24 25 (pos + 2) (by omega) (Or.inr rfl) rfl
        have hd := hskip25 (pos + 3) (by omega)
        rw [show pos + 4 = pos + 1 + 1 + 1 + 1 by omega]
        exact ((ha1.trans hb).trans hc).trans hd
    · have ha := hd_step 11 12 pos (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hb : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 12, 1 + (pos + 1), wh, 5, wt⟩
          ⟨opIdx * microStride + (if xData (pos + 1) then 24 else 13),
            1 + (pos + 2), wh, 5, wt⟩ 1 := by
        refine hd_step 12 _ (pos + 1) (by omega) (by omega) (by omega)
          (by unfold microStride; cases xData (pos + 1) <;> decide) ?_
        rw [hop_eq, readEndmarkedTape_at (bits := xData) (by omega)]
        dsimp only [microStep]; cases xData (pos + 1) <;> simp
      cases hx : xData (pos + 1)
      · have hb0 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 12, 1 + (pos + 1), wh, 5, wt⟩
            ⟨opIdx * microStride + 13, 1 + (pos + 2), wh, 5, wt⟩ 1 := by
          rw [show (13 : ℕ) = if xData (pos + 1) then 24 else 13 by rw [hx]; rfl]
          exact hb
        have hc := hd_step 13 14 (pos + 2) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        have hd := hd_end 14 26 (pos + 3) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        rw [show pos + 4 = pos + 2 + 1 + 1 by omega]
        exact ((ha.trans hb0).trans hc).trans hd
      · have hb1 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 12, 1 + (pos + 1), wh, 5, wt⟩
            ⟨opIdx * microStride + 24, 1 + (pos + 2), wh, 5, wt⟩ 1 := by
          rw [show (24 : ℕ) = if xData (pos + 1) then 24 else 13 by rw [hx]; rfl]
          exact hb
        have hc := hskip_one 24 25 (pos + 2) (by omega) (Or.inr rfl) rfl
        have hd := hskip25 (pos + 3) (by omega)
        rw [show pos + 4 = pos + 2 + 1 + 1 by omega]
        exact ((ha.trans hb1).trans hc).trans hd
    · have ha := hd_step 15 16 pos (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hb := hd_step 16 17 (pos + 1) (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hc : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 17, 1 + (pos + 2), wh, 5, wt⟩
          ⟨opIdx * microStride + (if xData (pos + 2) then 25 else 18),
            1 + (pos + 3), wh, 5, wt⟩ 1 := by
        refine hd_step 17 _ (pos + 2) (by omega) (by omega) (by omega)
          (by unfold microStride; cases xData (pos + 2) <;> decide) ?_
        rw [hop_eq, readEndmarkedTape_at (bits := xData) (by omega)]
        dsimp only [microStep]; cases xData (pos + 2) <;> simp
      cases hx : xData (pos + 2)
      · have hc0 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 17, 1 + (pos + 2), wh, 5, wt⟩
            ⟨opIdx * microStride + 18, 1 + (pos + 3), wh, 5, wt⟩ 1 := by
          rw [show (18 : ℕ) = if xData (pos + 2) then 25 else 18 by rw [hx]; rfl]
          exact hc
        have hd := hd_end 18 26 (pos + 3) (by omega) (by omega) (by omega)
          (by unfold microStride; decide) (by rw [hop_eq]; rfl)
        rw [show pos + 4 = pos + 3 + 1 by omega]
        exact ((ha.trans hb).trans hc0).trans hd
      · have hc1 : Simulates d k prog xData yAssign
            ⟨opIdx * microStride + 17, 1 + (pos + 2), wh, 5, wt⟩
            ⟨opIdx * microStride + 25, 1 + (pos + 3), wh, 5, wt⟩ 1 := by
          rw [show (25 : ℕ) = if xData (pos + 2) then 25 else 18 by rw [hx]; rfl]
          exact hc
        have hd := hskip25 (pos + 3) (by omega)
        rw [show pos + 4 = pos + 3 + 1 by omega]
        exact ((ha.trans hb).trans hc1).trans hd
    · have ha := hd_step 19 20 pos (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hb := hd_step 20 21 (pos + 1) (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hc := hd_step 21 22 (pos + 2) (by omega) (by omega) (by omega)
        (by unfold microStride; decide) (by rw [hop_eq]; rfl)
      have hd : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 22, 1 + (pos + 3), wh, 5, wt⟩
          ⟨opIdx * microStride + (if xData (pos + 3) then 34 else 26),
            1 + (pos + 4), wh, 4, wt⟩ 1 := by
        refine hd_end 22 _ (pos + 3) (by omega) (by omega) (by omega)
          (by unfold microStride; cases xData (pos + 3) <;> decide) ?_
        rw [hop_eq, readEndmarkedTape_at (bits := xData) (by omega)]
        dsimp only [microStep]; cases xData (pos + 3) <;> simp
      rw [show pos + 1 + 1 + 1 = pos + 3 by omega] at hc
      exact ((ha.trans hb).trans hc).trans hd
  have hdispatch : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 4, 1 + pos, wh, 4, wt⟩
      ⟨opIdx * microStride + (7 + 4 * idx), 1 + pos, wh, 5, wt⟩ 2 := by
    cases hf3 : st.flags 3 <;> cases hf4 : st.flags 4
    · have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 5⟩ := by
        rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl
      have hsim4 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 4, 1 + pos, wh, 4, wt⟩
          ⟨opIdx * microStride + 5, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 4) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .zero .stay .stay .right hs4 rfl rfl (kh := 4) (kh' := 5)
          (by simp [stepHead, show 4 < k by omega])
          (by have h3z : wt ⟨4, by omega⟩ = .zero := by rw [hr3, hf3]; rfl
              rw [dif_pos (by omega), ← h3z]; exact Function.update_eq_self ⟨4, by omega⟩ wt)
      have hs5 : microStep opIdx (symProg.getD opIdx .haltReject) 5
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .stay, .internal 7⟩ := by
        rw [hop_eq, dif_pos (by omega), hr4, hf4]; rfl
      have hsim5 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 5, 1 + pos, wh, 5, wt⟩
          ⟨opIdx * microStride + 7, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 5) (s' := 7) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .zero .stay .stay .stay hs5 rfl rfl (kh := 5) rfl
          (by have h4z : wt ⟨5, by omega⟩ = .zero := by rw [hr4, hf4]; rfl
              rw [dif_pos (by omega), ← h4z]; exact Function.update_eq_self ⟨5, by omega⟩ wt)
      rw [show (7 + 4 * idx) = 7 by simp [idx, hf3, hf4]]
      exact hsim4.trans hsim5
    · have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal 5⟩ := by
        rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl
      have hsim4 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 4, 1 + pos, wh, 4, wt⟩
          ⟨opIdx * microStride + 5, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 4) (s' := 5) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .zero .stay .stay .right hs4 rfl rfl (kh := 4) (kh' := 5)
          (by simp [stepHead, show 4 < k by omega])
          (by have h3z : wt ⟨4, by omega⟩ = .zero := by rw [hr3, hf3]; rfl
              rw [dif_pos (by omega), ← h3z]; exact Function.update_eq_self ⟨4, by omega⟩ wt)
      have hs5 : microStep opIdx (symProg.getD opIdx .haltReject) 5
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨.one, .stay, .stay, .stay, .internal 11⟩ := by
        rw [hop_eq, dif_pos (by omega), hr4, hf4]; rfl
      have hsim5 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 5, 1 + pos, wh, 5, wt⟩
          ⟨opIdx * microStride + 11, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 5) (s' := 11) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .one .stay .stay .stay hs5 rfl rfl (kh := 5) rfl
          (by have h4o : wt ⟨5, by omega⟩ = .one := by rw [hr4, hf4]; rfl
              rw [dif_pos (by omega), ← h4o]; exact Function.update_eq_self ⟨5, by omega⟩ wt)
      rw [show (7 + 4 * idx) = 11 by simp [idx, hf3, hf4]]
      exact hsim4.trans hsim5
    · have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.one, .stay, .stay, .right, .internal 6⟩ := by
        rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl
      have hsim4 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 4, 1 + pos, wh, 4, wt⟩
          ⟨opIdx * microStride + 6, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 4) (s' := 6) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .one .stay .stay .right hs4 rfl rfl (kh := 4) (kh' := 5)
          (by simp [stepHead, show 4 < k by omega])
          (by have h3o : wt ⟨4, by omega⟩ = .one := by rw [hr3, hf3]; rfl
              rw [dif_pos (by omega), ← h3o]; exact Function.update_eq_self ⟨4, by omega⟩ wt)
      have hs6 : microStep opIdx (symProg.getD opIdx .haltReject) 6
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨.zero, .stay, .stay, .stay, .internal 15⟩ := by
        rw [hop_eq, dif_pos (by omega), hr4, hf4]; rfl
      have hsim6 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 6, 1 + pos, wh, 5, wt⟩
          ⟨opIdx * microStride + 15, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 6) (s' := 15) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .zero .stay .stay .stay hs6 rfl rfl (kh := 5) rfl
          (by have h4z : wt ⟨5, by omega⟩ = .zero := by rw [hr4, hf4]; rfl
              rw [dif_pos (by omega), ← h4z]; exact Function.update_eq_self ⟨5, by omega⟩ wt)
      rw [show (7 + 4 * idx) = 15 by simp [idx, hf3, hf4]]
      exact hsim4.trans hsim6
    · have hs4 : microStep opIdx (symProg.getD opIdx .haltReject) 4
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 4 < k + 1 then wt ⟨4, hk1'⟩ else .blank) =
          ⟨.one, .stay, .stay, .right, .internal 6⟩ := by
        rw [hop_eq, dif_pos (by omega), hr3, hf3]; rfl
      have hsim4 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 4, 1 + pos, wh, 4, wt⟩
          ⟨opIdx * microStride + 6, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 4) (s' := 6) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .one .stay .stay .right hs4 rfl rfl (kh := 4) (kh' := 5)
          (by simp [stepHead, show 4 < k by omega])
          (by have h3o : wt ⟨4, by omega⟩ = .one := by rw [hr3, hf3]; rfl
              rw [dif_pos (by omega), ← h3o]; exact Function.update_eq_self ⟨4, by omega⟩ wt)
      have hs6 : microStep opIdx (symProg.getD opIdx .haltReject) 6
          (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
          (if hk1' : 5 < k + 1 then wt ⟨5, hk1'⟩ else .blank) =
          ⟨.one, .stay, .stay, .stay, .internal 19⟩ := by
        rw [hop_eq, dif_pos (by omega), hr4, hf4]; rfl
      have hsim6 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 6, 1 + pos, wh, 5, wt⟩
          ⟨opIdx * microStride + 19, 1 + pos, wh, 5, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 6) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          .one .stay .stay .stay hs6 rfl rfl (kh := 5) rfl
          (by have h4o : wt ⟨5, by omega⟩ = .one := by rw [hr4, hf4]; rfl
              rw [dif_pos (by omega), ← h4o]; exact Function.update_eq_self ⟨5, by omega⟩ wt)
      rw [show (7 + 4 * idx) = 19 by simp [idx, hf3, hf4]]
      exact hsim4.trans hsim6
  have hidx_le : idx ≤ 3 := by dsimp only [idx]; split_ifs <;> omega
  have hscan_idx := hscan idx hidx_le rfl
  exact (((h4.trans hdispatch).trans hscan_idx).trans (htail (xData (pos + idx)))).mono (by omega)

lemma regBlockList_zero (l : ℕ) :
    regBlockList l 0 = List.replicate (2 * l) WorkSym.zero := by
  unfold regBlockList
  induction l with
  | zero => simp
  | succ l' ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_testBit,
      Bool.false_eq_true, ↓reduceIte]
    have hih : (List.range l').flatMap (fun _ => [WorkSym.zero, WorkSym.zero]) =
        List.replicate (2 * l') WorkSym.zero := by
      simpa only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte] using ih
    rw [hih, show 2 * (l' + 1) = 2 * l' + 2 by omega, List.replicate_add]
    rfl

lemma fwdChain_none_of_ge (b done s : ℕ) (wks : WorkSym) (hs : 2 * b ≤ s) :
    fwdChain b done s wks = none := by
  unfold fwdChain
  split_ifs <;> first | omega | rfl

lemma fwdChain_zero_to_b {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {opIdx dh wh b : ℕ} {blocks : List (List WorkSym)} {wt : Fin (k + 1) → WorkSym}
    (h : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 0, dh, wh, blockStart blocks 0, wt⟩
      ⟨opIdx * microStride + (if b = 0 then 0 else 0 + 2 * b), dh, wh,
        blockStart blocks (0 + b), wt⟩
      (2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1)) :
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, wt⟩
      ⟨opIdx * microStride + 2 * b, dh, wh, blockStart blocks b, wt⟩
      (2 * blockStart blocks b + 2 * b + 1) := by
  have lhs_eq :
      (⟨opIdx * microStride, dh, wh, 0, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + 0, dh, wh, blockStart blocks 0, wt⟩ := by
    simp [blockStart_zero]
  have rhs_eq :
      (⟨opIdx * microStride + 2 * b, dh, wh, blockStart blocks b, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + (if b = 0 then 0 else 0 + 2 * b), dh, wh,
        blockStart blocks (0 + b), wt⟩ := by
    cases b <;> simp
  have steps_eq :
      2 * blockStart blocks b + 2 * b + 1 =
      2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1 := by
    simp [blockStart_zero]
  rw [lhs_eq, rhs_eq, steps_eq]
  exact h

lemma fwdChain_off_to_b {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {opIdx off dh wh b doneState tgt res : ℕ} {blocks : List (List WorkSym)}
    {wt : Fin (k + 1) → WorkSym}
    (h : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, blockStart blocks 0, wt⟩
      ⟨opIdx * microStride + tgt, dh, wh, blockStart blocks (0 + b), wt⟩
      (2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1))
    (htgt : tgt = (if b = 0 then off else off + doneState))
    (hres : (if b = 0 then off else off + doneState) = res) :
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, 0, wt⟩
      ⟨opIdx * microStride + res, dh, wh, blockStart blocks b, wt⟩
      (2 * blockStart blocks b + 2 * b + 1) := by
  subst htgt; subst hres
  have lhs_eq :
      (⟨opIdx * microStride + off, dh, wh, 0, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + off, dh, wh, blockStart blocks 0, wt⟩ := by
    simp [blockStart_zero]
  have rhs_eq :
      (⟨opIdx * microStride + (if b = 0 then off else off + doneState), dh, wh,
        blockStart blocks b, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + (if b = 0 then off else off + doneState), dh, wh,
        blockStart blocks (0 + b), wt⟩ := by
    simp
  have steps_eq :
      2 * blockStart blocks b + 2 * b + 1 =
      2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1 := by
    simp [blockStart_zero]
  rw [lhs_eq, rhs_eq, steps_eq]
  exact h

lemma retChain_b_to_zero {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {opIdx dh wh b tgt s : ℕ} {blocks : List (List WorkSym)} {wt : Fin (k + 1) → WorkSym}
    (h : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, blockStart blocks (0 + b), wt⟩
      ⟨symNextAbs opIdx (.jumpOp tgt), dh, wh, blockStart blocks 0, wt⟩
      (2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1)) :
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, blockStart blocks b, wt⟩
      ⟨tgt * microStride, dh, wh, 0, wt⟩
      (2 * blockStart blocks b + 2 * b + 1) := by
  have lhs_eq :
      (⟨opIdx * microStride + s, dh, wh, blockStart blocks b, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + s, dh, wh, blockStart blocks (0 + b), wt⟩ := by
    simp
  have rhs_eq :
      (⟨tgt * microStride, dh, wh, 0, wt⟩ : VMConfig k) =
      ⟨symNextAbs opIdx (.jumpOp tgt), dh, wh, blockStart blocks 0, wt⟩ := by
    simp [symNextAbs, blockStart_zero]
  have steps_eq :
      2 * blockStart blocks b + 2 * b + 1 =
      2 * (blockStart blocks (0 + b) - blockStart blocks 0) + 2 * b + 1 := by
    simp [blockStart_zero]
  rw [lhs_eq, rhs_eq, steps_eq]
  exact h

lemma run_allocReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx b : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hb : b ≤ 7) (hop_eq : symProg.getD opIdx .haltReject = .allocReg b)
    (blocks : List (List WorkSym)) (hv : BlocksValid blocks) (hlen : blocks.length = b)
    {l : ℕ} (hl1 : 1 ≤ l) (hl_d : l < d)
    (hk_len : blockStart blocks b + 2 * l + 1 ≤ k)
    (hx_ones : ∀ j < l, xData j = true) (hx_zero : xData l = false)
    {wh : ℕ} (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks' := blocks ++ [regBlockList l 0]
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨(opIdx + 1) * microStride, 1, wh, 0, symTapeOfList k (flattenBlocks blocks')⟩
      (4 * blockStart blocks b + 8 * l + 4 * b + 11) := by
  intro prog blocks'
  have ⟨_, hk48, _⟩ := hl_pos_of_htot htot
  have hk_b : blockStart blocks b ≤ k := by omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 b (2 * b) (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_b)
    1 wh (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + 2 * b, 1, wh, blockStart blocks b,
        symTapeOfList k (flattenBlocks blocks)⟩
      (2 * blockStart blocks b + 2 * b + 1) := fwdChain_zero_to_b hfwd
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hflat_len : (flattenBlocks blocks).length = blockStart blocks b := by
    rw [flattenBlocks_length, hlen]
  have hkh_b : blockStart blocks b < k + 1 := by omega
  have hs_2b : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b)
      (readEndmarkedTape xData d 1) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b < k + 1 then wt0 ⟨blockStart blocks b, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b < k + 1 then wt0 ⟨blockStart blocks b, hk1⟩ else .blank,
        .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    have hnone := fwdChain_none_of_ge b (2 * b) (2 * b) (if hk1 : blockStart blocks b < k + 1 then
      wt0 ⟨blockStart blocks b, hk1⟩ else .blank) le_rfl
    rw [hnone]
    simp
  have hsim_2b : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 2 * b, 1, wh, blockStart blocks b, wt0⟩
      ⟨opIdx * microStride + (2 * b + 1), 1, wh, blockStart blocks b + 1, wt0⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b) (s' := 2 * b + 1)
      (by unfold microStride; omega) (by unfold microStride; omega) wt0 wt0
      _ .stay .stay .right hs_2b rfl rfl
      (kh := blockStart blocks b) (kh' := blockStart blocks b + 1)
      (by simp [stepHead, show blockStart blocks b < k by omega])
      (by rw [dif_pos hkh_b, dif_pos hkh_b, Function.update_eq_self])
  have hloop : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 1), 1, wh, blockStart blocks b + 1, wt0⟩
        ⟨opIdx * microStride + (2 * b + 1), 1 + m, wh, blockStart blocks b + 1 + 2 * m,
          symTapeOfList k (flattenBlocks blocks ++ List.replicate (2 * m) WorkSym.zero)⟩
        (2 * m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.mul_zero, List.replicate_zero, List.append_nil]
      exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      set wtA := symTapeOfList k (flattenBlocks blocks ++ List.replicate (2 * m') WorkSym.zero)
      set wtB := symTapeOfList k
        (flattenBlocks blocks ++ List.replicate (2 * m' + 1) WorkSym.zero)
      set wtC := symTapeOfList k
        (flattenBlocks blocks ++ List.replicate (2 * (m' + 1)) WorkSym.zero)
      have hlenA : (flattenBlocks blocks ++ List.replicate (2 * m') WorkSym.zero).length =
          blockStart blocks b + 2 * m' := by
        simp [hflat_len]
      have hlenB : (flattenBlocks blocks ++ List.replicate (2 * m' + 1) WorkSym.zero).length =
          blockStart blocks b + 2 * m' + 1 := by
        simp [hflat_len]; omega
      have hkA : blockStart blocks b + 1 + 2 * m' < k + 1 := by omega
      have hkB : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 := by omega
      have hdsA := readEndmarkedTape_at (bits := xData) (show m' < d by omega)
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
          (readEndmarkedTape xData d (1 + m')) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * m' < k + 1 then
            wtA ⟨blockStart blocks b + 1 + 2 * m', hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal (2 * b + 2)⟩ := by
        rw [hop_eq, hdsA, hx_ones m' hm_lt]
        dsimp only [microStep]
        rw [fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
        simp [show 2 * b + 1 - 2 * b = 1 by omega]
      have hupdA : (if hk1 : blockStart blocks b + 1 + 2 * m' < k + 1 then
          Function.update wtA ⟨blockStart blocks b + 1 + 2 * m', hk1⟩ WorkSym.zero else wtA) =
          wtB := by
        rw [dif_pos hkA]
        have hthis := symTapeOfList_update_append (k := k)
          (flattenBlocks blocks ++ List.replicate (2 * m') WorkSym.zero)
          (by rw [hlenA]; omega) WorkSym.zero
        have hfin : (⟨blockStart blocks b + 1 + 2 * m', hkA⟩ : Fin (k + 1)) =
            ⟨1 + (flattenBlocks blocks ++ List.replicate (2 * m') WorkSym.zero).length,
              by rw [hlenA]; omega⟩ := Fin.ext (by dsimp only; rw [hlenA]; omega)
        rw [hfin, hthis, List.append_assoc, ← List.replicate_succ']
      have hsim1 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 1), 1 + m', wh, blockStart blocks b + 1 + 2 * m', wtA⟩
          ⟨opIdx * microStride + (2 * b + 2), 1 + m', wh,
            blockStart blocks b + 1 + 2 * m' + 1, wtB⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 2 * b + 1) (s' := 2 * b + 2)
          (by unfold microStride; omega) (by unfold microStride; omega) wtA wtB
          .zero .stay .stay .right hst1 rfl rfl
          (kh := blockStart blocks b + 1 + 2 * m') (kh' := blockStart blocks b + 1 + 2 * m' + 1)
          (by simp [stepHead, show blockStart blocks b + 1 + 2 * m' < k by omega]) hupdA
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 2)
          (readEndmarkedTape xData d (1 + m')) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 then
            wtB ⟨blockStart blocks b + 1 + 2 * m' + 1, hk1⟩ else .blank) =
          ⟨.zero, .right, .stay, .right, .internal (2 * b + 1)⟩ := by
        rw [hop_eq]
        dsimp only [microStep]
        rw [fwdChain_none_of_ge b (2 * b) (2 * b + 2) _ (by omega)]
        simp [show 2 * b + 2 - 1 = 2 * b + 1 by omega]
      have hupdB : (if hk1 : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 then
          Function.update wtB ⟨blockStart blocks b + 1 + 2 * m' + 1, hk1⟩ WorkSym.zero else wtB) =
          wtC := by
        rw [dif_pos hkB]
        have hthis := symTapeOfList_update_append (k := k)
          (flattenBlocks blocks ++ List.replicate (2 * m' + 1) WorkSym.zero)
          (by rw [hlenB]; omega) WorkSym.zero
        have hfin : (⟨blockStart blocks b + 1 + 2 * m' + 1, hkB⟩ : Fin (k + 1)) =
            ⟨1 + (flattenBlocks blocks ++ List.replicate (2 * m' + 1) WorkSym.zero).length,
              by rw [hlenB]; omega⟩ := Fin.ext (by dsimp only; rw [hlenB]; omega)
        rw [hfin, hthis, List.append_assoc, ← List.replicate_succ',
          show 2 * m' + 1 + 1 = 2 * (m' + 1) by omega]
      have hsim2 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 2), 1 + m', wh,
            blockStart blocks b + 1 + 2 * m' + 1, wtB⟩
          ⟨opIdx * microStride + (2 * b + 1), 1 + m' + 1, wh,
            blockStart blocks b + 1 + 2 * m' + 2, wtC⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 2 * b + 2) (s' := 2 * b + 1)
          (by unfold microStride; omega) (by unfold microStride; omega) wtB wtC
          .zero .right .stay .right hst2 (dh := 1 + m') (dh' := 1 + m' + 1)
          (by simp [stepHead, show 1 + m' < d + 1 by omega]) rfl
          (kh := blockStart blocks b + 1 + 2 * m' + 1) (kh' := blockStart blocks b + 1 + 2 * m' + 2)
          (by simp [stepHead, show blockStart blocks b + 1 + 2 * m' + 1 < k by omega]) hupdB
      have hcomb := (hih.trans hsim1).trans hsim2
      rw [show 1 + (m' + 1) = 1 + m' + 1 by omega,
        show blockStart blocks b + 1 + 2 * (m' + 1) = blockStart blocks b + 1 + 2 * m' + 2 by omega]
      exact hcomb
  have hloop_l := hloop l le_rfl
  set wt1 := symTapeOfList k (flattenBlocks blocks ++ List.replicate (2 * l) WorkSym.zero)
  have hwt1_eq : wt1 = symTapeOfList k (flattenBlocks blocks') := by
    dsimp only [wt1, blocks']
    rw [← regBlockList_zero l]
    exact (symTapeOfList_flatten_append_singleton k blocks (regBlockList l 0)).symm
  have hk_end : blockStart blocks b + 1 + 2 * l < k + 1 := by omega
  have hds_l := readEndmarkedTape_at (bits := xData) hl_d
  have hst_exit : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
      (readEndmarkedTape xData d (1 + l)) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
        wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
        wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank,
        .stay, .stay, .stay, .internal (2 * b + 3)⟩ := by
    rw [hop_eq, hds_l, hx_zero]
    dsimp only [microStep]
    rw [fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
    simp [show 2 * b + 1 - 2 * b = 1 by omega]
  have hsim_exit : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 1), 1 + l, wh, blockStart blocks b + 1 + 2 * l, wt1⟩
      ⟨opIdx * microStride + (2 * b + 3), 1 + l, wh, blockStart blocks b + 1 + 2 * l, wt1⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b + 1) (s' := 2 * b + 3)
      (by unfold microStride; omega) (by unfold microStride; omega) wt1 wt1
      _ .stay .stay .stay hst_exit rfl rfl (kh := blockStart blocks b + 1 + 2 * l) rfl
      (by rw [dif_pos hk_end, dif_pos hk_end, Function.update_eq_self])
  have hrewind : ∀ m ≤ 1 + l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 3), 1 + l, wh, blockStart blocks b + 1 + 2 * l, wt1⟩
        ⟨opIdx * microStride + (2 * b + 3), 1 + l - m, wh,
          blockStart blocks b + 1 + 2 * l, wt1⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < 1 + l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hpos_dh : 0 < 1 + l - m' := by omega
      have hst_r : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
          (readEndmarkedTape xData d (1 + l - m')) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
            wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
            wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank,
            .left, .stay, .stay, .internal (2 * b + 3)⟩ := by
        rw [hop_eq]
        dsimp only [microStep]
        rw [fwdChain_none_of_ge b (2 * b) (2 * b + 3) _ (by omega)]
        have hne_end : readEndmarkedTape xData d (1 + l - m') ≠ .leftEnd := by
          unfold readEndmarkedTape
          rw [if_neg (by omega), if_pos (by omega)]
          cases xData (1 + l - m' - 1) <;> decide
        simp [show 2 * b + 3 - 2 * b = 3 by omega, hne_end]
      have hsim_r : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 3), 1 + l - m', wh, blockStart blocks b + 1 + 2 * l, wt1⟩
          ⟨opIdx * microStride + (2 * b + 3), 1 + l - m' - 1, wh,
            blockStart blocks b + 1 + 2 * l, wt1⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 2 * b + 3) (s' := 2 * b + 3)
          (by unfold microStride; omega) (by unfold microStride; omega) wt1 wt1
          _ .left .stay .stay hst_r (dh := 1 + l - m') (dh' := 1 + l - m' - 1)
          (by simp [stepHead, show 1 + l - m' ≠ 0 by omega]) rfl
          (kh := blockStart blocks b + 1 + 2 * l) rfl
          (by rw [dif_pos hk_end, dif_pos hk_end, Function.update_eq_self])
      rw [show 1 + l - (m' + 1) = 1 + l - m' - 1 by omega]
      exact hih.trans hsim_r
  have hrew_end := hrewind (1 + l) le_rfl
  simp only [Nat.sub_self] at hrew_end
  have hst_leftEnd : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
      (readEndmarkedTape xData d 0) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
        wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b + 1 + 2 * l < k + 1 then
        wt1 ⟨blockStart blocks b + 1 + 2 * l, hk1⟩ else .blank,
        .right, .stay, .stay, .internal (2 * b + 4)⟩ := by
    rw [hop_eq, readEndmarkedTape_zero]
    dsimp only [microStep]
    rw [fwdChain_none_of_ge b (2 * b) (2 * b + 3) _ (by omega)]
    simp [show 2 * b + 3 - 2 * b = 3 by omega]
  have hsim_leftEnd : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 3), 0, wh, blockStart blocks b + 1 + 2 * l, wt1⟩
      ⟨opIdx * microStride + (2 * b + 4), 1, wh, blockStart blocks b + 1 + 2 * l, wt1⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b + 3) (s' := 2 * b + 4)
      (by unfold microStride; omega) (by unfold microStride; omega) wt1 wt1
      _ .right .stay .stay hst_leftEnd (dh := 0) (dh' := 1)
      (by simp [stepHead, show (0 : ℕ) < d + 1 by omega]) rfl
      (kh := blockStart blocks b + 1 + 2 * l) rfl
      (by rw [dif_pos hk_end, dif_pos hk_end, Function.update_eq_self])
  have hval' : BlocksValid blocks' := by
    intro B hB
    simp only [blocks', List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hv B hB
    · exact regBlockList_valid hl1 0
  have hlen' : blocks'.length = b + 1 := by simp [blocks', hlen]
  have hbs_b1 : blockStart blocks' (b + 1) = blockStart blocks b + 1 + 2 * l := by
    dsimp only [blocks']
    rw [← hlen, blockStart_append_singleton_end blocks (regBlockList l 0), regBlockList_length]
    omega
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (2 * b + 4) (b + 1) (.jumpOp (opIdx + 1)) (by unfold microStride; omega)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge b (2 * b) (2 * b + 4 + s) _ (by omega)]
      simp [show 2 * b + 4 + s - 2 * b = s + 4 by omega])
    blocks' hval' (a := 0) (by rw [Nat.zero_add, hlen'])
    (by rw [Nat.zero_add, hbs_b1]; omega) 1 wh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 4), 1, wh, blockStart blocks' (b + 1),
        symTapeOfList k (flattenBlocks blocks')⟩
      ⟨(opIdx + 1) * microStride, 1, wh, 0, symTapeOfList k (flattenBlocks blocks')⟩
      (2 * blockStart blocks' (b + 1) + 2 * (b + 1) + 1) := retChain_b_to_zero hret
  have hcomb := ((((hfwd'.trans hsim_2b).trans hloop_l).trans hsim_exit).trans
    hrew_end).trans hsim_leftEnd
  have hcomb' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 4), 1, wh, blockStart blocks' (b + 1),
        symTapeOfList k (flattenBlocks blocks')⟩
      (2 * blockStart blocks b + 2 * b + 1 + 1 + 2 * l + 1 + (1 + l) + 1) := by
    rw [hbs_b1, ← hwt1_eq]
    exact hcomb
  exact (hcomb'.trans hret').mono (by rw [hbs_b1]; omega)

/-! ### Part 4C: Data-Skip MicroOp Simulation Lemmas -/

lemma run_skipUnaryL {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipUnaryL)
    {pos l wh kh : ℕ} (hl_d : pos + l < d) (hkh : kh < k + 1)
    (hx_ones : ∀ j < l, xData (pos + j) = true) (hx_zero : xData (pos + l) = false)
    (wt : Fin (k + 1) → WorkSym) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, kh, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + l + 1), wh, kh, wt⟩ (l + 1) := by
  intro prog
  have hloop : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, 1 + pos, wh, kh, wt⟩
        ⟨opIdx * microStride, 1 + (pos + m), wh, kh, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hds := readEndmarkedTape_at (bits := xData) (show pos + m' < d by omega)
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
          (readEndmarkedTape xData d (1 + (pos + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank) =
          ⟨if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 0⟩ := by
        rw [hop_eq, hds, hx_ones m' hm_lt]; rfl
      have hstep := simStep0_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; decide) wt wt _ .right .stay .stay hst
        (dh' := 1 + (pos + (m' + 1)))
        (by simp [stepHead, show 1 + (pos + m') < d + 1 by omega]; omega)
        rfl rfl (by rw [dif_pos hkh, dif_pos hkh, Function.update_eq_self])
      have hstep' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride, 1 + (pos + m'), wh, kh, wt⟩
          ⟨opIdx * microStride, 1 + (pos + (m' + 1)), wh, kh, wt⟩ 1 := by
        simpa only [Nat.add_zero] using hstep
      exact hih.trans hstep'
  have hl := hloop l le_rfl
  have hds_z := readEndmarkedTape_at (bits := xData) hl_d
  have hst_z : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d (1 + (pos + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank) =
      ⟨if hk1 : kh < k + 1 then wt ⟨kh, hk1⟩ else .blank,
        .right, .stay, .stay, .jumpOp (opIdx + 1)⟩ := by
    rw [hop_eq, hds_z, hx_zero]; rfl
  have hstep_z := simStep0_jumpOp (h := h) (data := data) htot xData yAssign hop hop1 wt wt
    _ .right .stay .stay hst_z (dh' := 1 + (pos + l + 1))
    (by simp [stepHead, show 1 + (pos + l) < d + 1 by omega]; omega)
    rfl rfl (by rw [dif_pos hkh, dif_pos hkh, Function.update_eq_self])
  exact hl.trans hstep_z

lemma run_skip1L {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (sEntry exitSt : ℕ) (hs_lt : sEntry + 2 < microStride) (hex_lt : exitSt < microStride)
    (hs0 : ∀ ds ws wks, microStep opIdx op sEntry ds ws wks =
      ⟨wks, .stay, .stay, .right, .internal (sEntry + 1)⟩)
    (hs1 : ∀ ds ws wks, microStep opIdx op (sEntry + 1) ds ws wks =
      if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal exitSt⟩
      else ⟨wks, .right, .stay, .right, .internal (sEntry + 2)⟩)
    (hs2 : ∀ ds ws wks, microStep opIdx op (sEntry + 2) ds ws wks =
      ⟨wks, .stay, .stay, .right, .internal (sEntry + 1)⟩)
    {l pos wh : ℕ} (blocks : List (List WorkSym)) (hv : BlocksValid blocks)
    (h6 : 6 < blocks.length) (hlen6 : blocks[6].length = 2 * l)
    (hk7 : blockStart blocks 7 ≤ k) (hd_pos : pos + l ≤ d) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + sEntry, 1 + pos, wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + exitSt, 1 + (pos + l), wh, blockStart blocks 7, wt⟩
      (2 * l + 2) := by
  intro prog wt
  have hk_b6 : blockStart blocks 6 < k := by
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      rw [blockStart_succ h6, hlen6]
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hst0 := hs0 (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
    (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank)
  rw [← hop_eq] at hst0
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := sEntry) (s' := sEntry + 1) (by omega) (by omega)
    wt wt _ .stay .stay .right hst0 rfl rfl (kh := blockStart blocks 6)
    (kh' := blockStart blocks 6 + 1) (by simp [stepHead, hk_b6])
    (by rw [dif_pos hk1_b6, dif_pos hk1_b6, Function.update_eq_self])
  have hBv := hv blocks[6] (List.getElem_mem h6)
  have hloop : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (sEntry + 1), 1 + pos, wh, blockStart blocks 6 + 1, wt⟩
        ⟨opIdx * microStride + (sEntry + 1), 1 + (pos + m), wh,
          blockStart blocks 6 + 1 + 2 * m, wt⟩ (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
        rw [blockStart_succ h6, hlen6]
      have hj1 : 2 * m' < blocks[6].length := by omega
      have hj2 : 2 * m' + 1 < blocks[6].length := by omega
      have hk_1 : blockStart blocks 6 + 1 + 2 * m' < k := by omega
      have hk1_1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 := by omega
      have hk_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k := by omega
      have hk1_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 := by omega
      have hcell1 : wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1_1⟩ = blocks[6][2 * m'] :=
        symTapeOfList_flatten_cell blocks h6 hj1 hk1_1
      have hnb1 : blocks[6][2 * m'] ≠ .blank := hBv.2 _ (List.getElem_mem hj1)
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (sEntry + 1)
          (readEndmarkedTape xData d (1 + (pos + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank,
            .right, .stay, .right, .internal (sEntry + 2)⟩ := by
        have hstep := hs1 (readEndmarkedTape xData d (1 + (pos + m')))
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank)
        rw [← hop_eq] at hstep
        rw [hstep, if_neg (by rw [dif_pos hk1_1, hcell1]; exact hnb1)]
      have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := sEntry + 1) (s' := sEntry + 2) (by omega) (by omega) wt wt
        _ .right .stay .right hst1 (dh := 1 + (pos + m'))
        (dh' := 1 + (pos + m' + 1)) (wh := wh)
        (by simp [stepHead, show 1 + (pos + m') < d + 1 by omega]; omega) rfl
        (kh := blockStart blocks 6 + 1 + 2 * m')
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 1)
        (by simp [stepHead, hk_1])
        (by rw [dif_pos hk1_1, dif_pos hk1_1, Function.update_eq_self])
      have hst2 := hs2 (readEndmarkedTape xData d (1 + (pos + m' + 1)))
        (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 then
          wt ⟨blockStart blocks 6 + 1 + 2 * m' + 1, hk1⟩ else .blank)
      rw [← hop_eq] at hst2
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := sEntry + 2) (s' := sEntry + 1) (by omega) (by omega) wt wt
        _ .stay .stay .right hst2 rfl rfl (kh := blockStart blocks 6 + 1 + 2 * m' + 1)
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 2)
        (by simp [stepHead, hk_2])
        (by rw [dif_pos hk1_2, dif_pos hk1_2, Function.update_eq_self])
      have hcomb := (hih.trans hsim1).trans hsim2
      rw [show 1 + (pos + (m' + 1)) = 1 + (pos + m' + 1) by omega,
        show blockStart blocks 6 + 1 + 2 * (m' + 1) =
          blockStart blocks 6 + 1 + 2 * m' + 2 by omega]
      exact hcomb
  have hl := hloop l le_rfl
  have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
    rw [blockStart_succ h6, hlen6]
  have hbs7_eq : blockStart blocks 6 + 1 + 2 * l = blockStart blocks 7 := by omega
  have hk1_b7 : blockStart blocks 7 < k + 1 := by omega
  have hwb7 : wt ⟨blockStart blocks 7, hk1_b7⟩ = .blank :=
    symTapeOfList_flatten_blank blocks h6 hk1_b7
  have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (sEntry + 1)
      (readEndmarkedTape xData d (1 + (pos + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
        .stay, .stay, .stay, .internal exitSt⟩ := by
    have hstep := hs1 (readEndmarkedTape xData d (1 + (pos + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank)
    rw [← hop_eq] at hstep
    rw [hstep, if_pos (by rw [dif_pos hk1_b7, hwb7])]
  have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := sEntry + 1) (s' := exitSt) (by omega) hex_lt wt wt _
    .stay .stay .stay hst_ex (dh := 1 + (pos + l)) (wh := wh) rfl rfl
    (kh := blockStart blocks 7) (kh' := blockStart blocks 7) rfl
    (by rw [dif_pos hk1_b7, dif_pos hk1_b7, Function.update_eq_self])
  rw [hbs7_eq] at hl
  exact ((hsim0.trans hl).trans hsim_ex).mono (by omega)

lemma run_skipL {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipL)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (hd_pos : pos + l ≤ d) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + l), wh, 0, wt⟩
      (4 * blockStart (st.toBlocks l t bm lm) 6 + 6 * l + 32) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 6 12 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + pos) wh
    (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hmid := run_skip1L (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 12 15 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun ds ws wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 6 12 12 _ le_rfl]; simp)
    (fun ds ws wks => by
      rw [show (12 + 1 : ℕ) = 13 by rfl]
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 6 12 13 _ (by decide)]; simp)
    (fun ds ws wks => by
      rw [show (12 + 2 : ℕ) = 14 by rfl]
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 6 12 14 _ (by decide)]; simp)
    (l := l) (pos := pos) (wh := wh) blocks hv (by omega)
    (by simp [blocks, SymTMState.toBlocks, regBlockList_length]) hk_len hd_pos
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 15 7 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 6 12 (15 + s) _ (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 15 + s - 15 = s by omega])
    blocks hv (a := 0) (by omega) hk_len (1 + (pos + l)) wh
  have hret' := retChain_b_to_zero hret
  have h67 : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
    have h6 : 6 < blocks.length := by omega
    rw [blockStart_succ h6]
    simp [blocks, SymTMState.toBlocks, regBlockList_length]
  exact ((hfwd'.trans hmid).trans hret').mono (by rw [h67]; omega)

lemma run_rewindToTrie {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .rewindToTrie)
    {l nIn : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (hd_len : 2 * l + 1 + (2 * nIn + 1) ≤ d)
    (hx_ones : ∀ j < l, xData j = true) (hx_zero : xData l = false)
    (hx_xin_one : ∀ j < nIn, xData (2 * l + 1 + 2 * j) = true)
    (hx_xin_end : xData (2 * l + 1 + 2 * nIn) = false)
    {dh wh : ℕ} (hdh : dh < d + 1) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (2 * l + 1 + (2 * nIn + 1)), wh, 0, wt⟩
      (dh + 4 * blockStart (st.toBlocks l t bm lm) 6 + 7 * l + 2 * nIn + 35) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hk0 : (0 : ℕ) < k + 1 := Nat.zero_lt_succ k
  have hwb0 : wt ⟨0, hk0⟩ = .blank := symTapeOfList_zero _
  have hrew : ∀ m ≤ dh,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride, dh, wh, 0, wt⟩
        ⟨opIdx * microStride, dh - m, wh, 0, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < dh := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hne : readEndmarkedTape xData d (dh - m') ≠ .leftEnd := by
        unfold readEndmarkedTape
        rw [if_neg (by omega), if_pos (by omega)]
        cases xData (dh - m' - 1) <;> decide
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) 0
          (readEndmarkedTape xData d (dh - m')) (readEndmarkedTape yAssign k wh)
          (if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank) =
          ⟨if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank,
            .left, .stay, .stay, .internal 0⟩ := by
        rw [hop_eq]; dsimp only [microStep]; simp [hne]
      have hsim := simStep0_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; decide) wt wt _ .left .stay .stay hst
        (dh' := dh - m' - 1) (by simp [stepHead, show dh - m' ≠ 0 by omega])
        rfl rfl (by rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
      have hsim' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride, dh - m', wh, 0, wt⟩
          ⟨opIdx * microStride, dh - m' - 1, wh, 0, wt⟩ 1 := by
        simpa only [Nat.add_zero] using hsim
      rw [show dh - (m' + 1) = dh - m' - 1 by omega]
      exact hih.trans hsim'
  have hrew_dh := hrew dh le_rfl
  simp only [Nat.sub_self] at hrew_dh
  have hst_le : microStep opIdx (symProg.getD opIdx .haltReject) 0
      (readEndmarkedTape xData d 0) (readEndmarkedTape yAssign k wh)
      (if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank) =
      ⟨if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 1⟩ := by
    rw [hop_eq, readEndmarkedTape_zero]; rfl
  have hsim_le := simStep0_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; decide) wt wt _ .right .stay .stay hst_le
    (dh' := 1) (by simp [stepHead, show (0 : ℕ) < d + 1 by omega])
    rfl rfl (by rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
  have hskip_u : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 1, 1, wh, 0, wt⟩
        ⟨opIdx * microStride + 1, 1 + m, wh, 0, wt⟩ m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hds := readEndmarkedTape_at (bits := xData) (show m' < d by omega)
      have hst : microStep opIdx (symProg.getD opIdx .haltReject) 1
          (readEndmarkedTape xData d (1 + m')) (readEndmarkedTape yAssign k wh)
          (if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank) =
          ⟨if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 1⟩ := by
        rw [hop_eq, hds, hx_ones m' hm_lt]; rfl
      have hsim := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .right .stay .stay hst (dh' := 1 + m' + 1)
        (by simp [stepHead, show 1 + m' < d + 1 by omega])
        rfl rfl (by rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
      rw [show 1 + (m' + 1) = 1 + m' + 1 by omega]
      exact hih.trans hsim
  have hskip_ul := hskip_u l le_rfl
  have hds_l := readEndmarkedTape_at (bits := xData) (show l < d by omega)
  have hst_uz : microStep opIdx (symProg.getD opIdx .haltReject) 1
      (readEndmarkedTape xData d (1 + l)) (readEndmarkedTape yAssign k wh)
      (if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank) =
      ⟨if hk1 : 0 < k + 1 then wt ⟨0, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 2⟩ := by
    rw [hop_eq, hds_l, hx_zero]; rfl
  have hsim_uz := simStep_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; decide) (by unfold microStride; decide) wt wt
    _ .right .stay .stay hst_uz (dh' := 1 + (l + 1))
    (by simp [stepHead, show 1 + l < d + 1 by omega]; omega)
    rfl rfl (by rw [dif_pos hk0, dif_pos hk0, Function.update_eq_self])
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 2 6 14 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs ds ws wks fst hfc => by
      dsimp only [microStep]
      rw [if_neg (by omega), if_neg (by omega), show 2 + s - 2 = s by omega, hfc]
      rcases fst with ⟨w, md, mw, mk, nx⟩
      cases nx with
      | internal x => simp [Nat.add_comm]
      | _ => rfl)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + (l + 1)) wh
    (by omega) hwh
  have hfwd' := fwdChain_off_to_b hfwd rfl rfl (res := 16)
  have h6 : 6 < blocks.length := by omega
  have hlen6 : blocks[6].length = 2 * l := by
    simp [blocks, SymTMState.toBlocks, regBlockList_length]
  have hBv := hv blocks[6] (List.getElem_mem h6)
  have hsucc6 : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
    rw [blockStart_succ h6, hlen6]
  have hk_b6 : blockStart blocks 6 < k := by omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hst16_0 : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d (1 + (l + 1))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .stay, .stay, .right, .internal 15⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [if_neg (by decide), if_neg (by decide), fwdChain_none_of_ge 6 14 14 _ (by decide)]
    simp
  have hsim16_0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 16) (s' := 15) (by unfold microStride; decide) (by unfold microStride; decide)
    wt wt _ .stay .stay .right hst16_0 (dh := 1 + (l + 1)) (wh := wh) rfl rfl
    (kh := blockStart blocks 6) (kh' := blockStart blocks 6 + 1) (by simp [stepHead, hk_b6])
    (by rw [dif_pos hk1_b6, dif_pos hk1_b6, Function.update_eq_self])
  have hmid_loop : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 15, 1 + (l + 1), wh, blockStart blocks 6 + 1, wt⟩
        ⟨opIdx * microStride + 15, 1 + (l + 1 + m), wh, blockStart blocks 6 + 1 + 2 * m, wt⟩
        (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hj1 : 2 * m' < blocks[6].length := by omega
      have hk_1 : blockStart blocks 6 + 1 + 2 * m' < k := by omega
      have hk1_1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 := by omega
      have hk_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k := by omega
      have hk1_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 := by omega
      have hcell1 : wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1_1⟩ = blocks[6][2 * m'] :=
        symTapeOfList_flatten_cell blocks h6 hj1 hk1_1
      have hnb1 : blocks[6][2 * m'] ≠ .blank := hBv.2 _ (List.getElem_mem hj1)
      have hst15 : microStep opIdx (symProg.getD opIdx .haltReject) 15
          (readEndmarkedTape xData d (1 + (l + 1 + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank,
            .right, .stay, .right, .internal 16⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [if_neg (by decide), if_neg (by decide), fwdChain_none_of_ge 6 14 13 _ (by decide)]
        simp [hk1_1, hcell1, hnb1]
      have hsim15 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 15) (s' := 16) (by unfold microStride; decide) (by unfold microStride; decide)
        wt wt _ .right .stay .right hst15 (dh := 1 + (l + 1 + m'))
        (dh' := 1 + (l + 1 + m' + 1)) (wh := wh)
        (by simp [stepHead, show 1 + (l + 1 + m') < d + 1 by omega]; omega) rfl
        (kh := blockStart blocks 6 + 1 + 2 * m')
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 1) (by simp [stepHead, hk_1])
        (by rw [dif_pos hk1_1, dif_pos hk1_1, Function.update_eq_self])
      have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
          (readEndmarkedTape xData d (1 + (l + 1 + m' + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m' + 1, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m' + 1, hk1⟩ else .blank,
            .stay, .stay, .right, .internal 15⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [if_neg (by decide), if_neg (by decide), fwdChain_none_of_ge 6 14 14 _ (by decide)]
        simp
      have hsim16 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 16) (s' := 15) (by unfold microStride; decide) (by unfold microStride; decide)
        wt wt _ .stay .stay .right hst16 (dh := 1 + (l + 1 + m' + 1)) (wh := wh) rfl rfl
        (kh := blockStart blocks 6 + 1 + 2 * m' + 1)
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 2) (by simp [stepHead, hk_2])
        (by rw [dif_pos hk1_2, dif_pos hk1_2, Function.update_eq_self])
      have hcomb := (hih.trans hsim15).trans hsim16
      rw [show 1 + (l + 1 + (m' + 1)) = 1 + (l + 1 + m' + 1) by omega,
        show blockStart blocks 6 + 1 + 2 * (m' + 1) =
          blockStart blocks 6 + 1 + 2 * m' + 2 by omega]
      exact hcomb
  have hmid_l := hmid_loop l le_rfl
  have hk1_7' : blockStart blocks 7 < k + 1 := by omega
  have hwb7' : wt ⟨blockStart blocks 7, hk1_7'⟩ = .blank :=
    symTapeOfList_flatten_blank blocks h6 hk1_7'
  have hbs7_eq : blockStart blocks 6 + 1 + 2 * l = blockStart blocks 7 := by omega
  have hst_ex15 : microStep opIdx (symProg.getD opIdx .haltReject) 15
      (readEndmarkedTape xData d (1 + (2 * l + 1))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
        .stay, .stay, .stay, .internal 17⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [if_neg (by decide), if_neg (by decide), fwdChain_none_of_ge 6 14 13 _ (by decide)]
    simp [hk1_7', hwb7']
  have hsim_ex15 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 15) (s' := 17) (by unfold microStride; decide) (by unfold microStride; decide)
    wt wt _ .stay .stay .stay hst_ex15 (dh := 1 + (2 * l + 1)) (wh := wh) rfl rfl
    (kh := blockStart blocks 7) (kh' := blockStart blocks 7) rfl
    (by rw [dif_pos hk1_7', dif_pos hk1_7', Function.update_eq_self])
  have hmid_l' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 15, 1 + (l + 1), wh, blockStart blocks 6 + 1, wt⟩
      ⟨opIdx * microStride + 15, 1 + (2 * l + 1), wh, blockStart blocks 7, wt⟩ (2 * l) := by
    rw [← hbs7_eq, show 1 + (2 * l + 1) = 1 + (l + 1 + l) by omega]
    exact hmid_l
  have hmid' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 16, 1 + (l + 1), wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 17, 1 + (2 * l + 1), wh, blockStart blocks 7, wt⟩
      (2 * l + 2) :=
    ((hsim16_0.trans hmid_l').trans hsim_ex15).mono (by omega)
  have hxin : ∀ m ≤ nIn,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 17, 1 + (2 * l + 1), wh, blockStart blocks 7, wt⟩
        ⟨opIdx * microStride + 17, 1 + (2 * l + 1 + 2 * m), wh, blockStart blocks 7, wt⟩
        (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < nIn := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hk1_7 : blockStart blocks 7 < k + 1 := by omega
      have hds1 := readEndmarkedTape_at (bits := xData) (show 2 * l + 1 + 2 * m' < d by omega)
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d (1 + (2 * l + 1 + 2 * m')))
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 18⟩ := by
        rw [hop_eq, hds1, hx_xin_one m' hm_lt]
        dsimp only [microStep]
        rw [fwdChain_none_of_ge 6 14 15 _ (by decide)]
        simp
      have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .right .stay .stay hst1 (dh' := 1 + (2 * l + 1 + 2 * m' + 1))
        (by simp [stepHead, show 1 + (2 * l + 1 + 2 * m') < d + 1 by omega]; omega)
        rfl rfl (by rw [dif_pos hk1_7, dif_pos hk1_7, Function.update_eq_self])
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) 18
          (readEndmarkedTape xData d (1 + (2 * l + 1 + 2 * m' + 1)))
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 17⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [fwdChain_none_of_ge 6 14 16 _ (by decide)]; simp
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .right .stay .stay hst2 (dh' := 1 + (2 * l + 1 + 2 * (m' + 1)))
        (by simp [stepHead, show 1 + (2 * l + 1 + 2 * m' + 1) < d + 1 by omega]; omega)
        rfl rfl (by rw [dif_pos hk1_7, dif_pos hk1_7, Function.update_eq_self])
      exact (hih.trans hsim1).trans hsim2
  have hxin_n := hxin nIn le_rfl
  have hk1_7 : blockStart blocks 7 < k + 1 := by omega
  have hds_end := readEndmarkedTape_at (bits := xData) (show 2 * l + 1 + 2 * nIn < d by omega)
  have hst_end : microStep opIdx (symProg.getD opIdx .haltReject) 17
      (readEndmarkedTape xData d (1 + (2 * l + 1 + 2 * nIn))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 19⟩ := by
    rw [hop_eq, hds_end, hx_xin_end]
    dsimp only [microStep]
    rw [fwdChain_none_of_ge 6 14 15 _ (by decide)]
    simp
  have hsim_end := simStep_int (h := h) (data := data) htot xData yAssign hop
    (by unfold microStride; decide) (by unfold microStride; decide) wt wt
    _ .right .stay .stay hst_end (dh' := 1 + (2 * l + 1 + (2 * nIn + 1)))
    (by simp [stepHead, show 1 + (2 * l + 1 + 2 * nIn) < d + 1 by omega]; omega)
    rfl rfl (by rw [dif_pos hk1_7, dif_pos hk1_7, Function.update_eq_self])
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 19 7 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [if_neg (by omega), if_neg (by omega),
        fwdChain_none_of_ge 6 14 (19 + s - 2) _ (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 19 + s - 19 = s by omega])
    blocks hv (a := 0) (by omega) hk_len (1 + (2 * l + 1 + (2 * nIn + 1))) wh
  have hret' := retChain_b_to_zero hret
  have hcomb1 := ((hrew_dh.trans hsim_le).trans hskip_ul).trans hsim_uz
  have hcomb2 := (((hcomb1.trans hfwd').trans hmid').trans hxin_n).trans hsim_end
  have h67 : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
    have h6 : 6 < blocks.length := by omega
    rw [blockStart_succ h6]
    simp [blocks, SymTMState.toBlocks, regBlockList_length]
  exact (hcomb2.trans hret').mono (by rw [h67]; omega)

lemma fwdChain_zero_to_six {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {opIdx dh wh : ℕ} {blocks : List (List WorkSym)} {wt : Fin (k + 1) → WorkSym}
    (h : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 0, dh, wh, blockStart blocks 0, wt⟩
      ⟨opIdx * microStride + (if (6 : ℕ) = 0 then 0 else 0 + 12), dh, wh,
        blockStart blocks (0 + 6), wt⟩
      (2 * (blockStart blocks (0 + 6) - blockStart blocks 0) + 2 * 6 + 1)) :
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, wt⟩
      ⟨opIdx * microStride + 12, dh, wh, blockStart blocks 6, wt⟩
      (2 * blockStart blocks 6 + 13) := by
  have lhs_eq :
      (⟨opIdx * microStride, dh, wh, 0, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + 0, dh, wh, blockStart blocks 0, wt⟩ := by
    simp [blockStart_zero]
  have rhs_eq :
      (⟨opIdx * microStride + 12, dh, wh, blockStart blocks 6, wt⟩ : VMConfig k) =
      ⟨opIdx * microStride + (if (6 : ℕ) = 0 then 0 else 0 + 12), dh, wh,
        blockStart blocks (0 + 6), wt⟩ := rfl
  have steps_eq :
      2 * blockStart blocks 6 + 13 =
      2 * (blockStart blocks (0 + 6) - blockStart blocks 0) + 2 * 6 + 1 := by
    simp [blockStart_zero]
  rw [lhs_eq, rhs_eq, steps_eq]
  exact h

lemma retChain_six_to_zero {d k : ℕ} {prog : Fin k → Bool} {xData yAssign : ℕ → Bool}
    {opIdx dh wh tgt : ℕ} {blocks : List (List WorkSym)} {wt : Fin (k + 1) → WorkSym}
    {s : ℕ}
    (h : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, blockStart blocks 6, wt⟩
      ⟨symNextAbs opIdx (.jumpOp tgt), dh, wh, blockStart blocks (6 - 6), wt⟩
      (2 * (blockStart blocks 6 - blockStart blocks (6 - 6)) + 2 * 6 + 1)) :
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, blockStart blocks 6, wt⟩
      ⟨tgt * microStride, dh, wh, 0, wt⟩
      (2 * blockStart blocks 6 + 13) := by
  have rhs_eq :
      (⟨tgt * microStride, dh, wh, 0, wt⟩ : VMConfig k) =
      ⟨symNextAbs opIdx (.jumpOp tgt), dh, wh, blockStart blocks (6 - 6), wt⟩ := by
    simp [symNextAbs, blockStart_zero]
  have steps_eq :
      2 * blockStart blocks 6 + 13 =
      2 * (blockStart blocks 6 - blockStart blocks (6 - 6)) + 2 * 6 + 1 := by
    simp [blockStart_zero]
  rw [rhs_eq, steps_eq]
  exact h

lemma run_skip2L {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (exitSt : ℕ) (hex_lt : exitSt < microStride)
    (hs14 : ∀ ds ws wks, microStep opIdx op 14 ds ws wks =
      if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else ⟨wks, .right, .stay, .right, .internal 15⟩)
    (hs15 : ∀ ds ws wks, microStep opIdx op 15 ds ws wks =
      ⟨wks, .stay, .stay, .right, .internal 14⟩)
    (hs16 : ∀ ds ws wks, microStep opIdx op 16 ds ws wks =
      if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal exitSt⟩
      else ⟨wks, .right, .stay, .left, .internal 17⟩)
    (hs17 : ∀ ds ws wks, microStep opIdx op 17 ds ws wks =
      ⟨wks, .stay, .stay, .left, .internal 16⟩)
    {l pos wh : ℕ} (_hl1 : 1 ≤ l) (blocks : List (List WorkSym)) (hv : BlocksValid blocks)
    (h6 : 6 < blocks.length) (hlen6 : blocks[6].length = 2 * l)
    (hk7 : blockStart blocks 7 ≤ k) (hd_pos : pos + 2 * l ≤ d) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 14, 1 + pos, wh, blockStart blocks 6 + 1, wt⟩
      ⟨opIdx * microStride + exitSt, 1 + (pos + 2 * l), wh, blockStart blocks 6, wt⟩
      (4 * l + 2) := by
  intro prog wt
  have hBv := hv blocks[6] (List.getElem_mem h6)
  have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
    rw [blockStart_succ h6, hlen6]
  have hfwd : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 14, 1 + pos, wh, blockStart blocks 6 + 1, wt⟩
        ⟨opIdx * microStride + 14, 1 + (pos + m), wh, blockStart blocks 6 + 1 + 2 * m, wt⟩
        (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hj1 : 2 * m' < blocks[6].length := by omega
      have hk_1 : blockStart blocks 6 + 1 + 2 * m' < k := by omega
      have hk1_1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 := by omega
      have hk_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k := by omega
      have hk1_2 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 := by omega
      have hcell1 : wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1_1⟩ = blocks[6][2 * m'] :=
        symTapeOfList_flatten_cell blocks h6 hj1 hk1_1
      have hnb1 : blocks[6][2 * m'] ≠ .blank := hBv.2 _ (List.getElem_mem hj1)
      have hst14 : microStep opIdx (symProg.getD opIdx .haltReject) 14
          (readEndmarkedTape xData d (1 + (pos + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + 1 + 2 * m' < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m', hk1⟩ else .blank,
            .right, .stay, .right, .internal 15⟩ := by
        rw [hop_eq, hs14]
        simp [hk1_1, hcell1, hnb1]
      have hsim14 := simStep_int (h := h) (data := data) htot xData yAssign
        (s := 14) (s' := 15) (dh := 1 + (pos + m')) (wh := wh)
        (kh := blockStart blocks 6 + 1 + 2 * m')
        hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .right .stay .right hst14 (dh' := 1 + (pos + m' + 1))
        (by simp [stepHead, show 1 + (pos + m') < d + 1 by omega]; omega) rfl
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 1) (by simp [stepHead, hk_1])
        (by simp [hk1_1])
      have hst15 : microStep opIdx (symProg.getD opIdx .haltReject) 15
          (readEndmarkedTape xData d (1 + (pos + m' + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m' + 1, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + 1 + 2 * m' + 1 < k + 1 then
            wt ⟨blockStart blocks 6 + 1 + 2 * m' + 1, hk1⟩ else .blank,
            .stay, .stay, .right, .internal 14⟩ := by
        rw [hop_eq, hs15]
      have hsim15 := simStep_int (h := h) (data := data) htot xData yAssign
        (s := 15) (s' := 14) (dh := 1 + (pos + m' + 1)) (wh := wh)
        (kh := blockStart blocks 6 + 1 + 2 * m' + 1)
        hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .stay .stay .right hst15 rfl rfl
        (kh' := blockStart blocks 6 + 1 + 2 * m' + 2) (by simp [stepHead, hk_2])
        (by simp [hk1_2])
      have hcomb := (hih.trans hsim14).trans hsim15
      rw [show 1 + (pos + (m' + 1)) = 1 + (pos + m' + 1) by omega,
        show blockStart blocks 6 + 1 + 2 * (m' + 1) =
          blockStart blocks 6 + 1 + 2 * m' + 2 by omega]
      exact hcomb
  have hfwd_l := hfwd l le_rfl
  have hk1_7 : blockStart blocks 7 < k + 1 := by omega
  have hwb7 : wt ⟨blockStart blocks 7, hk1_7⟩ = .blank :=
    symTapeOfList_flatten_blank blocks h6 hk1_7
  have hbs7_eq : blockStart blocks 6 + 1 + 2 * l = blockStart blocks 7 := by omega
  have hst_turn : microStep opIdx (symProg.getD opIdx .haltReject) 14
      (readEndmarkedTape xData d (1 + (pos + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 7 < k + 1 then wt ⟨blockStart blocks 7, hk1⟩ else .blank,
        .stay, .stay, .left, .internal 16⟩ := by
    rw [hop_eq, hs14]
    simp [hk1_7, hwb7]
  have hsim_turn := simStep_int (h := h) (data := data) htot xData yAssign
    (s := 14) (s' := 16) (dh := 1 + (pos + l)) (wh := wh) (kh := blockStart blocks 7)
    hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
    _ .stay .stay .left hst_turn rfl rfl (kh' := blockStart blocks 6 + 2 * l)
    (by simp [stepHead, show blockStart blocks 7 ≠ 0 by omega]; omega)
    (by simp [hk1_7])
  have hback : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 16, 1 + (pos + l), wh, blockStart blocks 6 + 2 * l, wt⟩
        ⟨opIdx * microStride + 16, 1 + (pos + l + m), wh,
          blockStart blocks 6 + (2 * l - 2 * m), wt⟩ (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.mul_zero, Nat.sub_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hj1 : 2 * l - 2 * m' - 1 < blocks[6].length := by omega
      have hj2 : 2 * l - 2 * m' - 2 < blocks[6].length := by omega
      have hk1_1 : blockStart blocks 6 + (2 * l - 2 * m') < k + 1 := by omega
      have hk1_2 : blockStart blocks 6 + (2 * l - 2 * m' - 1) < k + 1 := by omega
      have hidx1 : blockStart blocks 6 + (2 * l - 2 * m') =
          blockStart blocks 6 + 1 + (2 * l - 2 * m' - 1) := by omega
      have hcell1 : wt ⟨blockStart blocks 6 + (2 * l - 2 * m'), hk1_1⟩ =
          blocks[6][2 * l - 2 * m' - 1] := by
        have hfin : (⟨blockStart blocks 6 + (2 * l - 2 * m'), hk1_1⟩ : Fin (k + 1)) =
            ⟨blockStart blocks 6 + 1 + (2 * l - 2 * m' - 1), by omega⟩ := Fin.ext hidx1
        rw [hfin]
        exact symTapeOfList_flatten_cell blocks h6 hj1 (by omega)
      have hnb1 : blocks[6][2 * l - 2 * m' - 1] ≠ .blank := hBv.2 _ (List.getElem_mem hj1)
      have hst16 : microStep opIdx (symProg.getD opIdx .haltReject) 16
          (readEndmarkedTape xData d (1 + (pos + l + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + (2 * l - 2 * m') < k + 1 then
            wt ⟨blockStart blocks 6 + (2 * l - 2 * m'), hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + (2 * l - 2 * m') < k + 1 then
            wt ⟨blockStart blocks 6 + (2 * l - 2 * m'), hk1⟩ else .blank,
            .right, .stay, .left, .internal 17⟩ := by
        rw [hop_eq, hs16]
        simp [hk1_1, hcell1, hnb1]
      have hsim16 := simStep_int (h := h) (data := data) htot xData yAssign
        (s := 16) (s' := 17) (dh := 1 + (pos + l + m')) (wh := wh)
        (kh := blockStart blocks 6 + (2 * l - 2 * m'))
        hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .right .stay .left hst16 (dh' := 1 + (pos + l + m' + 1))
        (by simp [stepHead, show 1 + (pos + l + m') < d + 1 by omega]; omega) rfl
        (kh' := blockStart blocks 6 + (2 * l - 2 * m' - 1)) (by simp [stepHead]; omega)
        (by simp [hk1_1])
      have hst17 : microStep opIdx (symProg.getD opIdx .haltReject) 17
          (readEndmarkedTape xData d (1 + (pos + l + m' + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 + (2 * l - 2 * m' - 1) < k + 1 then
            wt ⟨blockStart blocks 6 + (2 * l - 2 * m' - 1), hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 + (2 * l - 2 * m' - 1) < k + 1 then
            wt ⟨blockStart blocks 6 + (2 * l - 2 * m' - 1), hk1⟩ else .blank,
            .stay, .stay, .left, .internal 16⟩ := by
        rw [hop_eq, hs17]
      have hsim17 := simStep_int (h := h) (data := data) htot xData yAssign
        (s := 17) (s' := 16) (dh := 1 + (pos + l + m' + 1)) (wh := wh)
        (kh := blockStart blocks 6 + (2 * l - 2 * m' - 1))
        hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
        _ .stay .stay .left hst17 rfl rfl
        (kh' := blockStart blocks 6 + (2 * l - 2 * (m' + 1))) (by simp [stepHead]; omega)
        (by simp [hk1_2])
      have hcomb := (hih.trans hsim16).trans hsim17
      rw [show 1 + (pos + l + (m' + 1)) = 1 + (pos + l + m' + 1) by omega]
      exact hcomb
  have hback_l := hback l le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hback_l
  have hk1_6 : blockStart blocks 6 < k + 1 := by omega
  have hwb6 : wt ⟨blockStart blocks 6, hk1_6⟩ = .blank :=
    symTapeOfList_flatten_blank blocks (by omega : 6 ≤ blocks.length) hk1_6
  have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) 16
      (readEndmarkedTape xData d (1 + (pos + l + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .stay, .stay, .stay, .internal exitSt⟩ := by
    rw [hop_eq, hs16]
    simp [hk1_6, hwb6]
  have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign
    (s := 16) (s' := exitSt) (dh := 1 + (pos + l + l)) (wh := wh) (kh := blockStart blocks 6)
    hop (by unfold microStride; decide) hex_lt wt wt _ .stay .stay .stay hst_ex
    rfl rfl rfl (by simp [hk1_6])
  rw [hbs7_eq] at hfwd_l
  have hfin := ((hfwd_l.trans hsim_turn).trans hback_l).trans hsim_ex
  rw [show 1 + (pos + l + l) = 1 + (pos + 2 * l) by omega] at hfin
  exact hfin.mono (by omega)

lemma run_skipTrieNode {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipTrieNode)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (hd_pos : pos + (2 * l + 2) ≤ d) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (2 * l + 2)), wh, 0, wt⟩
      (4 * blockStart (st.toBlocks l t bm lm) 6 + 4 * l + 30) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 6 12 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + pos) wh
    (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      (2 * blockStart blocks 6 + 13) := fwdChain_zero_to_six hfwd
  have hk_b6 : blockStart blocks 6 < k := by
    have h6 : 6 < blocks.length := by omega
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      simpa [blocks, SymTMState.toBlocks, regBlockList_length] using blockStart_succ h6
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hst12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 13⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim12 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 13, 1 + (pos + 1), wh, blockStart blocks 6, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 12) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide)
      wt wt _ .right .stay .stay hst12 (dh' := 1 + (pos + 1))
      (by simp [stepHead, show 1 + pos < d + 1 by omega]; omega)
      rfl rfl (by simp [hk1_b6])
  have hst13 : microStep opIdx (symProg.getD opIdx .haltReject) 13
      (readEndmarkedTape xData d (1 + (pos + 1))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .right, .internal 14⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim13 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 13, 1 + (pos + 1), wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 14, 1 + (pos + 2), wh, blockStart blocks 6 + 1, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 13) (s' := 14) (by unfold microStride; decide) (by unfold microStride; decide)
      wt wt _ .right .stay .right hst13 (dh' := 1 + (pos + 2))
      (by simp [stepHead, show 1 + (pos + 1) < d + 1 by omega]; omega)
      rfl (kh' := blockStart blocks 6 + 1) (by simp [stepHead, hk_b6])
      (by simp [hk1_b6])
  have h2l := run_skip2L (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 18 (by unfold microStride; decide)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    hl1 blocks hv (by omega) (by simp [blocks, SymTMState.toBlocks, regBlockList_length])
    hk_len (pos := pos + 2) (wh := wh) (by omega)
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 18 6 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), show 18 + s - 18 = s by omega])
    blocks hv (a := 0) (by omega) (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len)
    (1 + (pos + (2 * l + 2))) wh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 18, 1 + (pos + (2 * l + 2)), wh, blockStart blocks 6, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (2 * l + 2)), wh, 0, wt⟩
      (2 * blockStart blocks 6 + 13) := retChain_six_to_zero hret
  have h2l' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 14, 1 + (pos + 2), wh, blockStart blocks 6 + 1, wt⟩
      ⟨opIdx * microStride + 18, 1 + (pos + (2 * l + 2)), wh, blockStart blocks 6, wt⟩
      (4 * l + 2) := by
    rw [show pos + (2 * l + 2) = pos + 2 + 2 * l by omega]
    exact h2l
  exact ((((hfwd'.trans hsim12).trans hsim13).trans h2l').trans hret').mono (by omega)

lemma run_skipTrie {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipTrie)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (trie : List PrefixTrieNode)
    (hd_pos : pos + (trie.length * (2 * l + 2) + 1) ≤ d)
    (hx_trie : ∀ j < trie.length * (2 * l + 2) + 1,
      xData (pos + j) = (encodeTrie l trie).getD j false)
    (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (trie.length * (2 * l + 2) + 1)), wh, 0, wt⟩
      (4 * blockStart (st.toBlocks l t bm lm) 6 + trie.length * (4 * l + 4) + 27) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hk_b6 : blockStart blocks 6 < k := by
    have h6 : 6 < blocks.length := by omega
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      simpa [blocks, SymTMState.toBlocks, regBlockList_length] using blockStart_succ h6
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 6 12 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + pos) wh
    (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      (2 * blockStart blocks 6 + 13) := fwdChain_zero_to_six hfwd
  have hloop : ∀ (ts : List PrefixTrieNode) (p : ℕ),
      p + ts.length * (2 * l + 2) + 1 ≤ d →
      (∀ j < ts.length * (2 * l + 2) + 1,
        xData (p + j) = (encodeTrie l ts).getD j false) →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 12, 1 + p, wh, blockStart blocks 6, wt⟩
        ⟨opIdx * microStride + 12, 1 + (p + ts.length * (2 * l + 2)), wh,
          blockStart blocks 6, wt⟩
        (ts.length * (4 * l + 4)) := by
    intro ts
    induction ts with
    | nil =>
      intro p _ _
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Simulates.refl _
    | cons nd ts' ih =>
      intro p hp hxt
      have hmul : (nd :: ts').length * (2 * l + 2) =
          (2 * l + 2) + ts'.length * (2 * l + 2) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hp_sub : p + (2 * l + 2) + ts'.length * (2 * l + 2) + 1 ≤ d := by omega
      have hnd_head : (encodeTrieNode l nd).getD 0 false = true := by
        cases nd <;> simp [encodeTrieNode]
      have hx0 : xData p = true := by
        have h0 := hxt 0 (by omega)
        rw [Nat.add_zero] at h0
        rw [h0]
        simp only [encodeTrie, List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
        have hnd_pos : 0 < (encodeTrieNode l nd).length := by rw [encodeTrieNode_length]; omega
        rw [List.getElem?_append_left hnd_pos]
        simpa [List.getD_eq_getElem?_getD] using hnd_head
      have hds12 := readEndmarkedTape_at (bits := xData) (show p < d by omega)
      have hst12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
          (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 13⟩ := by
        rw [hop_eq, hds12, hx0]; dsimp only [microStep, fwdChain]; simp
      have hsim12 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 12, 1 + p, wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 13, 1 + (p + 1), wh, blockStart blocks 6, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 12) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide)
          wt wt _ .right .stay .stay hst12 (dh' := 1 + (p + 1))
          (by simp [stepHead, show 1 + p < d + 1 by omega]; omega)
          rfl rfl (by simp [hk1_b6])
      have hst13 : microStep opIdx (symProg.getD opIdx .haltReject) 13
          (readEndmarkedTape xData d (1 + (p + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
            .right, .stay, .right, .internal 14⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
      have hsim13 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 13, 1 + (p + 1), wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 14, 1 + (p + 2), wh, blockStart blocks 6 + 1, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 13) (s' := 14) (by unfold microStride; decide) (by unfold microStride; decide)
          wt wt _ .right .stay .right hst13 (dh' := 1 + (p + 2))
          (by simp [stepHead, show 1 + (p + 1) < d + 1 by omega]; omega)
          rfl (kh' := blockStart blocks 6 + 1) (by simp [stepHead, hk_b6])
          (by simp [hk1_b6])
      have h2l := run_skip2L (k := k) (d := d) (h := h) (data := data) htot xData yAssign
        hop hop_eq 12 (by unfold microStride; decide)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        hl1 blocks hv (by omega) (by simp [blocks, SymTMState.toBlocks, regBlockList_length])
        hk_len (pos := p + 2) (wh := wh) (by omega)
      have hih := ih (p + (2 * l + 2)) (by omega)
        (fun j hj => by
          have hj_lt : (2 * l + 2) + j < (nd :: ts').length * (2 * l + 2) + 1 := by omega
          have hxj := hxt ((2 * l + 2) + j) hj_lt
          rw [show p + ((2 * l + 2) + j) = p + (2 * l + 2) + j by omega] at hxj
          rw [hxj]
          simp only [encodeTrie, List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [encodeTrieNode_length]; omega),
            encodeTrieNode_length, Nat.add_sub_cancel_left])
      have h2l' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 14, 1 + (p + 2), wh, blockStart blocks 6 + 1, wt⟩
          ⟨opIdx * microStride + 12, 1 + (p + (2 * l + 2)), wh, blockStart blocks 6, wt⟩
          (4 * l + 2) := by
        rw [show p + (2 * l + 2) = p + 2 + 2 * l by omega]
        exact h2l
      have hstep := ((hsim12.trans hsim13).trans h2l').trans hih
      have hstep' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 12, 1 + p, wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 12, 1 + (p + (nd :: ts').length * (2 * l + 2)), wh,
            blockStart blocks 6, wt⟩
          (1 + 1 + (4 * l + 2) + ts'.length * (4 * l + 4)) := by
        rw [hmul, ← Nat.add_assoc p (2 * l + 2) (ts'.length * (2 * l + 2))]
        exact hstep
      have hmul4 : (nd :: ts').length * (4 * l + 4) =
          (4 * l + 4) + ts'.length * (4 * l + 4) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact hstep'.mono (by omega)
  have hl := hloop trie pos hd_pos hx_trie
  have hend_idx : xData (pos + trie.length * (2 * l + 2)) = false := by
    have h0 := hx_trie (trie.length * (2 * l + 2)) (by omega)
    rw [h0]
    simp only [encodeTrie, List.getD_eq_getElem?_getD]
    have hfl : (trie.flatMap (encodeTrieNode l)).length = trie.length * (2 * l + 2) := by
      have := encodeTrie_length l trie
      simp only [encodeTrie, List.length_append, List.length_singleton] at this
      omega
    rw [List.getElem?_append_right (by omega), hfl, Nat.sub_self]
    rfl
  have hds_e := readEndmarkedTape_at (bits := xData)
    (show pos + trie.length * (2 * l + 2) < d by omega)
  have hst_e : microStep opIdx (symProg.getD opIdx .haltReject) 12
      (readEndmarkedTape xData d (1 + (pos + trie.length * (2 * l + 2))))
      (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 18⟩ := by
    rw [hop_eq, hds_e, hend_idx]; dsimp only [microStep, fwdChain]; simp
  have hsim_e : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 12, 1 + (pos + trie.length * (2 * l + 2)), wh,
        blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 18, 1 + (pos + (trie.length * (2 * l + 2) + 1)), wh,
        blockStart blocks 6, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 12) (s' := 18) (by unfold microStride; decide) (by unfold microStride; decide)
      wt wt _ .right .stay .stay hst_e (dh' := 1 + (pos + (trie.length * (2 * l + 2) + 1)))
      (by simp [stepHead, show 1 + (pos + trie.length * (2 * l + 2)) < d + 1 by omega]; omega)
      rfl rfl (by simp [hk1_b6])
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 18 6 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), show 18 + s - 18 = s by omega])
    blocks hv (a := 0) (by omega) (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len)
    (1 + (pos + (trie.length * (2 * l + 2) + 1))) wh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 18, 1 + (pos + (trie.length * (2 * l + 2) + 1)), wh,
        blockStart blocks 6, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (trie.length * (2 * l + 2) + 1)), wh, 0, wt⟩
      (2 * blockStart blocks 6 + 13) := by
    simpa only [Nat.zero_add, blockStart_zero, Nat.sub_zero, symNextAbs] using hret
  exact (((hfwd'.trans hl).trans hsim_e).trans hret').mono (by omega)

lemma run_skipLibGatesLoop {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (exitSt : ℕ) (hex_lt : exitSt < microStride)
    (h13 : ∀ ds ws wks, microStep opIdx op 13 ds ws wks =
      if ds = .bit1 then ⟨wks, .right, .stay, .right, .internal 14⟩
      else ⟨wks, .right, .stay, .stay, .internal exitSt⟩)
    (h14 : ∀ ds ws wks, microStep opIdx op 14 ds ws wks =
      if wks = .blank then ⟨wks, .stay, .stay, .left, .internal 16⟩
      else ⟨wks, .right, .stay, .right, .internal 15⟩)
    (h15 : ∀ ds ws wks, microStep opIdx op 15 ds ws wks =
      ⟨wks, .stay, .stay, .right, .internal 14⟩)
    (h16 : ∀ ds ws wks, microStep opIdx op 16 ds ws wks =
      if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal 18⟩
      else ⟨wks, .right, .stay, .left, .internal 17⟩)
    (h17 : ∀ ds ws wks, microStep opIdx op 17 ds ws wks =
      ⟨wks, .stay, .stay, .left, .internal 16⟩)
    (h18_20 : ∀ s, 18 ≤ s → s ≤ 20 → ∀ ds ws wks, microStep opIdx op s ds ws wks =
      ⟨wks, .right, .stay, .stay, .internal (s + 1)⟩)
    (h21 : ∀ ds ws wks, microStep opIdx op 21 ds ws wks =
      ⟨wks, .right, .stay, .stay, .internal 13⟩)
    {l : ℕ} (hl1 : 1 ≤ l) (blocks : List (List WorkSym)) (hv : BlocksValid blocks)
    (h6 : 6 < blocks.length) (hlen6 : blocks[6].length = 2 * l)
    (hk7 : blockStart blocks 7 ≤ k)
    (gs : List TermGate) (p : ℕ) (hd_pos : p + gs.length * (2 * l + 5) + 1 ≤ d)
    (hx_gs : ∀ j < gs.length * (2 * l + 5) + 1,
      xData (p + j) = (gs.flatMap (encodeLibGate l) ++ [false]).getD j false) (wh : ℕ) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 13, 1 + p, wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + exitSt, 1 + (p + gs.length * (2 * l + 5) + 1), wh,
        blockStart blocks 6, wt⟩
      (gs.length * (4 * l + 7) + 1) := by
  intro prog wt
  have hk_b6 : blockStart blocks 6 < k := by
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      simpa [hlen6] using blockStart_succ h6
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hloop : ∀ (gs' : List TermGate) (q : ℕ),
      q + gs'.length * (2 * l + 5) + 1 ≤ d →
      (∀ j < gs'.length * (2 * l + 5) + 1,
        xData (q + j) = (gs'.flatMap (encodeLibGate l) ++ [false]).getD j false) →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 13, 1 + q, wh, blockStart blocks 6, wt⟩
        ⟨opIdx * microStride + 13, 1 + (q + gs'.length * (2 * l + 5)), wh,
          blockStart blocks 6, wt⟩
        (gs'.length * (4 * l + 7)) := by
    intro gs'
    induction gs' with
    | nil =>
      intro q _ _
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact Simulates.refl _
    | cons g gr ih =>
      intro q hq hxg
      have hmul : (g :: gr).length * (2 * l + 5) =
          (2 * l + 5) + gr.length * (2 * l + 5) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hq_sub : q + (2 * l + 5) + gr.length * (2 * l + 5) + 1 ≤ d := by omega
      have hxg0 : xData q = true := by
        have h0 := hxg 0 (by simp)
        rw [Nat.add_zero] at h0
        rw [h0]
        rfl
      have hds13 := readEndmarkedTape_at (bits := xData) (show q < d by omega)
      have hst13 : microStep opIdx (symProg.getD opIdx .haltReject) 13
          (readEndmarkedTape xData d (1 + q)) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
            .right, .stay, .right, .internal 14⟩ := by
        rw [hop_eq, h13, hds13, hxg0]; simp
      have hsim13 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 13, 1 + q, wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 14, 1 + (q + 1), wh, blockStart blocks 6 + 1, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign
          (s := 13) (s' := 14) (dh := 1 + q) (wh := wh) (kh := blockStart blocks 6)
          hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          _ .right .stay .right hst13 (dh' := 1 + (q + 1))
          (by simp [stepHead, show 1 + q < d + 1 by omega]; omega)
          rfl (kh' := blockStart blocks 6 + 1) (by simp [stepHead, hk_b6])
          (by simp [hk1_b6])
      have h2l := run_skip2L (k := k) (d := d) (h := h) (data := data) htot xData yAssign
        hop hop_eq 18 (by unfold microStride; decide) h14 h15 h16 h17 hl1 blocks hv h6 hlen6
        hk7 (pos := q + 1) (wh := wh) (by omega)
      have hstep_tt : ∀ s, 18 ≤ s → s ≤ 20 → ∀ tpos, tpos < d →
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + s, 1 + tpos, wh, blockStart blocks 6, wt⟩
            ⟨opIdx * microStride + (s + 1), 1 + (tpos + 1), wh, blockStart blocks 6, wt⟩ 1 := by
        intro s hs18 hs20 tpos htpos
        have hst := h18_20 s hs18 hs20 (readEndmarkedTape xData d (1 + tpos))
          (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank)
        rw [← hop_eq] at hst
        exact simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := s) (s' := s + 1) (by unfold microStride; omega) (by unfold microStride; omega)
          wt wt _ .right .stay .stay hst (dh' := 1 + (tpos + 1))
          (by simp [stepHead, show 1 + tpos < d + 1 by omega]; omega)
          rfl rfl (by simp [hk1_b6])
      have h18 := hstep_tt 18 (by omega) (by omega) (q + 1 + 2 * l) (by omega)
      have h19 := hstep_tt 19 (by omega) (by omega) (q + 1 + 2 * l + 1) (by omega)
      have h20 := hstep_tt 20 (by omega) (by omega) (q + 1 + 2 * l + 2) (by omega)
      have hst21 := h21 (readEndmarkedTape xData d (1 + (q + 1 + 2 * l + 3)))
        (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank)
      rw [← hop_eq] at hst21
      have hsim21 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 21, 1 + (q + 1 + 2 * l + 3), wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 13, 1 + (q + (2 * l + 5)), wh, blockStart blocks 6, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign
          (s := 21) (s' := 13) (dh := 1 + (q + 1 + 2 * l + 3)) (wh := wh)
          (kh := blockStart blocks 6)
          hop (by unfold microStride; decide) (by unfold microStride; decide) wt wt
          _ .right .stay .stay hst21 (dh' := 1 + (q + (2 * l + 5)))
          (by simp [stepHead, show 1 + (q + 1 + 2 * l + 3) < d + 1 by omega]; omega)
          rfl rfl (by simp [hk1_b6])
      have hih := ih (q + (2 * l + 5)) (by omega)
        (fun j hj => by
          have hj_lt : (2 * l + 5) + j < (g :: gr).length * (2 * l + 5) + 1 := by omega
          have hxj := hxg ((2 * l + 5) + j) hj_lt
          rw [show q + ((2 * l + 5) + j) = q + (2 * l + 5) + j by omega] at hxj
          rw [hxj]
          simp only [List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [encodeLibGate_length]; omega),
            encodeLibGate_length, Nat.add_sub_cancel_left])
      have hcomb := (((((hsim13.trans h2l).trans h18).trans h19).trans h20).trans
        hsim21).trans hih
      have hcomb' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 13, 1 + q, wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 13, 1 + (q + (g :: gr).length * (2 * l + 5)), wh,
            blockStart blocks 6, wt⟩
          (1 + (4 * l + 2) + 1 + 1 + 1 + 1 + gr.length * (4 * l + 7)) := by
        rw [hmul, ← Nat.add_assoc q (2 * l + 5) (gr.length * (2 * l + 5))]
        exact hcomb
      have hmul4 : (g :: gr).length * (4 * l + 7) =
          (4 * l + 7) + gr.length * (4 * l + 7) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact hcomb'.mono (by omega)
  have hl := hloop gs p hd_pos hx_gs
  have hfl_len : (gs.flatMap (encodeLibGate l)).length = gs.length * (2 * l + 5) := by
    have hlen_fn : ∀ (xs : List TermGate),
        (xs.flatMap (encodeLibGate l)).length = xs.length * (2 * l + 5) := by
      intro xs
      induction xs with
      | nil => simp
      | cons g gr ih =>
        simp only [List.flatMap_cons, List.length_append, encodeLibGate_length, List.length_cons]
        rw [ih, Nat.add_mul, Nat.one_mul]; omega
    exact hlen_fn gs
  have hend : xData (p + gs.length * (2 * l + 5)) = false := by
    have h0 := hx_gs (gs.length * (2 * l + 5)) (by omega)
    rw [h0]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hfl_len, Nat.sub_self]
    rfl
  have hds_e := readEndmarkedTape_at (bits := xData)
    (show p + gs.length * (2 * l + 5) < d by omega)
  have hst_e : microStep opIdx (symProg.getD opIdx .haltReject) 13
      (readEndmarkedTape xData d (1 + (p + gs.length * (2 * l + 5))))
      (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .stay, .internal exitSt⟩ := by
    rw [hop_eq, h13, hds_e, hend]; simp
  have hsim_e : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 13, 1 + (p + gs.length * (2 * l + 5)), wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + exitSt, 1 + (p + gs.length * (2 * l + 5) + 1), wh,
        blockStart blocks 6, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign
      (s := 13) (s' := exitSt) (dh := 1 + (p + gs.length * (2 * l + 5))) (wh := wh)
      (kh := blockStart blocks 6)
      hop (by unfold microStride; decide) hex_lt wt wt _ .right .stay .stay hst_e
      (dh' := 1 + (p + gs.length * (2 * l + 5) + 1))
      (by simp [stepHead, show 1 + (p + gs.length * (2 * l + 5)) < d + 1 by omega]; omega)
      rfl rfl (by simp [hk1_b6])
  exact (hl.trans hsim_e).mono (by omega)

lemma run_skipLibCkt {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipLibCkt)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (c : TermCircuit)
    (hd_pos : pos + (c.gates.length * (2 * l + 5) + 2) ≤ d)
    (hx_ckt : ∀ j < c.gates.length * (2 * l + 5) + 2,
      xData (pos + j) = (encodeLibCkt l c).getD j false)
    (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (c.gates.length * (2 * l + 5) + 2)), wh, 0, wt⟩
      (4 * blockStart (st.toBlocks l t bm lm) 6 + c.gates.length * (4 * l + 7) + 29) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hk_b6 : blockStart blocks 6 < k := by
    have h6 : 6 < blocks.length := by omega
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      simpa [blocks, SymTMState.toBlocks, regBlockList_length] using blockStart_succ h6
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 6 12 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + pos) wh
    (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      (2 * blockStart blocks 6 + 13) := fwdChain_zero_to_six hfwd
  have hst12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 13⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim12 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 13, 1 + (pos + 1), wh, blockStart blocks 6, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 12) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide)
      wt wt _ .right .stay .stay hst12 (dh' := 1 + (pos + 1))
      (by simp [stepHead, show 1 + pos < d + 1 by omega]; omega)
      rfl rfl (by simp [hk1_b6])
  have hgates := run_skipLibGatesLoop (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 22 (by unfold microStride; decide)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    (fun s hs1 hs2 ds ws wks => by
      dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos hs2])
    (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
    hl1 blocks hv (by omega) (by simp [blocks, SymTMState.toBlocks, regBlockList_length])
    hk_len c.gates (pos + 1) (by omega)
    (fun j hj => by
      have hj' : 1 + j < c.gates.length * (2 * l + 5) + 2 := by omega
      have hxj := hx_ckt (1 + j) hj'
      rw [show pos + (1 + j) = pos + 1 + j by omega] at hxj
      rw [hxj]
      simp only [encodeLibCkt, List.getD_eq_getElem?_getD, List.cons_append, List.nil_append]
      rw [Nat.add_comm 1 j, List.getElem?_cons_succ]) wh
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 22 6 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 22 + s - 22 = s by omega])
    blocks hv (a := 0) (by omega) (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len)
    (1 + (pos + (c.gates.length * (2 * l + 5) + 2))) wh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 22, 1 + (pos + (c.gates.length * (2 * l + 5) + 2)), wh,
        blockStart blocks 6, wt⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + (c.gates.length * (2 * l + 5) + 2)), wh, 0, wt⟩
      (2 * blockStart blocks 6 + 13) := retChain_six_to_zero hret
  have hgates' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 13, 1 + (pos + 1), wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 22, 1 + (pos + (c.gates.length * (2 * l + 5) + 2)), wh,
        blockStart blocks 6, wt⟩ (c.gates.length * (4 * l + 7) + 1) := by
    rw [show pos + (c.gates.length * (2 * l + 5) + 2) =
      pos + 1 + c.gates.length * (2 * l + 5) + 1 by omega]
    exact hgates
  exact (((hfwd'.trans hsim12).trans hgates').trans hret').mono (by omega)

lemma run_skipLib {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .skipLib)
    {l pos : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) 7 ≤ k)
    (lib : List TermCircuit)
    (hd_pos : pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)
      ≤ d)
    (hx_lib : ∀ j < 2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1,
      xData (pos + j) = (encodeLib l lib).getD j false)
    (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨(opIdx + 1) * microStride,
        1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)),
        wh, 0, wt⟩
      (4 * blockStart (st.toBlocks l t bm lm) 6 + 2 * lib.length +
        (lib.map (fun c => c.gates.length)).sum * (4 * l + 7) + 27) := by
  intro prog wt
  set blocks := st.toBlocks l t bm lm
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : 7 ≤ blocks.length := by rw [toBlocks_length]; split_ifs <;> omega
  have hk_b6 : blockStart blocks 6 < k := by
    have h6 : 6 < blocks.length := by omega
    have hsucc : blockStart blocks 7 = blockStart blocks 6 + 2 * l + 1 := by
      simpa [blocks, SymTMState.toBlocks, regBlockList_length] using blockStart_succ h6
    omega
  have hk1_b6 : blockStart blocks 6 < k + 1 := by omega
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 6 12 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks st hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases st with ⟨w, md, mw, mk, nx⟩; cases nx <;> simp)
    blocks hv (a := 0) (by omega)
    (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len) (1 + pos) wh
    (by omega) hwh
  have hfwd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, wt⟩
      ⟨opIdx * microStride + 12, 1 + pos, wh, blockStart blocks 6, wt⟩
      (2 * blockStart blocks 6 + 13) := fwdChain_zero_to_six hfwd
  have hloop : ∀ (cs : List TermCircuit) (p : ℕ),
      p + (2 * cs.length + (cs.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1) ≤ d →
      (∀ j < 2 * cs.length + (cs.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1,
        xData (p + j) = (encodeLib l cs).getD j false) →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 12, 1 + p, wh, blockStart blocks 6, wt⟩
        ⟨opIdx * microStride + 12,
          1 + (p + (2 * cs.length + (cs.map (fun c => c.gates.length)).sum * (2 * l + 5))),
          wh, blockStart blocks 6, wt⟩
        (2 * cs.length + (cs.map (fun c => c.gates.length)).sum * (4 * l + 7)) := by
    intro cs
    induction cs with
    | nil =>
      intro p _ _
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.zero_mul,
        Nat.add_zero]
      exact Simulates.refl _
    | cons c cs' ih =>
      intro p hp hxc
      have hx0 : xData p = true := by
        have h0 := hxc 0 (by simp)
        rw [Nat.add_zero] at h0
        rw [h0]
        rfl
      have hds12 := readEndmarkedTape_at (bits := xData) (show p < d by simp at hp; omega)
      have hst12 : microStep opIdx (symProg.getD opIdx .haltReject) 12
          (readEndmarkedTape xData d (1 + p)) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
            .right, .stay, .stay, .internal 13⟩ := by
        rw [hop_eq, hds12, hx0]; dsimp only [microStep, fwdChain]; simp
      have hsim12 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 12, 1 + p, wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 13, 1 + (p + 1), wh, blockStart blocks 6, wt⟩ 1 :=
        simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 12) (s' := 13) (by unfold microStride; decide) (by unfold microStride; decide)
          wt wt _ .right .stay .stay hst12 (dh' := 1 + (p + 1))
          (by simp [stepHead, show 1 + p < d + 1 by simp at hp; omega]; omega)
          rfl rfl (by simp [hk1_b6])
      have hgates := run_skipLibGatesLoop (k := k) (d := d) (h := h) (data := data)
        htot xData yAssign hop hop_eq 12 (by unfold microStride; decide)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        (fun s hs1 hs2 ds ws wks => by
          dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos hs2])
        (fun ds ws wks => by dsimp only [microStep, fwdChain]; simp)
        hl1 blocks hv (by omega) (by simp [blocks, SymTMState.toBlocks, regBlockList_length])
        hk_len c.gates (p + 1)
        (by
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hp
          have hmul : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (2 * l + 5) =
              c.gates.length * (2 * l + 5) +
                (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5) := Nat.add_mul _ _ _
          omega)
        (fun j hj => by
          have hmul : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (2 * l + 5) =
              c.gates.length * (2 * l + 5) +
                (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5) := Nat.add_mul _ _ _
          have hj' : 1 + j < 2 * (c :: cs').length +
              ((c :: cs').map (fun x => x.gates.length)).sum * (2 * l + 5) + 1 := by
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
          have hxj := hxc (1 + j) hj'
          rw [show p + (1 + j) = p + 1 + j by omega] at hxj
          rw [hxj]
          simp only [encodeLib, List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [show encodeLibCkt l c =
            [true] ++ c.gates.flatMap (encodeLibGate l) ++ [false] from rfl]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [Nat.add_comm 1 j, List.getElem?_cons_succ]
          have hglen : (c.gates.flatMap (encodeLibGate l)).length =
              c.gates.length * (2 * l + 5) := by
            have := encodeLibCkt_length l c
            simp only [encodeLibCkt, List.length_append, List.length_cons, List.length_nil] at this
            omega
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | rfl
          · have hlt1 : j < (List.flatMap (encodeLibGate l) c.gates).length := by omega
            rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt1]
          · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
              hglen, Nat.sub_self]
            rfl) wh
      have hih := ih (p + (c.gates.length * (2 * l + 5) + 2))
        (by
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hp
          have hmul : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (2 * l + 5) =
              c.gates.length * (2 * l + 5) +
                (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5) := Nat.add_mul _ _ _
          omega)
        (fun j hj => by
          have hmul : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (2 * l + 5) =
              c.gates.length * (2 * l + 5) +
                (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5) := Nat.add_mul _ _ _
          have hj' : (c.gates.length * (2 * l + 5) + 2) + j < 2 * (c :: cs').length +
              ((c :: cs').map (fun x => x.gates.length)).sum * (2 * l + 5) + 1 := by
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
          have hxj := hxc ((c.gates.length * (2 * l + 5) + 2) + j) hj'
          rw [show p + (c.gates.length * (2 * l + 5) + 2 + j) =
            p + (c.gates.length * (2 * l + 5) + 2) + j by omega] at hxj
          rw [hxj]
          simp only [encodeLib, List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [encodeLibCkt_length]; omega),
            encodeLibCkt_length, Nat.add_sub_cancel_left])
      have hgates' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + 13, 1 + (p + 1), wh, blockStart blocks 6, wt⟩
          ⟨opIdx * microStride + 12, 1 + (p + (c.gates.length * (2 * l + 5) + 2)), wh,
            blockStart blocks 6, wt⟩ (c.gates.length * (4 * l + 7) + 1) := by
        rw [show p + (c.gates.length * (2 * l + 5) + 2) =
          p + 1 + c.gates.length * (2 * l + 5) + 1 by omega]
        exact hgates
      have hcomb := (hsim12.trans hgates').trans hih
      have hmul : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (2 * l + 5) =
          c.gates.length * (2 * l + 5) +
            (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5) := Nat.add_mul _ _ _
      have hmul2 : (c.gates.length + (cs'.map (fun x => x.gates.length)).sum) * (4 * l + 7) =
          c.gates.length * (4 * l + 7) +
            (cs'.map (fun x => x.gates.length)).sum * (4 * l + 7) := Nat.add_mul _ _ _
      simp only [List.length_cons, List.map_cons, List.sum_cons, hmul, hmul2]
      rw [show p + (2 * (cs'.length + 1) +
          (c.gates.length * (2 * l + 5) +
            (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5))) =
          p + (c.gates.length * (2 * l + 5) + 2) +
            (2 * cs'.length + (cs'.map (fun x => x.gates.length)).sum * (2 * l + 5)) by omega]
      exact hcomb.mono (by omega)
  have hl := hloop lib pos hd_pos hx_lib
  have hlen_lib : (lib.flatMap (encodeLibCkt l)).length =
      2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) := by
    have := encodeLib_length l lib
    simp only [encodeLib, List.length_append, List.length_singleton] at this
    omega
  have hend : xData (pos + (2 * lib.length +
      (lib.map (fun c => c.gates.length)).sum * (2 * l + 5))) = false := by
    have h0 := hx_lib (2 * lib.length +
      (lib.map (fun c => c.gates.length)).sum * (2 * l + 5)) (by omega)
    rw [h0]
    simp only [encodeLib, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hlen_lib, Nat.sub_self]
    rfl
  have hds_e := readEndmarkedTape_at (bits := xData)
    (show pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5)) < d by
      omega)
  have hst_e : microStep opIdx (symProg.getD opIdx .haltReject) 12
      (readEndmarkedTape xData d (1 + (pos + (2 * lib.length +
        (lib.map (fun c => c.gates.length)).sum * (2 * l + 5)))))
      (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks 6 < k + 1 then wt ⟨blockStart blocks 6, hk1⟩ else .blank,
        .right, .stay, .stay, .internal 22⟩ := by
    rw [hop_eq, hds_e, hend]; dsimp only [microStep, fwdChain]; simp
  have hsim_e : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 12,
        1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5))),
        wh, blockStart blocks 6, wt⟩
      ⟨opIdx * microStride + 22,
        1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)),
        wh, blockStart blocks 6, wt⟩ 1 :=
    simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 12) (s' := 22) (by unfold microStride; decide) (by unfold microStride; decide)
      wt wt _ .right .stay .stay hst_e
      (dh' := 1 + (pos + (2 * lib.length +
        (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)))
      (by
        simp [stepHead, show 1 + (pos + (2 * lib.length +
          (lib.map (fun c => c.gates.length)).sum * (2 * l + 5))) < d + 1 by omega]
        omega)
      rfl rfl (by simp [hk1_b6])
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 22 6 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep, fwdChain]; rw [if_neg (by omega)]; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 22 + s - 22 = s by omega])
    blocks hv (a := 0) (by omega) (le_trans (blockStart_mono (by omega : 6 ≤ 7)) hk_len)
    (1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1))) wh
  have hret' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + 22,
        1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)),
        wh, blockStart blocks 6, wt⟩
      ⟨(opIdx + 1) * microStride,
        1 + (pos + (2 * lib.length + (lib.map (fun c => c.gates.length)).sum * (2 * l + 5) + 1)),
        wh, 0, wt⟩
      (2 * blockStart blocks 6 + 13) := retChain_six_to_zero hret
  exact (((hfwd'.trans hl).trans hsim_e).trans hret').mono (by omega)

/-! ### Part 4D: Register MicroOp Simulation Lemmas -/

lemma blockStart_set_same_len (blocks : List (List WorkSym)) {i : ℕ}
    (b : List WorkSym) (hi : i < blocks.length) (hlen : b.length = blocks[i].length) (j : ℕ) :
    blockStart (blocks.set i b) j = blockStart blocks j := by
  induction blocks generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.set_cons_zero, blockStart, List.getElem_cons_zero] at hlen ⊢
        rw [hlen]
    | succ i' =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.set_cons_succ, blockStart]
        rw [ih (i := i') (by simp at hi; omega) (by simpa using hlen) j']

lemma symTapeOfList_flatten_set_cell {k : ℕ} (blocks : List (List WorkSym))
    {i j : ℕ} (hi : i < blocks.length) (hj : j < blocks[i].length)
    (hk1 : blockStart blocks i + 1 + j < k + 1) (w : WorkSym) :
    Function.update (symTapeOfList k (flattenBlocks blocks))
      ⟨blockStart blocks i + 1 + j, hk1⟩ w =
      symTapeOfList k (flattenBlocks (blocks.set i (blocks[i].set j w))) := by
  have hsucc := blockStart_succ hi
  have hmono := blockStart_mono (blocks := blocks) (show i + 1 ≤ blocks.length by omega)
  have hflat_lt : blockStart blocks i + j < (flattenBlocks blocks).length := by
    rw [flattenBlocks_length]
    omega
  have hfin : (⟨blockStart blocks i + 1 + j, hk1⟩ : Fin (k + 1)) =
      ⟨1 + (blockStart blocks i + j), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hfin, symTapeOfList_update_at _ hflat_lt, flattenBlocks_set hi hj]

def regMixList (l a b m : ℕ) : List WorkSym :=
  (regBlockList l a).take m ++ (regBlockList l b).drop m

lemma regMixList_zero (l a b : ℕ) :
    regMixList l a b 0 = regBlockList l b := by
  simp [regMixList]

lemma regMixList_all (l a b : ℕ) :
    regMixList l a b (2 * l) = regBlockList l a := by
  rw [regMixList, List.take_of_length_le (by rw [regBlockList_length]),
    List.drop_of_length_le (by rw [regBlockList_length]), List.append_nil]

lemma regMixList_length {l a b m : ℕ} (hm : m ≤ 2 * l) :
    (regMixList l a b m).length = 2 * l := by
  simp [regMixList, regBlockList_length]
  omega

lemma regMixList_getElem_lt {l a b m j : ℕ} (hm : m ≤ 2 * l) (hj : j < m) :
    (regMixList l a b m)[j]'(by rw [regMixList_length hm]; omega) =
      (regBlockList l a)[j]'(by rw [regBlockList_length]; omega) := by
  simp only [regMixList]
  have htake : ((regBlockList l a).take m).length = m := by
    simp [regBlockList_length, hm]
  rw [List.getElem_append_left (by rw [htake]; exact hj), List.getElem_take]

lemma regMixList_getElem_ge {l a b m j : ℕ} (hm : m ≤ j) (hj : j < 2 * l) :
    (regMixList l a b m)[j]'(by rw [regMixList_length (by omega)]; omega) =
      (regBlockList l b)[j]'(by rw [regBlockList_length]; omega) := by
  simp only [regMixList]
  have htake : ((regBlockList l a).take m).length = m := by
    simp [regBlockList_length]; omega
  rw [List.getElem_append_right (by rw [htake]; exact hm), List.getElem_drop]
  congr 1
  omega

lemma regMixList_set {l a b m : ℕ} (hm : m < 2 * l) :
    (regMixList l a b m).set m
      ((regBlockList l a)[m]'(by rw [regBlockList_length]; omega)) =
      regMixList l a b (m + 1) := by
  apply List.ext_getElem
  · simp [regMixList_length (by omega : m ≤ 2 * l),
      regMixList_length (by omega : m + 1 ≤ 2 * l)]
  · intro j hj1 hj2
    rw [List.length_set, regMixList_length (by omega : m ≤ 2 * l)] at hj1
    by_cases hjm : j = m
    · subst hjm
      rw [List.getElem_set_self, regMixList_getElem_lt (by omega) (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · rw [regMixList_getElem_lt (by omega) hlt,
          regMixList_getElem_lt (by omega) (by omega)]
      · rw [regMixList_getElem_ge (by omega) hj1,
          regMixList_getElem_ge (by omega) hj1]

lemma regMixList_nonblank {l a b m j : ℕ} (hl1 : 1 ≤ l) (hm : m ≤ 2 * l)
    (hj : j < 2 * l) :
    (regMixList l a b m)[j]'(by rw [regMixList_length hm]; omega) ≠ WorkSym.blank := by
  by_cases hjm : j < m
  · rw [regMixList_getElem_lt hm hjm]
    exact (regBlockList_valid hl1 a).2 _ (List.getElem_mem _)
  · rw [regMixList_getElem_ge (by omega) hj]
    exact (regBlockList_valid hl1 b).2 _ (List.getElem_mem _)

lemma testBit_add_one_of_lt {c val : ℕ}
    (h1 : ∀ j < c, val.testBit j = true) (h0 : val.testBit c = false) :
    (∀ j < c, (val + 1).testBit j = false) ∧
      (val + 1).testBit c = true ∧
      (∀ j, c < j → (val + 1).testBit j = val.testBit j) := by
  induction c generalizing val with
  | zero =>
    have hm : val % 2 = 0 := by
      have := h0
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at this
      omega
    have hval : val = 2 * (val / 2) := by omega
    have hdiv : (val + 1) / 2 = val / 2 := by
      rw [hval, Nat.mul_add_div (by decide : 0 < 2)]
      omega
    refine ⟨fun j hj => by omega, by simp [Nat.testBit_zero]; omega, ?_⟩
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [Nat.testBit_succ, hdiv]
  | succ c' ih =>
    have hm : val % 2 = 1 := by
      have := h1 0 (by omega)
      simp only [Nat.testBit_zero, decide_eq_true_eq] at this
      exact this
    have hdiv : (val + 1) / 2 = val / 2 + 1 := by
      rw [show val + 1 = 2 * (val / 2 + 1) + 0 by omega, Nat.mul_add_div (by decide : 0 < 2)]
    have h1' : ∀ j < c', (val / 2).testBit j = true := fun j hj => by
      simpa [Nat.testBit_succ] using h1 (j + 1) (by omega)
    have h0' : (val / 2).testBit c' = false := by
      simpa [Nat.testBit_succ] using h0
    obtain ⟨ha, hb, hc⟩ := ih h1' h0'
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [Nat.testBit_zero]; omega
      | succ j' => simpa [Nat.testBit_succ, hdiv] using ha j' (by omega)
    · simpa [Nat.testBit_succ, hdiv] using hb
    · intro j hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simpa [Nat.testBit_succ, hdiv] using hc j' (by omega)

lemma testBit_add_one_overflow {l val : ℕ}
    (h1 : ∀ j < l, val.testBit j = true) :
    ∀ j < l, (val + 1).testBit j = false := by
  induction l generalizing val with
  | zero => intro j hj; omega
  | succ l' ih =>
    intro j hj
    have hm : val % 2 = 1 := by
      have := h1 0 (by omega)
      simp only [Nat.testBit_zero, decide_eq_true_eq] at this
      exact this
    have hdiv : (val + 1) / 2 = val / 2 + 1 := by
      rw [show val + 1 = 2 * (val / 2 + 1) + 0 by omega, Nat.mul_add_div (by decide : 0 < 2)]
    cases j with
    | zero => simp [Nat.testBit_zero]; omega
    | succ j' =>
      simpa [Nat.testBit_succ, hdiv] using
        ih (fun i hi => by simpa [Nat.testBit_succ] using h1 (i + 1) (by omega)) j' (by omega)

lemma exists_lsb_zero (l val : ℕ) :
    (∀ j < l, val.testBit j = true) ∨
      ∃ c < l, val.testBit c = false ∧ ∀ j < c, val.testBit j = true := by
  induction l generalizing val with
  | zero => left; intro j hj; omega
  | succ l' ih =>
    by_cases h0 : val.testBit 0 = false
    · right; exact ⟨0, by omega, h0, fun j hj => by omega⟩
    · have h0t : val.testBit 0 = true := by cases h : val.testBit 0 <;> simp_all
      rcases ih (val / 2) with hAll | ⟨c, hc, hc0, hc1⟩
      · left
        intro j hj
        cases j with
        | zero => exact h0t
        | succ j' => simpa [Nat.testBit_succ] using hAll j' (by omega)
      · right
        refine ⟨c + 1, by omega, by simpa [Nat.testBit_succ] using hc0, ?_⟩
        intro j hj
        cases j with
        | zero => exact h0t
        | succ j' => simpa [Nat.testBit_succ] using hc1 j' (by omega)

lemma testBit_sub_one_of_lt {c val : ℕ}
    (h0 : ∀ j < c, val.testBit j = false) (h1 : val.testBit c = true) :
    1 ≤ val ∧
      (∀ j < c, (val - 1).testBit j = true) ∧
      (val - 1).testBit c = false ∧
      (∀ j, c < j → (val - 1).testBit j = val.testBit j) := by
  induction c generalizing val with
  | zero =>
    have hm : val % 2 = 1 := by
      have := h1
      simp only [Nat.testBit_zero, decide_eq_true_eq] at this
      exact this
    have hpos : 1 ≤ val := by omega
    have hdiv : (val - 1) / 2 = val / 2 := by
      rw [show val - 1 = 2 * (val / 2) + 0 by omega, Nat.mul_add_div (by decide : 0 < 2)]
      omega
    refine ⟨hpos, fun j hj => by omega, by simp [Nat.testBit_zero]; omega, ?_⟩
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [Nat.testBit_succ, hdiv]
  | succ c' ih =>
    have hm : val % 2 = 0 := by
      have := h0 0 (by omega)
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at this
      omega
    have h0' : ∀ j < c', (val / 2).testBit j = false := fun j hj => by
      simpa [Nat.testBit_succ] using h0 (j + 1) (by omega)
    have h1' : (val / 2).testBit c' = true := by
      simpa [Nat.testBit_succ] using h1
    obtain ⟨hpos', ha, hb, hc⟩ := ih h0' h1'
    have hpos : 2 ≤ val := by omega
    have hdiv : (val - 1) / 2 = val / 2 - 1 := by
      rw [show val - 1 = 2 * (val / 2 - 1) + 1 by omega, Nat.mul_add_div (by decide : 0 < 2)]
      omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [Nat.testBit_zero]; omega
      | succ j' => simpa [Nat.testBit_succ, hdiv] using ha j' (by omega)
    · simpa [Nat.testBit_succ, hdiv] using hb
    · intro j hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simpa [Nat.testBit_succ, hdiv] using hc j' (by omega)

lemma exists_lsb_one {l val : ℕ} (hpos : 0 < val % 2 ^ l) :
    ∃ c < l, val.testBit c = true ∧ ∀ j < c, val.testBit j = false := by
  induction l generalizing val with
  | zero => simp [Nat.mod_one] at hpos
  | succ l' ih =>
    by_cases h0 : val.testBit 0 = true
    · exact ⟨0, by omega, h0, fun j hj => by omega⟩
    · have h0f : val.testBit 0 = false := by cases h : val.testBit 0 <;> simp_all
      have hm : val % 2 = 0 := by
        simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0f
        omega
      have hdiv_pos : 0 < (val / 2) % 2 ^ l' := by
        by_contra hzero
        have hz : (val / 2) % 2 ^ l' = 0 := by omega
        have hmul : val % (2 * 2 ^ l') = 0 := by
          have hdiv := Nat.div_add_mod (val / 2) (2 ^ l')
          rw [hz, Nat.add_zero] at hdiv
          have hval : val = (2 * 2 ^ l') * ((val / 2) / 2 ^ l') := by
            calc val = 2 * (val / 2) + val % 2 := (Nat.div_add_mod val 2).symm
              _ = 2 * (2 ^ l' * ((val / 2) / 2 ^ l')) := by rw [hm, hdiv, Nat.add_zero]
              _ = (2 * 2 ^ l') * ((val / 2) / 2 ^ l') := by rw [Nat.mul_assoc]
          rw [hval, Nat.mul_mod_right]
        have hpow : (2 : ℕ) ^ (l' + 1) = 2 * 2 ^ l' := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, hmul] at hpos
        omega
      obtain ⟨c, hc, hc1, hc0⟩ := ih hdiv_pos
      refine ⟨c + 1, by omega, by simpa [Nat.testBit_succ] using hc1, ?_⟩
      intro j hj
      cases j with
      | zero => exact h0f
      | succ j' => simpa [Nat.testBit_succ] using hc0 j' (by omega)

lemma mod_two_pow_eq_zero_of_testBit_false {l val : ℕ}
    (h : ∀ j < l, val.testBit j = false) : val % 2 ^ l = 0 := by
  induction l generalizing val with
  | zero => simp [Nat.mod_one]
  | succ l' ih =>
    have h0 : val.testBit 0 = false := h 0 (by omega)
    have hm : val % 2 = 0 := by
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0
      omega
    have hz : (val / 2) % 2 ^ l' = 0 :=
      ih (fun j hj => by simpa [Nat.testBit_succ] using h (j + 1) (by omega))
    have hdiv := Nat.div_add_mod (val / 2) (2 ^ l')
    rw [hz, Nat.add_zero] at hdiv
    have hval : val = (2 * 2 ^ l') * ((val / 2) / 2 ^ l') := by
      calc val = 2 * (val / 2) + val % 2 := (Nat.div_add_mod val 2).symm
        _ = 2 * (2 ^ l' * ((val / 2) / 2 ^ l')) := by rw [hm, hdiv, Nat.add_zero]
        _ = (2 * 2 ^ l') * ((val / 2) / 2 ^ l') := by rw [Nat.mul_assoc]
    have hpow : (2 : ℕ) ^ (l' + 1) = 2 * 2 ^ l' := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, hval, Nat.mul_mod_right]

lemma symTapeOfList_toBlocks_reg_cell {k l : ℕ} (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) (r : Fin 7) {j : ℕ} (hj : j < 2 * l)
    (hk1 : blockStart (st.toBlocks l t bm lm) (regBlock r) + 1 + j < k + 1) :
    symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))
      ⟨blockStart (st.toBlocks l t bm lm) (regBlock r) + 1 + j, hk1⟩ =
      (regBlockList l (st.regs r))[j]'(by rw [regBlockList_length]; omega) := by
  have hrb := toBlocks_regBlock l st t bm lm r
  have hlen_b : regBlock r < (st.toBlocks l t bm lm).length := by
    have := regBlock_pos r; rw [toBlocks_length]; split_ifs <;> omega
  have hj' : j < ((st.toBlocks l t bm lm)[regBlock r]'hlen_b).length := by
    rw [hrb, regBlockList_length]; exact hj
  have hc := symTapeOfList_flatten_cell (st.toBlocks l t bm lm) hlen_b hj' hk1
  rw [hc]
  simp only [hrb]

lemma symTapeOfList_set_reg_cell {k l : ℕ} (blocks : List (List WorkSym))
    (b : ℕ) (regList : List WorkSym) (hb : b < blocks.length)
    (hlen : regList.length = 2 * l) (hlen_b : blocks[b].length = 2 * l)
    {j : ℕ} (hj : j < 2 * l)
    (hk1 : blockStart blocks b + 1 + j < k + 1) :
    symTapeOfList k (flattenBlocks (blocks.set b regList))
      ⟨blockStart blocks b + 1 + j, hk1⟩ = regList[j]'(by omega) := by
  have hbs := blockStart_set_same_len blocks regList hb (by omega) b
  have hfin : (⟨blockStart blocks b + 1 + j, hk1⟩ : Fin (k + 1)) =
      ⟨blockStart (blocks.set b regList) b + 1 + j, by rw [hbs]; exact hk1⟩ :=
    Fin.ext (by dsimp only; rw [hbs])
  have hj' : j < ((blocks.set b regList)[b]'(by
      simp only [List.length_set]; exact hb)).length := by
    simp [List.getElem_set_self, hlen, hj]
  have hc := symTapeOfList_flatten_cell (blocks.set b regList)
    (by simp only [List.length_set]; exact hb) hj' (by rw [hbs]; exact hk1)
  rw [hfin, hc]
  simp [List.getElem_set_self]

lemma run_readReg_blocks {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .readReg r)
    {l pos oldVal val : ℕ} (hl1 : 1 ≤ l) (blocks : List (List WorkSym))
    (hv : BlocksValid blocks) (hlen_b : regBlock r < blocks.length)
    (hblk_r : blocks[regBlock r]'hlen_b = regBlockList l oldVal)
    (hk_len : blockStart blocks (regBlock r + 1) ≤ k)
    (hd_pos : pos + l ≤ d)
    (hx_bits : ∀ j < l, xData (pos + j) = val.testBit (l - 1 - j))
    (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks' := blocks.set (regBlock r) (regBlockList l (val % 2 ^ l))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + l), wh, 0,
        symTapeOfList k (flattenBlocks blocks')⟩
      (4 * blockStart blocks (regBlock r) + 4 * regBlock r + 6 * l + 9) := by
  intro prog blocks'
  set b := regBlock r
  have hb_pos : 1 ≤ b ∧ b ≤ 7 := regBlock_pos r
  have hlen : b + 1 < blocks.length + 1 := by omega
  have hk_b : blockStart blocks b ≤ k :=
    le_trans (blockStart_mono (by omega : b ≤ b + 1)) hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 b (2 * b) (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_b) (1 + pos) wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hk1_b : blockStart blocks b < k + 1 := by omega
  have hk_b_lt : blockStart blocks b < k := by
    have hsucc := blockStart_succ hlen_b
    omega
  have hb_eq : regBlock r = b := rfl
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b)
      (readEndmarkedTape xData d (1 + pos)) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank,
        .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
    rw [hop_eq]; dsimp only [microStep]; rw [hb_eq]
    rw [fwdChain_none_of_ge b (2 * b) (2 * b) _ le_rfl]
    simp
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b) (s' := 2 * b + 1) (by unfold microStride; omega) (by unfold microStride; omega)
    _ _ _ .stay .stay .right hst0 (dh := 1 + pos) (wh := wh) rfl rfl
    (kh := blockStart blocks b) (kh' := blockStart blocks b + 1)
    (by simp [stepHead, hk_b_lt])
    (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
  let midBlocks (m : ℕ) : List (List WorkSym) :=
    blocks.set b (regMixList l (val % 2 ^ l) oldVal m)
  have hmid_len : ∀ m, (midBlocks m).length = blocks.length := fun m => by
    simp [midBlocks]
  have hmid_blen : ∀ {m}, m ≤ 2 * l → (midBlocks m)[b]'(by rw [hmid_len]; exact hlen_b) =
      regMixList l (val % 2 ^ l) oldVal m := fun hm => by
    simp [midBlocks, List.getElem_set_self]
  have hmid_bs : ∀ {m}, m ≤ 2 * l → ∀ j, blockStart (midBlocks m) j = blockStart blocks j := by
    intro m hm j
    apply blockStart_set_same_len blocks _ hlen_b
    rw [regMixList_length hm, hblk_r, regBlockList_length]
  have hloop : ∀ m ≤ l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 1), 1 + pos, wh, blockStart blocks b + 1,
          symTapeOfList k (flattenBlocks (midBlocks 0))⟩
        ⟨opIdx * microStride + (2 * b + 1), 1 + (pos + m), wh, blockStart blocks b + 1 + 2 * m,
          symTapeOfList k (flattenBlocks (midBlocks (2 * m)))⟩
        (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hm2 : 2 * m' ≤ 2 * l := by omega
      have hj1 : 2 * m' < ((midBlocks (2 * m'))[b]'(by rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen hm2, regMixList_length hm2]; omega
      have hj2 : 2 * m' + 1 < ((midBlocks (2 * m' + 1))[b]'(by
          rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen (by omega : 2 * m' + 1 ≤ 2 * l), regMixList_length (by omega)]; omega
      have hbs1 : blockStart (midBlocks (2 * m')) b = blockStart blocks b := hmid_bs hm2 b
      have hbs2 : blockStart (midBlocks (2 * m' + 1)) b = blockStart blocks b :=
        hmid_bs (by omega) b
      have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
        rw [blockStart_succ hlen_b, hblk_r, regBlockList_length]
      have hk_1 : blockStart blocks b + 1 + 2 * m' < k := by omega
      have hk1_1 : blockStart blocks b + 1 + 2 * m' < k + 1 := by omega
      have hk_2 : blockStart blocks b + 1 + 2 * m' + 1 < k := by omega
      have hk1_2 : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 := by omega
      have hcell1 : symTapeOfList k (flattenBlocks (midBlocks (2 * m')))
          ⟨blockStart blocks b + 1 + 2 * m', hk1_1⟩ =
          (regMixList l (val % 2 ^ l) oldVal (2 * m'))[2 * m']'(by
            rw [regMixList_length hm2]; omega) := by
        have hc := symTapeOfList_flatten_cell (midBlocks (2 * m'))
          (by rw [hmid_len]; exact hlen_b) hj1 (by rw [hbs1]; exact hk1_1)
        simpa [hbs1, hmid_blen hm2] using hc
      have hnb1 : (regMixList l (val % 2 ^ l) oldVal (2 * m'))[2 * m']'(by
          rw [regMixList_length hm2]; omega) ≠ .blank :=
        regMixList_nonblank hl1 hm2 (by omega)
      have hds1 := readEndmarkedTape_at (bits := xData) (show pos + m' < d by omega)
      have hbit : (if xData (pos + m') then WorkSym.one else WorkSym.zero) =
          (regBlockList l (val % 2 ^ l))[2 * m']'(by rw [regBlockList_length]; omega) := by
        rw [regBlockList_getElem_even (l := l) (val := val % 2 ^ l) hm_lt,
          hx_bits m' hm_lt, Nat.testBit_mod_two_pow val l (l - 1 - m')]
        simp [show l - 1 - m' < l by omega]
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
          (readEndmarkedTape xData d (1 + (pos + m'))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * m' < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (2 * m')))
              ⟨blockStart blocks b + 1 + 2 * m', hk1⟩ else .blank) =
          ⟨(regBlockList l (val % 2 ^ l))[2 * m']'(by rw [regBlockList_length]; omega),
            .right, .stay, .right, .internal (2 * b + 2)⟩ := by
        rw [hop_eq, hds1]
        dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_1, hcell1, if_neg hnb1]
        simp [show 2 * b + 1 + 1 = 2 * b + 2 by omega, hbit]
      have hupd1 : (if hk1 : blockStart blocks b + 1 + 2 * m' < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks (2 * m'))))
            ⟨blockStart blocks b + 1 + 2 * m', hk1⟩
            ((regBlockList l (val % 2 ^ l))[2 * m']'(by rw [regBlockList_length]; omega))
          else symTapeOfList k (flattenBlocks (midBlocks (2 * m')))) =
          symTapeOfList k (flattenBlocks (midBlocks (2 * m' + 1))) := by
        rw [dif_pos hk1_1]
        have hs := symTapeOfList_flatten_set_cell (midBlocks (2 * m'))
          (by rw [hmid_len]; exact hlen_b) hj1 (by rw [hbs1]; exact hk1_1)
          ((regBlockList l (val % 2 ^ l))[2 * m']'(by rw [regBlockList_length]; omega))
        simp only [hbs1] at hs
        rw [hs]
        congr 2
        simp only [midBlocks, List.set_set, List.getElem_set_self,
          regMixList_set (by omega : 2 * m' < 2 * l)]
      have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 1) (s' := 2 * b + 2)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .right .stay .right hst1 (dh := 1 + (pos + m')) (dh' := 1 + (pos + m' + 1)) (wh := wh)
        (by simp [stepHead, show 1 + (pos + m') < d + 1 by omega]; omega) rfl
        (kh := blockStart blocks b + 1 + 2 * m')
        (kh' := blockStart blocks b + 1 + 2 * m' + 1)
        (by simp [stepHead, hk_1]) hupd1
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 2)
          (readEndmarkedTape xData d (1 + (pos + m' + 1))) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (2 * m' + 1)))
              ⟨blockStart blocks b + 1 + 2 * m' + 1, hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 2) _ (by omega)]
        simp [show 2 * b + 2 - 1 = 2 * b + 1 by omega]
      have hupd2 : (if hk1 : blockStart blocks b + 1 + 2 * m' + 1 < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks (2 * m' + 1))))
            ⟨blockStart blocks b + 1 + 2 * m' + 1, hk1⟩ .zero
          else symTapeOfList k (flattenBlocks (midBlocks (2 * m' + 1)))) =
          symTapeOfList k (flattenBlocks (midBlocks (2 * (m' + 1)))) := by
        rw [dif_pos hk1_2]
        have hs := symTapeOfList_flatten_set_cell (midBlocks (2 * m' + 1))
          (by rw [hmid_len]; exact hlen_b) hj2 (by rw [hbs2]; exact hk1_2) .zero
        have hfin2 : (⟨blockStart blocks b + 1 + 2 * m' + 1, hk1_2⟩ : Fin (k + 1)) =
            ⟨blockStart (midBlocks (2 * m' + 1)) b + 1 + (2 * m' + 1), by
              rw [hbs2]; omega⟩ := Fin.ext (by dsimp only; rw [hbs2]; omega)
        rw [hfin2, hs]
        congr 2
        have hodd : (WorkSym.zero : WorkSym) =
            (regBlockList l (val % 2 ^ l))[2 * m' + 1]'(by rw [regBlockList_length]; omega) :=
          (regBlockList_getElem_odd hm_lt).symm
        simp only [midBlocks, List.set_set, List.getElem_set_self, hodd,
          regMixList_set (by omega : 2 * m' + 1 < 2 * l),
          show 2 * m' + 1 + 1 = 2 * (m' + 1) by omega]
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 2) (s' := 2 * b + 1)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .right hst2 (dh := 1 + (pos + m' + 1)) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * m' + 1)
        (kh' := blockStart blocks b + 1 + 2 * m' + 2)
        (by simp [stepHead, hk_2]) hupd2
      have hcomb := (hih.trans hsim1).trans hsim2
      rw [show 1 + (pos + (m' + 1)) = 1 + (pos + m' + 1) by omega,
        show blockStart blocks b + 1 + 2 * (m' + 1) =
          blockStart blocks b + 1 + 2 * m' + 2 by omega]
      exact hcomb
  have hl_loop := hloop l le_rfl
  have hmid0_eq : midBlocks 0 = blocks := by
    simp only [midBlocks, regMixList_zero]
    rw [← hb_eq, ← hblk_r]
    exact List.set_getElem_self hlen_b
  have hmid2l_eq : midBlocks (2 * l) = blocks' := by
    simp only [midBlocks, regMixList_all]; rfl
  have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
    rw [blockStart_succ hlen_b, hblk_r, regBlockList_length]
  have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
  have hwb_b1 : symTapeOfList k (flattenBlocks blocks')
      ⟨blockStart blocks (b + 1), hk1_b1⟩ = .blank := by
    have hbs_mid : blockStart blocks (b + 1) = blockStart (midBlocks (2 * l)) (b + 1) :=
      (hmid_bs (by omega : 2 * l ≤ 2 * l) (b + 1)).symm
    rw [← hmid2l_eq]
    have hc := symTapeOfList_flatten_blank (k := k) (i := b + 1) (midBlocks (2 * l))
      (by rw [hmid_len]; omega) (by rw [← hbs_mid]; exact hk1_b1)
    simpa only [hbs_mid] using hc
  have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
      (readEndmarkedTape xData d (1 + (pos + l))) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks') ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks') ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
        .stay, .stay, .stay, .internal (2 * b + 3)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
    dsimp only
    rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_b1, hwb_b1, if_pos rfl]
  have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 1) (s' := 2 * b + 3)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .stay hst_ex (dh := 1 + (pos + l)) (wh := wh) rfl rfl
    (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks (b + 1)) rfl
    (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
  have hv' : BlocksValid blocks' := by
    intro blk hblk
    rw [List.mem_iff_getElem] at hblk
    rcases hblk with ⟨j, hj, rfl⟩
    by_cases hjb : j = regBlock r
    · subst hjb; dsimp only [blocks']; rw [List.getElem_set_self]
      exact regBlockList_valid hl1 _
    · dsimp only [blocks']; rw [List.getElem_set_ne (Ne.symm hjb)]
      exact hv _ (List.getElem_mem _)
  have hlen' : b + 1 ≤ blocks'.length := by dsimp only [blocks']; rw [List.length_set]; omega
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (2 * b + 3) (b + 1) (.jumpOp (opIdx + 1)) (by unfold microStride; omega)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 3 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show 2 * b + 3 + s - 2 * b - 3 = s by omega])
    blocks' hv' (a := 0) (by omega)
    (by rw [Nat.zero_add, ← hmid2l_eq, hmid_bs (by omega) (b + 1)]; exact hk_len)
    (1 + (pos + l)) wh
  have hret' := retChain_b_to_zero hret
  have hret'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 3), 1 + (pos + l), wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks blocks')⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + l), wh, 0,
        symTapeOfList k (flattenBlocks blocks')⟩
      (2 * blockStart blocks (b + 1) + 2 * (b + 1) + 1) := by
    rw [← hmid_bs (by omega : 2 * l ≤ 2 * l) (b + 1), hmid2l_eq]
    exact hret'
  have hl_loop' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 1), 1 + pos, wh, blockStart blocks b + 1,
        symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 1), 1 + (pos + l), wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks blocks')⟩
      (2 * l) := by
    have hbs_succ' : blockStart blocks (b + 1) = blockStart blocks b + 1 + 2 * l := by omega
    have hst_eq : symTapeOfList k (flattenBlocks blocks) =
        symTapeOfList k (flattenBlocks (midBlocks 0)) := by rw [hmid0_eq]
    rw [hbs_succ', hst_eq, ← hmid2l_eq]
    exact hl_loop
  exact ((((hfwd'.trans hsim0).trans hl_loop').trans hsim_ex).trans hret'').mono
    (by rw [hbs_succ]; omega)

lemma run_readReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .readReg r)
    {l pos val : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock r + 1) ≤ k)
    (hd_pos : pos + l ≤ d)
    (hx_bits : ∀ j < l, xData (pos + j) = val.testBit (l - 1 - j))
    (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs r (val % 2 ^ l) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, 1 + pos, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, 1 + (pos + l), wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (4 * blockStart (st.toBlocks l t bm lm) (regBlock r) + 4 * regBlock r + 6 * l + 9) := by
  intro prog st'
  have hb_pos := regBlock_pos r
  have hlen_b : regBlock r < (st.toBlocks l t bm lm).length := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hrun := run_readReg_blocks (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop1 r hop_eq (oldVal := st.regs r) (val := val) hl1 (st.toBlocks l t bm lm)
    (SymTMState.toBlocks_valid hl1 st t bm lm) hlen_b (toBlocks_regBlock l st t bm lm r)
    hk_len hd_pos hx_bits wh hwh
  simpa only [toBlocks_set_reg l st t bm lm r (val % 2 ^ l)] using hrun

lemma run_zeroReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .zeroReg r)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock r + 1) ≤ k)
    (hdh : dh < d + 1) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs r 0 }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (4 * blockStart (st.toBlocks l t bm lm) (regBlock r) + 4 * regBlock r + 6 * l + 9) := by
  intro prog st'
  set blocks := st.toBlocks l t bm lm
  set b := regBlock r
  have hb_pos : 1 ≤ b ∧ b ≤ 7 := regBlock_pos r
  have hb_eq : regBlock r = b := rfl
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : b + 1 < blocks.length + 1 := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hlen_b : b < blocks.length := by omega
  have hk_b : blockStart blocks b ≤ k :=
    le_trans (blockStart_mono (by omega : b ≤ b + 1)) hk_len
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 b (2 * b) (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_b) dh wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hk1_b : blockStart blocks b < k + 1 := by omega
  have hk_b_lt : blockStart blocks b < k := by
    have hsucc := blockStart_succ hlen_b; omega
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank,
        .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b) _ le_rfl]
    simp
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b) (s' := 2 * b + 1) (by unfold microStride; omega) (by unfold microStride; omega)
    _ _ _ .stay .stay .right hst0 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b) (kh' := blockStart blocks b + 1)
    (by simp [stepHead, hk_b_lt])
    (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
  let midBlocks (m : ℕ) : List (List WorkSym) := blocks.set b (regMixList l 0 (st.regs r) m)
  have hmid_len : ∀ m, (midBlocks m).length = blocks.length := fun m => by simp [midBlocks]
  have hmid_blen : ∀ {m}, m ≤ 2 * l → (midBlocks m)[b]'(by rw [hmid_len]; exact hlen_b) =
      regMixList l 0 (st.regs r) m := fun hm => by simp [midBlocks, List.getElem_set_self]
  have hmid_bs : ∀ {m}, m ≤ 2 * l → ∀ j, blockStart (midBlocks m) j = blockStart blocks j := by
    intro m hm j
    apply blockStart_set_same_len blocks _ hlen_b
    rw [regMixList_length hm, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
    rw [blockStart_succ hlen_b, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hzero_cell : ∀ j (hj : j < 2 * l),
      (regBlockList l 0)[j]'(by rw [regBlockList_length]; omega) = WorkSym.zero := by
    intro j hj
    have hz : ∀ w ∈ regBlockList l 0, w = WorkSym.zero := by
      rw [regBlockList_zero l]
      exact fun w hw => List.eq_of_mem_replicate hw
    exact hz _ (List.getElem_mem _)
  have hloop : ∀ m ≤ 2 * l,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1,
          symTapeOfList k (flattenBlocks (midBlocks 0))⟩
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1 + m,
          symTapeOfList k (flattenBlocks (midBlocks m))⟩
        m := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < 2 * l := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      have hj : m' < ((midBlocks m')[b]'(by rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen (by omega), regMixList_length (by omega)]; omega
      have hbsm : blockStart (midBlocks m') b = blockStart blocks b := hmid_bs (by omega) b
      have hk_m : blockStart blocks b + 1 + m' < k := by omega
      have hk1_m : blockStart blocks b + 1 + m' < k + 1 := by omega
      have hcell : symTapeOfList k (flattenBlocks (midBlocks m'))
          ⟨blockStart blocks b + 1 + m', hk1_m⟩ =
          (regMixList l 0 (st.regs r) m')[m']'(by rw [regMixList_length (by omega)]; omega) := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        exact symTapeOfList_set_reg_cell blocks b (regMixList l 0 (st.regs r) m') hlen_b
          (regMixList_length (by omega)) hrb_len hm_lt hk1_m
      have hnb : (regMixList l 0 (st.regs r) m')[m']'(by
          rw [regMixList_length (by omega)]; omega) ≠ .blank :=
        regMixList_nonblank hl1 (by omega) hm_lt
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + m' < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks m'))
              ⟨blockStart blocks b + 1 + m', hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_m, hcell, if_neg hnb]
      have hupd : (if hk1 : blockStart blocks b + 1 + m' < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks m')))
            ⟨blockStart blocks b + 1 + m', hk1⟩ .zero
          else symTapeOfList k (flattenBlocks (midBlocks m'))) =
          symTapeOfList k (flattenBlocks (midBlocks (m' + 1))) := by
        rw [dif_pos hk1_m]
        have hs := symTapeOfList_flatten_set_cell (midBlocks m')
          (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_m) .zero
        simp only [hbsm] at hs
        rw [hs]
        congr 2
        simp only [midBlocks, List.set_set, List.getElem_set_self, ← hzero_cell m' hm_lt,
          regMixList_set hm_lt]
      have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 1) (s' := 2 * b + 1)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .right hst1 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + m') (kh' := blockStart blocks b + 1 + m' + 1)
        (by simp [stepHead, hk_m]) hupd
      have hcomb := hih.trans hsim1
      rw [show blockStart blocks b + 1 + (m' + 1) = blockStart blocks b + 1 + m' + 1 by omega]
      exact hcomb
  have hl_loop := hloop (2 * l) le_rfl
  have hmid0_eq : midBlocks 0 = blocks := by
    simp only [midBlocks, regMixList_zero]
    rw [← toBlocks_regBlock l st t bm lm r, List.set_getElem_self]
  have hmid2l_eq : midBlocks (2 * l) = st'.toBlocks l t bm lm := by
    simp only [midBlocks, regMixList_all]
    exact toBlocks_set_reg l st t bm lm r 0
  have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
  have hwb_b1 : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
      ⟨blockStart blocks (b + 1), hk1_b1⟩ = .blank := by
    have hbs_mid : blockStart blocks (b + 1) = blockStart (midBlocks (2 * l)) (b + 1) :=
      (hmid_bs (by omega : 2 * l ≤ 2 * l) (b + 1)).symm
    rw [← hmid2l_eq]
    have hc := symTapeOfList_flatten_blank (k := k) (i := b + 1) (midBlocks (2 * l))
      (by rw [hmid_len]; omega) (by rw [← hbs_mid]; exact hk1_b1)
    simpa only [hbs_mid] using hc
  have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
        .stay, .stay, .stay, .internal (2 * b + 2)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
    dsimp only
    rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_b1, hwb_b1, if_pos rfl]
  have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 1) (s' := 2 * b + 2)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks (b + 1)) rfl
    (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
  have hv' := SymTMState.toBlocks_valid hl1 st' t bm lm
  have hlen' : b + 1 ≤ (st'.toBlocks l t bm lm).length := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (2 * b + 2) (b + 1) (.jumpOp (opIdx + 1)) (by unfold microStride; omega)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 2 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), show 2 * b + 2 + s - 2 * b - 2 = s by omega])
    (st'.toBlocks l t bm lm) hv' (a := 0) (by omega)
    (by rw [Nat.zero_add, ← hmid2l_eq, hmid_bs (by omega) (b + 1)]; exact hk_len) dh wh
  have hret' := retChain_b_to_zero hret
  have hret'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 2), dh, wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * blockStart blocks (b + 1) + 2 * (b + 1) + 1) := by
    rw [← hmid_bs (by omega : 2 * l ≤ 2 * l) (b + 1), hmid2l_eq]
    exact hret'
  have hl_loop' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1,
        symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * l) := by
    have hbs_succ' : blockStart blocks (b + 1) = blockStart blocks b + 1 + 2 * l := by omega
    have hst_eq : symTapeOfList k (flattenBlocks blocks) =
        symTapeOfList k (flattenBlocks (midBlocks 0)) := by rw [hmid0_eq]
    rw [hbs_succ', hst_eq, ← hmid2l_eq]
    exact hl_loop
  exact ((((hfwd'.trans hsim0).trans hl_loop').trans hsim_ex).trans hret'').mono
    (by rw [hbs_succ]; omega)

def lowBitFlipList (l val m : ℕ) (fill : WorkSym) : List WorkSym :=
  (List.range l).flatMap fun j =>
    [if l - 1 - j < m then fill
      else if val.testBit (l - 1 - j) then WorkSym.one else WorkSym.zero, WorkSym.zero]

lemma lowBitFlipList_length (l val m : ℕ) (fill : WorkSym) :
    (lowBitFlipList l val m fill).length = 2 * l :=
  flatMap_pair_length _ WorkSym.zero l

lemma lowBitFlipList_getElem_even {l val m i : ℕ} (fill : WorkSym) (hi : i < l) :
    (lowBitFlipList l val m fill)[2 * i]'(by rw [lowBitFlipList_length]; omega) =
      if l - 1 - i < m then fill
      else if val.testBit (l - 1 - i) then WorkSym.one else WorkSym.zero :=
  regBlockList_getElem_even_gen _ WorkSym.zero l i hi

lemma lowBitFlipList_getElem_odd {l val m i : ℕ} (fill : WorkSym) (hi : i < l) :
    (lowBitFlipList l val m fill)[2 * i + 1]'(by rw [lowBitFlipList_length]; omega) =
      WorkSym.zero :=
  regBlockList_getElem_odd_gen _ WorkSym.zero l i hi

lemma lowBitFlipList_zero (l val : ℕ) (fill : WorkSym) :
    lowBitFlipList l val 0 fill = regBlockList l val := by
  apply List.ext_getElem
  · simp [lowBitFlipList_length, regBlockList_length]
  · intro j hj1 hj2
    rw [lowBitFlipList_length] at hj1
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < l := by omega
      have h1 := lowBitFlipList_getElem_even (l := l) (val := val) (m := 0) fill hi
      have h2 := regBlockList_getElem_even (l := l) (val := val) hi
      simpa [show i + i = 2 * i by omega] using h1.trans h2.symm
    · have hi : i < l := by omega
      have h1 := lowBitFlipList_getElem_odd (l := l) (val := val) (m := 0) fill hi
      have h2 := regBlockList_getElem_odd (l := l) (val := val) hi
      simpa using h1.trans h2.symm

lemma lowBitFlipList_nonblank {l val m j : ℕ} {fill : WorkSym} (hf : fill ≠ .blank)
    (hj : j < 2 * l) :
    (lowBitFlipList l val m fill)[j]'(by rw [lowBitFlipList_length]; omega) ≠ .blank := by
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : i < l := by omega
    have h := lowBitFlipList_getElem_even (l := l) (val := val) (m := m) fill hi
    simp only [show i + i = 2 * i by omega] at h ⊢
    rw [h]
    split_ifs <;> first | exact hf | decide
  · have hi : i < l := by omega
    rw [lowBitFlipList_getElem_odd fill hi]
    decide

lemma lowBitFlipList_set_step {l val m : ℕ} (fill : WorkSym) (hm : m < l) :
    (lowBitFlipList l val m fill).set (2 * (l - 1 - m)) fill =
      lowBitFlipList l val (m + 1) fill := by
  apply List.ext_getElem
  · simp [lowBitFlipList_length]
  · intro j hj1 hj2
    rw [List.length_set, lowBitFlipList_length] at hj1
    by_cases hjm : j = 2 * (l - 1 - m)
    · subst hjm
      rw [List.getElem_set_self, lowBitFlipList_getElem_even fill (by omega)]
      rw [if_pos (by omega)]
    · rw [List.getElem_set_ne (Ne.symm hjm)]
      rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi : i < l := by omega
        simp only [show i + i = 2 * i by omega] at hjm ⊢
        rw [lowBitFlipList_getElem_even fill hi, lowBitFlipList_getElem_even fill hi]
        have hne : l - 1 - i ≠ m := by omega
        by_cases hlt : l - 1 - i < m
        · rw [if_pos hlt, if_pos (by omega)]
        · have hlt2 : ¬ l - 1 - i < m + 1 := by omega
          rw [if_neg hlt, if_neg hlt2]
      · have hi : i < l := by omega
        rw [lowBitFlipList_getElem_odd fill hi, lowBitFlipList_getElem_odd fill hi]

lemma lowBitFlipList_inc_eq_all {l val : ℕ}
    (h1 : ∀ j < l, val.testBit j = true) :
    lowBitFlipList l val l .zero = regBlockList l ((val + 1) % 2 ^ l) := by
  apply List.ext_getElem
  · simp [lowBitFlipList_length, regBlockList_length]
  · intro j hj1 hj2
    rw [lowBitFlipList_length] at hj1
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < l := by omega
      simp only [show i + i = 2 * i by omega]
      rw [lowBitFlipList_getElem_even .zero hi, regBlockList_getElem_even hi, if_pos (by omega)]
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : l - 1 - i < l), Bool.true_and]
      rw [testBit_add_one_overflow h1 (l - 1 - i) (by omega)]
      rfl
    · have hi : i < l := by omega
      rw [lowBitFlipList_getElem_odd .zero hi, regBlockList_getElem_odd hi]

lemma lowBitFlipList_inc_eq_lt {l val c : ℕ} (hc : c < l)
    (h1 : ∀ j < c, val.testBit j = true) (h0 : val.testBit c = false) :
    (lowBitFlipList l val c .zero).set (2 * (l - 1 - c)) .one =
      regBlockList l ((val + 1) % 2 ^ l) := by
  obtain ⟨ha, hb, hgt⟩ := testBit_add_one_of_lt h1 h0
  apply List.ext_getElem
  · simp [lowBitFlipList_length, regBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, lowBitFlipList_length] at hj1
    by_cases hjc : j = 2 * (l - 1 - c)
    · subst hjc
      rw [List.getElem_set_self, regBlockList_getElem_even (by omega)]
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : l - 1 - (l - 1 - c) < l),
        Bool.true_and, show l - 1 - (l - 1 - c) = c by omega, hb]
      rfl
    · rw [List.getElem_set_ne (Ne.symm hjc)]
      rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi : i < l := by omega
        simp only [show i + i = 2 * i by omega] at hjc ⊢
        rw [lowBitFlipList_getElem_even .zero hi, regBlockList_getElem_even hi]
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : l - 1 - i < l), Bool.true_and]
        by_cases hlt : l - 1 - i < c
        · rw [if_pos hlt, ha (l - 1 - i) hlt]; rfl
        · have hgt' : c < l - 1 - i := by omega
          rw [if_neg hlt, hgt (l - 1 - i) hgt']
      · have hi : i < l := by omega
        rw [lowBitFlipList_getElem_odd .zero hi, regBlockList_getElem_odd hi]

lemma lowBitFlipList_dec_eq {l val c : ℕ} (hc : c < l)
    (h0 : ∀ j < c, val.testBit j = false) (h1 : val.testBit c = true) :
    (lowBitFlipList l val c .one).set (2 * (l - 1 - c)) .zero =
      regBlockList l (val - 1) := by
  obtain ⟨_, ha, hb, hgt⟩ := testBit_sub_one_of_lt h0 h1
  apply List.ext_getElem
  · simp [lowBitFlipList_length, regBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, lowBitFlipList_length] at hj1
    by_cases hjc : j = 2 * (l - 1 - c)
    · subst hjc
      rw [List.getElem_set_self, regBlockList_getElem_even (by omega)]
      rw [show l - 1 - (l - 1 - c) = c by omega, hb]; rfl
    · rw [List.getElem_set_ne (Ne.symm hjc)]
      rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi : i < l := by omega
        simp only [show i + i = 2 * i by omega] at hjc ⊢
        rw [lowBitFlipList_getElem_even .one hi, regBlockList_getElem_even hi]
        by_cases hlt : l - 1 - i < c
        · rw [if_pos hlt, ha (l - 1 - i) hlt]; rfl
        · have hgt' : c < l - 1 - i := by omega
          rw [if_neg hlt, hgt (l - 1 - i) hgt']
      · have hi : i < l := by omega
        rw [lowBitFlipList_getElem_odd .one hi, regBlockList_getElem_odd hi]

lemma microStep_incReg {opIdx s : ℕ} {r : Fin 7} (hs : 2 * regBlock r + 2 ≤ s)
    (ds ws : TapeSym) (wks : WorkSym) :
    let b := regBlock r
    let off := s - (2 * b + 2)
    microStep opIdx (.incReg r) s ds ws wks =
      if off = 0 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 1 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 2 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 3)⟩
        else if wks = .zero then ⟨.one, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨.zero, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 3 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (s - 1)⟩
      else if off = 4 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 1)⟩
        else ⟨wks, .stay, .stay, .left, .internal s⟩
      else retChain (2 * b + 7) b (.jumpOp (opIdx + 1)) (off - 5) wks := by
  dsimp only [microStep]; rw [fwdChain_none_of_ge _ _ _ _ hs]

lemma run_incReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .incReg r)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock r + 1) ≤ k)
    (hdh : dh < d + 1) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs r ((st.regs r + 1) % 2 ^ l) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (4 * blockStart (st.toBlocks l t bm lm) (regBlock r) + 4 * regBlock r + 6 * l + 9) := by
  intro prog st'
  set blocks := st.toBlocks l t bm lm
  set b := regBlock r
  have hb_pos : 1 ≤ b ∧ b ≤ 7 := regBlock_pos r
  have hb_eq : regBlock r = b := rfl
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : b + 1 < blocks.length + 1 := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hlen_b : b < blocks.length := by omega
  have hbs_pos : 6 ≤ blockStart blocks b := by
    dsimp only [blocks]
    rw [blockStart_toBlocks_le8 l st t bm lm (by omega : b ≤ 8), if_neg (by omega)]
    omega
  have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
    rw [blockStart_succ hlen_b, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 (b + 1) (2 * b + 2)
    (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len) dh wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hfwd'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 2), dh, wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks blocks)⟩
      (2 * blockStart blocks (b + 1) + 2 * (b + 1) + 1) := by
    rw [show 2 * b + 2 = 2 * (b + 1) by omega]
    exact hfwd'
  have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
        .stay, .stay, .left, .internal (2 * b + 3)⟩ := by
    rw [hop_eq, microStep_incReg le_rfl]
    rw [hb_eq, Nat.sub_self, if_pos rfl]
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 2) (s' := 2 * b + 3)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .left hst0 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks b + 2 * l)
    (by simp [stepHead, show blockStart blocks (b + 1) ≠ 0 by omega]; omega)
    (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
  have hk1_end : blockStart blocks b + 2 * l < k + 1 := by omega
  have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b + 2 * l < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b + 2 * l, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b + 2 * l < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b + 2 * l, hk1⟩ else .blank,
        .stay, .stay, .left, .internal (2 * b + 4)⟩ := by
    rw [hop_eq, microStep_incReg (by omega)]
    rw [hb_eq, show 2 * b + 3 - (2 * b + 2) = 1 by omega]
    rw [if_neg (by decide), if_pos rfl]
  have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 3) (s' := 2 * b + 4)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .left hst1 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b + 2 * l) (kh' := blockStart blocks b + 1 + 2 * (l - 1))
    (by simp [stepHead]; omega)
    (by rw [dif_pos hk1_end, dif_pos hk1_end, Function.update_eq_self])
  let midBlocks (m : ℕ) : List (List WorkSym) :=
    blocks.set b (lowBitFlipList l (st.regs r) m .zero)
  have hmid_len : ∀ m, (midBlocks m).length = blocks.length := fun m => by simp [midBlocks]
  have hmid_blen : ∀ m, (midBlocks m)[b]'(by rw [hmid_len]; exact hlen_b) =
      lowBitFlipList l (st.regs r) m .zero := fun m => by simp [midBlocks, List.getElem_set_self]
  have hmid_bs : ∀ m j, blockStart (midBlocks m) j = blockStart blocks j := by
    intro m j
    apply blockStart_set_same_len blocks _ hlen_b
    rw [lowBitFlipList_length, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hmid0_eq : midBlocks 0 = blocks := by
    simp only [midBlocks, lowBitFlipList_zero]
    rw [← toBlocks_regBlock l st t bm lm r, List.set_getElem_self]
  have hstep_carry : ∀ {c'}, c' ≤ l → (∀ j < c', (st.regs r).testBit j = true) →
      ∀ m ≤ c', m < l →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
          symTapeOfList k (flattenBlocks (midBlocks 0))⟩
        ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - m),
          symTapeOfList k (flattenBlocks (midBlocks m))⟩
        (2 * m) := by
    intro c' hc' h1 m hm hml
    induction m with
    | zero => simp only [Nat.sub_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      have hml' : m' < l := by omega
      have hih := ih (by omega) hml'
      have hj : 2 * (l - 1 - m') < ((midBlocks m')[b]'(by
          rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen, lowBitFlipList_length]; omega
      have hbsm : blockStart (midBlocks m') b = blockStart blocks b := hmid_bs m' b
      have hk1_m : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 := by omega
      have hcell : symTapeOfList k (flattenBlocks (midBlocks m'))
          ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1_m⟩ = .one := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hc := symTapeOfList_set_reg_cell blocks b (lowBitFlipList l (st.regs r) m' .zero)
          hlen_b (lowBitFlipList_length _ _ _ _) hrb_len (by omega) hk1_m
        rw [hc, lowBitFlipList_getElem_even .zero (by omega), if_neg (by omega),
          show l - 1 - (l - 1 - m') = m' by omega, h1 m' (by omega)]
        rfl
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 4)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks m'))
              ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .left, .internal (2 * b + 5)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 4 - (2 * b + 2) = 2 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_m, hcell]
        simp [show 2 * b + 4 + 1 = 2 * b + 5 by omega]
      have hupd : (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks m')))
            ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1⟩ .zero
          else symTapeOfList k (flattenBlocks (midBlocks m'))) =
          symTapeOfList k (flattenBlocks (midBlocks (m' + 1))) := by
        rw [dif_pos hk1_m]
        have hs := symTapeOfList_flatten_set_cell (midBlocks m')
          (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_m) .zero
        simp only [hbsm] at hs
        rw [hs]
        congr 2
        simp only [midBlocks, List.set_set, List.getElem_set_self,
          lowBitFlipList_set_step .zero hml']
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 4) (s' := 2 * b + 5)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _
        .zero .stay .stay .left hst2 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * (l - 1 - m'))
        (kh' := blockStart blocks b + 2 * (l - 1 - m'))
        (by simp [stepHead])
        hupd
      have hk1_sp : blockStart blocks b + 2 * (l - 1 - m') < k + 1 := by omega
      have hcell_sp : symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
          ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1_sp⟩ ≠ .blank := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hfin_sp : (⟨blockStart blocks b + 2 * (l - 1 - m'), hk1_sp⟩ : Fin (k + 1)) =
            ⟨blockStart blocks b + 1 + (2 * (l - 1 - m') - 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin_sp, symTapeOfList_set_reg_cell blocks b
          (lowBitFlipList l (st.regs r) (m' + 1) .zero) hlen_b
          (lowBitFlipList_length _ _ _ _) hrb_len (by omega) (by omega)]
        exact lowBitFlipList_nonblank (by decide) (by omega)
      have hst3 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 5)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
              ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
              ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1⟩ else .blank,
            .stay, .stay, .left, .internal (2 * b + 4)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 5 - (2 * b + 2) = 3 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_sp, if_neg hcell_sp]
        simp [show 2 * b + 5 - 1 = 2 * b + 4 by omega]
      have hsim3 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 5) (s' := 2 * b + 4)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .left hst3 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 2 * (l - 1 - m'))
        (kh' := blockStart blocks b + 1 + 2 * (l - 1 - (m' + 1)))
        (by simp [stepHead]; omega)
        (by rw [dif_pos hk1_sp, dif_pos hk1_sp, Function.update_eq_self])
      exact (hih.trans hsim2).trans hsim3
  have hv' := SymTMState.toBlocks_valid hl1 st' t bm lm
  have hlen' : b ≤ (st'.toBlocks l t bm lm).length := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (2 * b + 7) b (.jumpOp (opIdx + 1)) (by unfold microStride; omega)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      rw [microStep_incReg (by omega)]
      rw [hb_eq, show 2 * b + 7 + s - (2 * b + 2) = 5 + s by omega]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 5 + s - 5 = s by omega])
    (st'.toBlocks l t bm lm) hv' (a := 0) (by omega)
    (by
      rw [Nat.zero_add]
      have hle : blockStart (st'.toBlocks l t bm lm) b ≤ blockStart blocks (b + 1) := by
        dsimp only [blocks]
        rw [blockStart_toBlocks_le8 l st' t bm lm (by omega : b ≤ 8),
          blockStart_toBlocks_le8 l st t bm lm (by omega : b + 1 ≤ 8),
          if_neg (by omega), if_neg (by omega)]
        have := Nat.mul_le_mul_right (2 * l + 1) (by omega : b - 1 ≤ b + 1 - 1)
        omega
      exact le_trans hle hk_len) dh wh
  have hret' := retChain_b_to_zero hret
  have hbs_st' : blockStart (st'.toBlocks l t bm lm) b = blockStart blocks b := by
    dsimp only [blocks]
    rw [blockStart_toBlocks_le8 l st' t bm lm (by omega : b ≤ 8),
      blockStart_toBlocks_le8 l st t bm lm (by omega : b ≤ 8)]
  have hret'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 7), dh, wh, blockStart blocks b,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * blockStart blocks b + 2 * b + 1) := by
    rw [← hbs_st']; exact hret'
  have hmid_to_7 : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
        symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 7), dh, wh, blockStart blocks b,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * l + 1) := by
    rcases exists_lsb_zero l (st.regs r) with hAll | ⟨c, hc, hc0, hc1⟩
    · have hloop := hstep_carry le_rfl hAll (l - 1) (by omega) (by omega)
      have hj : 0 < ((midBlocks (l - 1))[b]'(by rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen, lowBitFlipList_length]; omega
      have hbsm : blockStart (midBlocks (l - 1)) b = blockStart blocks b := hmid_bs (l - 1) b
      have hk1_0 : blockStart blocks b + 1 < k + 1 := by omega
      have hcell0 : symTapeOfList k (flattenBlocks (midBlocks (l - 1)))
          ⟨blockStart blocks b + 1, hk1_0⟩ = .one := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hc := symTapeOfList_set_reg_cell blocks b
          (lowBitFlipList l (st.regs r) (l - 1) .zero) hlen_b
          (lowBitFlipList_length _ _ _ _) hrb_len (j := 0) (by omega) hk1_0
        have h0 : (lowBitFlipList l (st.regs r) (l - 1) .zero)[0]'(by
            rw [lowBitFlipList_length]; omega) = .one := by
          have h := lowBitFlipList_getElem_even (l := l) (val := st.regs r)
            (m := l - 1) .zero hl1
          simp only [Nat.mul_zero] at h
          rw [h, if_neg (by omega), Nat.sub_zero, hAll (l - 1) (by omega)]; rfl
        exact hc.trans h0
      have hst_last : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 4)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (l - 1)))
              ⟨blockStart blocks b + 1, hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .left, .internal (2 * b + 5)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 4 - (2 * b + 2) = 2 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_0, hcell0]
        simp [show 2 * b + 4 + 1 = 2 * b + 5 by omega]
      have hmidl_eq : midBlocks l = st'.toBlocks l t bm lm := by
        simp only [midBlocks, lowBitFlipList_inc_eq_all hAll]
        exact toBlocks_set_reg l st t bm lm r ((st.regs r + 1) % 2 ^ l)
      have hupd_last : (if hk1 : blockStart blocks b + 1 < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks (l - 1))))
            ⟨blockStart blocks b + 1, hk1⟩ .zero
          else symTapeOfList k (flattenBlocks (midBlocks (l - 1)))) =
          symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm)) := by
        rw [dif_pos hk1_0, ← hmidl_eq]
        have hs := symTapeOfList_flatten_set_cell (midBlocks (l - 1))
          (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_0) .zero
        simp only [hbsm] at hs
        rw [hs]
        congr 2
        have hstep_l := lowBitFlipList_set_step .zero (l := l) (val := st.regs r)
          (m := l - 1) (by omega)
        rw [show l - 1 - (l - 1) = 0 by omega, show l - 1 + 1 = l by omega] at hstep_l
        simp only [midBlocks, List.set_set, List.getElem_set_self, hstep_l]
      have hsim_last := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 4) (s' := 2 * b + 5)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _
        .zero .stay .stay .left hst_last (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1) (kh' := blockStart blocks b)
        (by simp [stepHead]) hupd_last
      have hk1_b : blockStart blocks b < k + 1 := by omega
      have hwb_b : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks b, hk1_b⟩ = .blank := by
        have hfin_b : (⟨blockStart blocks b, hk1_b⟩ : Fin (k + 1)) =
            ⟨blockStart (st'.toBlocks l t bm lm) b, by rw [hbs_st']; exact hk1_b⟩ :=
          Fin.ext (by dsimp only; rw [hbs_st'])
        rw [hfin_b]
        exact symTapeOfList_flatten_blank (k := k) (i := b) (st'.toBlocks l t bm lm)
          hlen' (by rw [hbs_st']; exact hk1_b)
      have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 5)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b, hk1⟩ else .blank,
            .stay, .stay, .stay, .internal (2 * b + 7)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 5 - (2 * b + 2) = 3 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_b, hwb_b, if_pos rfl]
      have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 5) (s' := 2 * b + 7)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b) (kh' := blockStart blocks b) rfl
        (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
      have hloop' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
            symTapeOfList k (flattenBlocks blocks)⟩
          ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1,
            symTapeOfList k (flattenBlocks (midBlocks (l - 1)))⟩
          (2 * (l - 1)) := by
        have hst_eq : symTapeOfList k (flattenBlocks blocks) =
            symTapeOfList k (flattenBlocks (midBlocks 0)) := by rw [hmid0_eq]
        have h0 : blockStart blocks b + 1 + 2 * (l - 1 - (l - 1)) = blockStart blocks b + 1 := by
          simp
        rw [h0] at hloop
        rw [hst_eq]; exact hloop
      exact ((hloop'.trans hsim_last).trans hsim_ex).mono (by omega)
    · have hloop := hstep_carry (Nat.le_of_lt hc) hc1 c le_rfl hc
      have hj : 2 * (l - 1 - c) < ((midBlocks c)[b]'(by
          rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen, lowBitFlipList_length]; omega
      have hbsm : blockStart (midBlocks c) b = blockStart blocks b := hmid_bs c b
      have hk1_c : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 := by omega
      have hcellc : symTapeOfList k (flattenBlocks (midBlocks c))
          ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1_c⟩ = .zero := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hfc := symTapeOfList_set_reg_cell blocks b (lowBitFlipList l (st.regs r) c .zero)
          hlen_b (lowBitFlipList_length _ _ _ _) hrb_len (by omega) hk1_c
        rw [hfc, lowBitFlipList_getElem_even .zero (by omega), if_neg (by omega),
          show l - 1 - (l - 1 - c) = c by omega, hc0]
        rfl
      have hst_flip : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 4)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks c))
              ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1⟩ else .blank) =
          ⟨.one, .stay, .stay, .stay, .internal (2 * b + 6)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 4 - (2 * b + 2) = 2 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_c, hcellc]
        simp [show 2 * b + 4 + 2 = 2 * b + 6 by omega]
      have hupd_flip : (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks c)))
            ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1⟩ .one
          else symTapeOfList k (flattenBlocks (midBlocks c))) =
          symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm)) := by
        rw [dif_pos hk1_c]
        have hs := symTapeOfList_flatten_set_cell (midBlocks c)
          (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_c) .one
        simp only [hbsm] at hs
        rw [hs]
        congr 2
        simp only [midBlocks, List.set_set, List.getElem_set_self,
          lowBitFlipList_inc_eq_lt hc hc1 hc0]
        exact toBlocks_set_reg l st t bm lm r ((st.regs r + 1) % 2 ^ l)
      have hsim_flip := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 4) (s' := 2 * b + 6)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _
        .one .stay .stay .stay hst_flip (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * (l - 1 - c))
        (kh' := blockStart blocks b + 1 + 2 * (l - 1 - c)) rfl hupd_flip
      have hscan : ∀ u ≤ 2 * (l - 1 - c) + 1,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (2 * b + 6), dh, wh,
              blockStart blocks b + 1 + 2 * (l - 1 - c),
              symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
            ⟨opIdx * microStride + (2 * b + 6), dh, wh,
              blockStart blocks b + (2 * (l - 1 - c) + 1 - u),
              symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
            u := by
        intro u
        induction u with
        | zero =>
          intro _
          have h0 : blockStart blocks b + (2 * (l - 1 - c) + 1 - 0) =
              blockStart blocks b + 1 + 2 * (l - 1 - c) := by omega
          rw [h0]; exact Simulates.refl _
        | succ u' iuh =>
          intro hu'
          have hu_lt : u' < 2 * (l - 1 - c) + 1 := by omega
          have hih := iuh (Nat.le_of_lt hu_lt)
          set j := 2 * (l - 1 - c) - u'
          have hk1_u : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 := by omega
          have hcell_u : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1_u⟩ ≠ .blank := by
            have hfin_u :
                (⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
                ⟨blockStart (st'.toBlocks l t bm lm) (regBlock r) + 1 + j, by
                  rw [hb_eq, hbs_st']; omega⟩ := Fin.ext (by
                    dsimp only; rw [hb_eq, hbs_st']; omega)
            rw [hfin_u, symTapeOfList_toBlocks_reg_cell st' t bm lm r (by omega)]
            exact (regBlockList_valid hl1 _).2 _ (List.getElem_mem _)
          have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 6)
              (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
              (if hk1 : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 then
                symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
                  ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1⟩ else .blank) =
              ⟨if hk1 : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 then
                symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
                  ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1⟩ else .blank,
                .stay, .stay, .left, .internal (2 * b + 6)⟩ := by
            rw [hop_eq, microStep_incReg (by omega)]
            rw [hb_eq, show 2 * b + 6 - (2 * b + 2) = 4 by omega]
            rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
              if_neg (by decide), if_pos rfl]
            rw [dif_pos hk1_u, if_neg hcell_u]
          have hsim_u := simStep_int (h := h) (data := data) htot xData yAssign hop
            (s := 2 * b + 6) (s' := 2 * b + 6)
            (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
            .stay .stay .left hst_u (dh := dh) (wh := wh) rfl rfl
            (kh := blockStart blocks b + (2 * (l - 1 - c) + 1 - u'))
            (kh' := blockStart blocks b + (2 * (l - 1 - c) + 1 - (u' + 1)))
            (by
              simp [stepHead]
              omega)
            (by rw [dif_pos hk1_u, dif_pos hk1_u, Function.update_eq_self])
          exact hih.trans hsim_u
      have hscan_l := hscan (2 * (l - 1 - c) + 1) le_rfl
      have hk1_b : blockStart blocks b < k + 1 := by omega
      have hwb_b : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks b, hk1_b⟩ = .blank := by
        have hfin_b : (⟨blockStart blocks b, hk1_b⟩ : Fin (k + 1)) =
            ⟨blockStart (st'.toBlocks l t bm lm) b, by rw [hbs_st']; exact hk1_b⟩ :=
          Fin.ext (by dsimp only; rw [hbs_st'])
        rw [hfin_b]
        exact symTapeOfList_flatten_blank (k := k) (i := b) (st'.toBlocks l t bm lm)
          hlen' (by rw [hbs_st']; exact hk1_b)
      have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 6)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b, hk1⟩ else .blank,
            .stay, .stay, .stay, .internal (2 * b + 7)⟩ := by
        rw [hop_eq, microStep_incReg (by omega)]
        rw [hb_eq, show 2 * b + 6 - (2 * b + 2) = 4 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_b, hwb_b, if_pos rfl]
      have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 6) (s' := 2 * b + 7)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b) (kh' := blockStart blocks b) rfl
        (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
      have hloop' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
            symTapeOfList k (flattenBlocks blocks)⟩
          ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - c),
            symTapeOfList k (flattenBlocks (midBlocks c))⟩
          (2 * c) := by
        have hst_eq : symTapeOfList k (flattenBlocks blocks) =
            symTapeOfList k (flattenBlocks (midBlocks 0)) := by rw [hmid0_eq]
        rw [hst_eq]; exact hloop
      have hscan_l' : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 6), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - c),
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
          ⟨opIdx * microStride + (2 * b + 6), dh, wh, blockStart blocks b,
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
          (2 * (l - 1 - c) + 1) := by
        have h2 : blockStart blocks b =
            blockStart blocks b + (2 * (l - 1 - c) + 1 - (2 * (l - 1 - c) + 1)) := by simp
        nth_rw 2 [h2]
        exact hscan_l
      exact (((hloop'.trans hsim_flip).trans hscan_l').trans hsim_ex).mono (by omega)
  exact ((((hfwd''.trans hsim0).trans hsim1).trans hmid_to_7).trans hret'').mono
    (by rw [hbs_succ]; omega)

lemma microStep_decReg {opIdx s : ℕ} {r : Fin 7} (hs : 2 * regBlock r + 2 ≤ s)
    (ds ws : TapeSym) (wks : WorkSym) :
    let b := regBlock r
    let off := s - (2 * b + 2)
    microStep opIdx (.decReg r) s ds ws wks =
      if off = 0 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 1 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 2 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 3)⟩
        else if wks = .one then ⟨.zero, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if off = 3 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (s - 1)⟩
      else if off = 4 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (s + 1)⟩
        else ⟨wks, .stay, .stay, .left, .internal s⟩
      else retChain (2 * b + 7) b (.jumpOp (opIdx + 1)) (off - 5) wks := by
  dsimp only [microStep]; rw [fwdChain_none_of_ge _ _ _ _ hs]

lemma run_decReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .decReg r)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock r + 1) ≤ k)
    (hpos : 0 < st.regs r % 2 ^ l)
    (hdh : dh < d + 1) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState := { st with regs := Function.update st.regs r (st.regs r - 1) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (4 * blockStart (st.toBlocks l t bm lm) (regBlock r) + 4 * regBlock r + 6 * l + 9) := by
  intro prog st'
  set blocks := st.toBlocks l t bm lm
  set b := regBlock r
  have hb_pos : 1 ≤ b ∧ b ≤ 7 := regBlock_pos r
  have hb_eq : regBlock r = b := rfl
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : b + 1 < blocks.length + 1 := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hlen_b : b < blocks.length := by omega
  have hbs_pos : 6 ≤ blockStart blocks b := by
    dsimp only [blocks]
    rw [blockStart_toBlocks_le8 l st t bm lm (by omega : b ≤ 8), if_neg (by omega)]
    omega
  have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
    rw [blockStart_succ hlen_b, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 (b + 1) (2 * b + 2)
    (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len) dh wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hfwd'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 2), dh, wh, blockStart blocks (b + 1),
        symTapeOfList k (flattenBlocks blocks)⟩
      (2 * blockStart blocks (b + 1) + 2 * (b + 1) + 1) := by
    rw [show 2 * b + 2 = 2 * (b + 1) by omega]
    exact hfwd'
  have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
        .stay, .stay, .left, .internal (2 * b + 3)⟩ := by
    rw [hop_eq, microStep_decReg le_rfl]
    rw [hb_eq, Nat.sub_self, if_pos rfl]
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 2) (s' := 2 * b + 3)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .left hst0 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks b + 2 * l)
    (by simp [stepHead, show blockStart blocks (b + 1) ≠ 0 by omega]; omega)
    (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
  have hk1_end : blockStart blocks b + 2 * l < k + 1 := by omega
  have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b + 2 * l < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b + 2 * l, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b + 2 * l < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b + 2 * l, hk1⟩ else .blank,
        .stay, .stay, .left, .internal (2 * b + 4)⟩ := by
    rw [hop_eq, microStep_decReg (by omega)]
    rw [hb_eq, show 2 * b + 3 - (2 * b + 2) = 1 by omega]
    rw [if_neg (by decide), if_pos rfl]
  have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 3) (s' := 2 * b + 4)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .left hst1 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b + 2 * l) (kh' := blockStart blocks b + 1 + 2 * (l - 1))
    (by simp [stepHead]; omega)
    (by rw [dif_pos hk1_end, dif_pos hk1_end, Function.update_eq_self])
  obtain ⟨c, hc, hc1, hc0⟩ := exists_lsb_one hpos
  let midBlocks (m : ℕ) : List (List WorkSym) :=
    blocks.set b (lowBitFlipList l (st.regs r) m .one)
  have hmid_len : ∀ m, (midBlocks m).length = blocks.length := fun m => by simp [midBlocks]
  have hmid_blen : ∀ m, (midBlocks m)[b]'(by rw [hmid_len]; exact hlen_b) =
      lowBitFlipList l (st.regs r) m .one := fun m => by simp [midBlocks, List.getElem_set_self]
  have hmid_bs : ∀ m j, blockStart (midBlocks m) j = blockStart blocks j := by
    intro m j
    apply blockStart_set_same_len blocks _ hlen_b
    rw [lowBitFlipList_length, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hmid0_eq : midBlocks 0 = blocks := by
    simp only [midBlocks, lowBitFlipList_zero]
    rw [← toBlocks_regBlock l st t bm lm r, List.set_getElem_self]
  have hloop : ∀ m ≤ c,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
          symTapeOfList k (flattenBlocks (midBlocks 0))⟩
        ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - m),
          symTapeOfList k (flattenBlocks (midBlocks m))⟩
        (2 * m) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.sub_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hmc : m' < c := by omega
      have hih := ih (Nat.le_of_lt hmc)
      have hj : 2 * (l - 1 - m') < ((midBlocks m')[b]'(by
          rw [hmid_len]; exact hlen_b)).length := by
        rw [hmid_blen, lowBitFlipList_length]; omega
      have hbsm : blockStart (midBlocks m') b = blockStart blocks b := hmid_bs m' b
      have hk1_m : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 := by omega
      have hcell : symTapeOfList k (flattenBlocks (midBlocks m'))
          ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1_m⟩ = .zero := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hfc := symTapeOfList_set_reg_cell blocks b (lowBitFlipList l (st.regs r) m' .one)
          hlen_b (lowBitFlipList_length _ _ _ _) hrb_len (by omega) hk1_m
        rw [hfc, lowBitFlipList_getElem_even .one (by omega), if_neg (by omega),
          show l - 1 - (l - 1 - m') = m' by omega, hc0 m' hmc]
        rfl
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 4)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks m'))
              ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1⟩ else .blank) =
          ⟨.one, .stay, .stay, .left, .internal (2 * b + 5)⟩ := by
        rw [hop_eq, microStep_decReg (by omega)]
        rw [hb_eq, show 2 * b + 4 - (2 * b + 2) = 2 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_m, hcell]
        simp [show 2 * b + 4 + 1 = 2 * b + 5 by omega]
      have hupd : (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - m') < k + 1 then
          Function.update (symTapeOfList k (flattenBlocks (midBlocks m')))
            ⟨blockStart blocks b + 1 + 2 * (l - 1 - m'), hk1⟩ .one
          else symTapeOfList k (flattenBlocks (midBlocks m'))) =
          symTapeOfList k (flattenBlocks (midBlocks (m' + 1))) := by
        rw [dif_pos hk1_m]
        have hs := symTapeOfList_flatten_set_cell (midBlocks m')
          (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_m) .one
        simp only [hbsm] at hs
        rw [hs]
        congr 2
        simp only [midBlocks, List.set_set, List.getElem_set_self,
          lowBitFlipList_set_step .one (by omega : m' < l)]
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 4) (s' := 2 * b + 5)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _
        .one .stay .stay .left hst2 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * (l - 1 - m'))
        (kh' := blockStart blocks b + 2 * (l - 1 - m'))
        (by simp [stepHead])
        hupd
      have hk1_sp : blockStart blocks b + 2 * (l - 1 - m') < k + 1 := by omega
      have hcell_sp : symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
          ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1_sp⟩ ≠ .blank := by
        have hrb_len : blocks[b].length = 2 * l := by
          rw [toBlocks_regBlock, regBlockList_length]
        have hfin_sp : (⟨blockStart blocks b + 2 * (l - 1 - m'), hk1_sp⟩ : Fin (k + 1)) =
            ⟨blockStart blocks b + 1 + (2 * (l - 1 - m') - 1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin_sp, symTapeOfList_set_reg_cell blocks b
          (lowBitFlipList l (st.regs r) (m' + 1) .one) hlen_b
          (lowBitFlipList_length _ _ _ _) hrb_len (by omega) (by omega)]
        exact lowBitFlipList_nonblank (by decide) (by omega)
      have hst3 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 5)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
              ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b + 2 * (l - 1 - m') < k + 1 then
            symTapeOfList k (flattenBlocks (midBlocks (m' + 1)))
              ⟨blockStart blocks b + 2 * (l - 1 - m'), hk1⟩ else .blank,
            .stay, .stay, .left, .internal (2 * b + 4)⟩ := by
        rw [hop_eq, microStep_decReg (by omega)]
        rw [hb_eq, show 2 * b + 5 - (2 * b + 2) = 3 by omega]
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
        rw [dif_pos hk1_sp, if_neg hcell_sp]
        simp [show 2 * b + 5 - 1 = 2 * b + 4 by omega]
      have hsim3 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 5) (s' := 2 * b + 4)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .left hst3 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 2 * (l - 1 - m'))
        (kh' := blockStart blocks b + 1 + 2 * (l - 1 - (m' + 1)))
        (by simp [stepHead]; omega)
        (by rw [dif_pos hk1_sp, dif_pos hk1_sp, Function.update_eq_self])
      exact (hih.trans hsim2).trans hsim3
  have hl_loop := hloop c le_rfl
  have hj : 2 * (l - 1 - c) < ((midBlocks c)[b]'(by
      rw [hmid_len]; exact hlen_b)).length := by
    rw [hmid_blen, lowBitFlipList_length]; omega
  have hbsm : blockStart (midBlocks c) b = blockStart blocks b := hmid_bs c b
  have hk1_c : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 := by omega
  have hcellc : symTapeOfList k (flattenBlocks (midBlocks c))
      ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1_c⟩ = .one := by
    have hrb_len : blocks[b].length = 2 * l := by
      rw [toBlocks_regBlock, regBlockList_length]
    have hfc := symTapeOfList_set_reg_cell blocks b (lowBitFlipList l (st.regs r) c .one)
      hlen_b (lowBitFlipList_length _ _ _ _) hrb_len (by omega) hk1_c
    rw [hfc, lowBitFlipList_getElem_even .one (by omega), if_neg (by omega),
      show l - 1 - (l - 1 - c) = c by omega, hc1]
    rfl
  have hst_flip : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 4)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 then
        symTapeOfList k (flattenBlocks (midBlocks c))
          ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .stay, .internal (2 * b + 6)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge (b + 1) (2 * b + 2) (2 * b + 4) _ (by omega)]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), dif_pos hk1_c, hcellc]
    simp [show 2 * b + 4 + 2 = 2 * b + 6 by omega]
  have hupd_flip : (if hk1 : blockStart blocks b + 1 + 2 * (l - 1 - c) < k + 1 then
      Function.update (symTapeOfList k (flattenBlocks (midBlocks c)))
        ⟨blockStart blocks b + 1 + 2 * (l - 1 - c), hk1⟩ .zero
      else symTapeOfList k (flattenBlocks (midBlocks c))) =
      symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm)) := by
    rw [dif_pos hk1_c]
    have hs := symTapeOfList_flatten_set_cell (midBlocks c)
      (by rw [hmid_len]; exact hlen_b) hj (by rw [hbsm]; exact hk1_c) .zero
    simp only [hbsm] at hs
    rw [hs]
    congr 2
    simp only [midBlocks, List.set_set, List.getElem_set_self,
      lowBitFlipList_dec_eq hc hc0 hc1]
    exact toBlocks_set_reg l st t bm lm r (st.regs r - 1)
  have hsim_flip := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 4) (s' := 2 * b + 6)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _
    .zero .stay .stay .stay hst_flip (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b + 1 + 2 * (l - 1 - c))
    (kh' := blockStart blocks b + 1 + 2 * (l - 1 - c)) rfl hupd_flip
  have hbs_st' : blockStart (st'.toBlocks l t bm lm) b = blockStart blocks b := by
    dsimp only [blocks]
    rw [blockStart_toBlocks_le8 l st' t bm lm (by omega : b ≤ 8),
      blockStart_toBlocks_le8 l st t bm lm (by omega : b ≤ 8)]
  have hscan : ∀ u ≤ 2 * (l - 1 - c) + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 6), dh, wh,
          blockStart blocks b + 1 + 2 * (l - 1 - c),
          symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
        ⟨opIdx * microStride + (2 * b + 6), dh, wh,
          blockStart blocks b + (2 * (l - 1 - c) + 1 - u),
          symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
        u := by
    intro u
    induction u with
    | zero =>
      intro _
      have h0 : blockStart blocks b + (2 * (l - 1 - c) + 1 - 0) =
          blockStart blocks b + 1 + 2 * (l - 1 - c) := by omega
      rw [h0]; exact Simulates.refl _
    | succ u' iuh =>
      intro hu'
      have hu_lt : u' < 2 * (l - 1 - c) + 1 := by omega
      have hih := iuh (Nat.le_of_lt hu_lt)
      set j := 2 * (l - 1 - c) - u'
      have hk1_u : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 := by omega
      have hcell_u : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1_u⟩ ≠ .blank := by
        have hfin_u :
            (⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart (st'.toBlocks l t bm lm) (regBlock r) + 1 + j, by
              rw [hb_eq, hbs_st']; omega⟩ := Fin.ext (by
                dsimp only; rw [hb_eq, hbs_st']; omega)
        rw [hfin_u, symTapeOfList_toBlocks_reg_cell st' t bm lm r (by omega)]
        exact (regBlockList_valid hl1 _).2 _ (List.getElem_mem _)
      have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 6)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b + (2 * (l - 1 - c) + 1 - u') < k + 1 then
            symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
              ⟨blockStart blocks b + (2 * (l - 1 - c) + 1 - u'), hk1⟩ else .blank,
            .stay, .stay, .left, .internal (2 * b + 6)⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge (b + 1) (2 * b + 2) (2 * b + 6) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), dif_pos hk1_u, if_neg hcell_u]
      have hsim_u := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 6) (s' := 2 * b + 6)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .left hst_u (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + (2 * (l - 1 - c) + 1 - u'))
        (kh' := blockStart blocks b + (2 * (l - 1 - c) + 1 - (u' + 1)))
        (by simp [stepHead]; omega)
        (by rw [dif_pos hk1_u, dif_pos hk1_u, Function.update_eq_self])
      exact hih.trans hsim_u
  have hscan_l := hscan (2 * (l - 1 - c) + 1) le_rfl
  have hv' := SymTMState.toBlocks_valid hl1 st' t bm lm
  have hlen' : b ≤ (st'.toBlocks l t bm lm).length := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hk1_b : blockStart blocks b < k + 1 := by omega
  have hwb_b : symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
      ⟨blockStart blocks b, hk1_b⟩ = .blank := by
    have hfin_b : (⟨blockStart blocks b, hk1_b⟩ : Fin (k + 1)) =
        ⟨blockStart (st'.toBlocks l t bm lm) b, by rw [hbs_st']; exact hk1_b⟩ :=
      Fin.ext (by dsimp only; rw [hbs_st'])
    rw [hfin_b]
    exact symTapeOfList_flatten_blank (k := k) (i := b) (st'.toBlocks l t bm lm)
      hlen' (by rw [hbs_st']; exact hk1_b)
  have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 6)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks b, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))
          ⟨blockStart blocks b, hk1⟩ else .blank,
        .stay, .stay, .stay, .internal (2 * b + 7)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge (b + 1) (2 * b + 2) (2 * b + 6) _ (by omega)]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), dif_pos hk1_b, hwb_b, if_pos rfl]
  have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b + 6) (s' := 2 * b + 7)
    (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
    .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b) (kh' := blockStart blocks b) rfl
    (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
  have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (2 * b + 7) b (.jumpOp (opIdx + 1)) (by unfold microStride; omega)
    (symNextAbs_jumpOp_lt hop1)
    (fun s hs _ _ wks => by
      rw [microStep_decReg (by omega)]
      rw [hb_eq, show 2 * b + 7 + s - (2 * b + 2) = 5 + s by omega]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show 5 + s - 5 = s by omega])
    (st'.toBlocks l t bm lm) hv' (a := 0) (by omega)
    (by
      rw [Nat.zero_add]
      have hle : blockStart (st'.toBlocks l t bm lm) b ≤ blockStart blocks (b + 1) := by
        dsimp only [blocks]
        rw [blockStart_toBlocks_le8 l st' t bm lm (by omega : b ≤ 8),
          blockStart_toBlocks_le8 l st t bm lm (by omega : b + 1 ≤ 8),
          if_neg (by omega), if_neg (by omega)]
        have := Nat.mul_le_mul_right (2 * l + 1) (by omega : b - 1 ≤ b + 1 - 1)
        omega
      exact le_trans hle hk_len) dh wh
  have hret' := retChain_b_to_zero hret
  have hret'' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 7), dh, wh, blockStart blocks b,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * blockStart blocks b + 2 * b + 1) := by
    rw [← hbs_st']; exact hret'
  have hl_loop' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1),
        symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + (2 * b + 4), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - c),
        symTapeOfList k (flattenBlocks (midBlocks c))⟩
      (2 * c) := by
    have hst_eq : symTapeOfList k (flattenBlocks blocks) =
        symTapeOfList k (flattenBlocks (midBlocks 0)) := by rw [hmid0_eq]
    rw [hst_eq]; exact hl_loop
  have hscan_l' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (2 * b + 6), dh, wh, blockStart blocks b + 1 + 2 * (l - 1 - c),
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      ⟨opIdx * microStride + (2 * b + 6), dh, wh, blockStart blocks b,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (2 * (l - 1 - c) + 1) := by
    have h2 : blockStart blocks b =
        blockStart blocks b + (2 * (l - 1 - c) + 1 - (2 * (l - 1 - c) + 1)) := by simp
    nth_rw 2 [h2]
    exact hscan_l
  exact ((((((hfwd''.trans hsim0).trans hsim1).trans hl_loop').trans hsim_flip).trans
    hscan_l').trans hsim_ex).trans hret'' |>.mono (by rw [hbs_succ]; omega)

lemma exists_first_true_idx (P : ℕ → Bool) (l : ℕ) :
    (∀ j < l, P j = false) ∨
      ∃ m < l, P m = true ∧ ∀ j < m, P j = false := by
  induction l with
  | zero => left; intro j hj; omega
  | succ l' ih =>
    rcases ih with hAll | ⟨m, hm, hm1, hm0⟩
    · by_cases hpl : P l' = true
      · right; exact ⟨l', by omega, hpl, hAll⟩
      · left
        intro j hj
        by_cases hjl : j = l'
        · subst hjl; cases h : P j <;> simp_all
        · exact hAll j (by omega)
    · right; exact ⟨m, by omega, hm1, hm0⟩

lemma run_branchRegZero {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx onZero onNonZero : ℕ} (hop : opIdx < symProgLen)
    (hz : onZero < symProgLen) (hnz : onNonZero < symProgLen)
    (r : Fin 7) (hop_eq : symProg.getD opIdx .haltReject = .branchRegZero r onZero onNonZero)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock r + 1) ≤ k)
    (hdh : dh < d + 1) (wh : ℕ) (hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let tgt := if st.regs r % 2 ^ l = 0 then onZero else onNonZero
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨tgt * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      (4 * blockStart (st.toBlocks l t bm lm) (regBlock r) + 4 * regBlock r + 6 * l + 10) := by
  intro prog tgt
  set blocks := st.toBlocks l t bm lm
  set b := regBlock r
  have hb_pos : 1 ≤ b ∧ b ≤ 7 := regBlock_pos r
  have hb_eq : regBlock r = b := rfl
  have hv := SymTMState.toBlocks_valid hl1 st t bm lm
  have hlen : b + 1 < blocks.length + 1 := by
    rw [toBlocks_length]; split_ifs <;> omega
  have hlen_b : b < blocks.length := by omega
  have hk_b : blockStart blocks b ≤ k :=
    le_trans (blockStart_mono (by omega : b ≤ b + 1)) hk_len
  have hbs_succ : blockStart blocks (b + 1) = blockStart blocks b + 2 * l + 1 := by
    rw [blockStart_succ hlen_b, show blocks[b] = regBlockList l (st.regs r) from
      toBlocks_regBlock l st t bm lm r, regBlockList_length]
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 b (2 * b) (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hfc => by
      dsimp only [microStep]; rw [Nat.zero_add, hfc]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_b) dh wh (by omega) hwh
  have hfwd' := fwdChain_zero_to_b hfwd
  have hk1_b : blockStart blocks b < k + 1 := by omega
  have hk_b_lt : blockStart blocks b < k := by omega
  have hst0 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank) =
      ⟨if hk1 : blockStart blocks b < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks b, hk1⟩ else .blank,
        .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
    rw [hop_eq]; dsimp only [microStep]
    rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b) _ le_rfl]
    simp
  have hsim0 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 2 * b) (s' := 2 * b + 1) (by unfold microStride; omega) (by unfold microStride; omega)
    _ _ _ .stay .stay .right hst0 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks b) (kh' := blockStart blocks b + 1)
    (by simp [stepHead, hk_b_lt])
    (by rw [dif_pos hk1_b, dif_pos hk1_b, Function.update_eq_self])
  have hscan_zero : ∀ M ≤ l,
      (∀ j < M, (st.regs r).testBit (l - 1 - j) = false) →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1,
          symTapeOfList k (flattenBlocks blocks)⟩
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1 + 2 * M,
          symTapeOfList k (flattenBlocks blocks)⟩
        (2 * M) := by
    intro M hMl hzf
    induction M with
    | zero => simp only [Nat.add_zero, Nat.mul_zero]; exact Simulates.refl _
    | succ M' ih =>
      have hM_lt : M' < l := by omega
      have hih := ih (by omega) (fun j hj => hzf j (by omega))
      have hj1 : 2 * M' < blocks[b].length := by
        rw [toBlocks_regBlock, regBlockList_length]; omega
      have hk_1 : blockStart blocks b + 1 + 2 * M' < k := by omega
      have hk1_1 : blockStart blocks b + 1 + 2 * M' < k + 1 := by omega
      have hk_2 : blockStart blocks b + 1 + 2 * M' + 1 < k := by omega
      have hk1_2 : blockStart blocks b + 1 + 2 * M' + 1 < k + 1 := by omega
      have hcell1 : symTapeOfList k (flattenBlocks blocks)
          ⟨blockStart blocks b + 1 + 2 * M', hk1_1⟩ = .zero := by
        have hc := symTapeOfList_toBlocks_reg_cell (l := l) st t bm lm r
          (j := 2 * M') (by omega) (by simpa [blocks, hb_eq] using hk1_1)
        simpa [blocks, hb_eq, regBlockList_getElem_even hM_lt, hzf M' (by omega)] using hc
      have hst1 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * M' < k + 1 then
            symTapeOfList k (flattenBlocks blocks)
              ⟨blockStart blocks b + 1 + 2 * M', hk1⟩ else .blank) =
          ⟨.zero, .stay, .stay, .right, .internal (2 * b + 2)⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_1, hcell1]
        simp [show 2 * b + 1 + 1 = 2 * b + 2 by omega]
      have hsim1 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 1) (s' := 2 * b + 2)
        (by unfold microStride; omega) (by unfold microStride; omega)
        (symTapeOfList k (flattenBlocks blocks)) (symTapeOfList k (flattenBlocks blocks))
        .zero .stay .stay .right hst1 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * M')
        (kh' := blockStart blocks b + 1 + 2 * M' + 1)
        (by simp [stepHead, hk_1])
        (by rw [dif_pos hk1_1, ← hcell1, Function.update_eq_self])
      have hst2 : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 2)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (if hk1 : blockStart blocks b + 1 + 2 * M' + 1 < k + 1 then
            symTapeOfList k (flattenBlocks blocks)
              ⟨blockStart blocks b + 1 + 2 * M' + 1, hk1⟩ else .blank) =
          ⟨if hk1 : blockStart blocks b + 1 + 2 * M' + 1 < k + 1 then
            symTapeOfList k (flattenBlocks blocks)
              ⟨blockStart blocks b + 1 + 2 * M' + 1, hk1⟩ else .blank,
            .stay, .stay, .right, .internal (2 * b + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 2) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        simp [show 2 * b + 2 - 1 = 2 * b + 1 by omega]
      have hsim2 := simStep_int (h := h) (data := data) htot xData yAssign hop
        (s := 2 * b + 2) (s' := 2 * b + 1)
        (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
        .stay .stay .right hst2 (dh := dh) (wh := wh) rfl rfl
        (kh := blockStart blocks b + 1 + 2 * M' + 1)
        (kh' := blockStart blocks b + 1 + 2 * M' + 2)
        (by simp [stepHead, hk_2])
        (by rw [dif_pos hk1_2, dif_pos hk1_2, Function.update_eq_self])
      have hcomb := (hih.trans hsim1).trans hsim2
      rw [show blockStart blocks b + 1 + 2 * (M' + 1) =
        blockStart blocks b + 1 + 2 * M' + 2 by omega]
      exact hcomb
  rcases exists_first_true_idx (fun j => (st.regs r).testBit (l - 1 - j)) l with
    hAllFalse | ⟨m₀, hm₀, hm₀_t, hm₀_f⟩
  · have hmod0 : st.regs r % 2 ^ l = 0 := by
      apply mod_two_pow_eq_zero_of_testBit_false
      intro j hj
      simpa [show l - 1 - (l - 1 - j) = j by omega] using hAllFalse (l - 1 - j) (by omega)
    have htgt : tgt = onZero := by simp [tgt, hmod0]
    rw [htgt]
    have hl_loop := hscan_zero l le_rfl hAllFalse
    have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
    have hwb_b1 : symTapeOfList k (flattenBlocks blocks)
        ⟨blockStart blocks (b + 1), hk1_b1⟩ = .blank :=
      symTapeOfList_flatten_blank blocks (by omega) hk1_b1
    have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks (b + 1) < k + 1 then
          symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
        ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
          symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
          .stay, .stay, .stay, .internal (2 * b + 4)⟩ := by
      rw [hop_eq]; dsimp only [microStep]
      rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_b1, hwb_b1, if_pos rfl]
    have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b + 1) (s' := 2 * b + 4)
      (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
      .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks (b + 1)) rfl
      (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
    have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq (2 * b + 4) (b + 1) (.jumpOp onZero) (by unfold microStride; omega)
      (symNextAbs_jumpOp_lt hz)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 4 + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), show 2 * b + 4 + s - 2 * b - 4 = s by omega])
      blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len) dh wh
    have hret' := retChain_b_to_zero hret
    have hl_loop' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks b + 1,
          symTapeOfList k (flattenBlocks blocks)⟩
        ⟨opIdx * microStride + (2 * b + 1), dh, wh, blockStart blocks (b + 1),
          symTapeOfList k (flattenBlocks blocks)⟩
        (2 * l) := by
      rw [hbs_succ, show blockStart blocks b + 2 * l + 1 =
        blockStart blocks b + 1 + 2 * l by omega]
      exact hl_loop
    exact ((((hfwd'.trans hsim0).trans hl_loop').trans hsim_ex).trans hret').mono
      (by rw [hbs_succ]; omega)
  · have hmod_nz : st.regs r % 2 ^ l ≠ 0 := by
      intro h0
      have htb := Nat.testBit_mod_two_pow (st.regs r) l (l - 1 - m₀)
      rw [h0, Nat.zero_testBit] at htb
      simp [show l - 1 - m₀ < l by omega, hm₀_t] at htb
    have htgt : tgt = onNonZero := by simp [tgt, hmod_nz]
    rw [htgt]
    have hpre := hscan_zero m₀ (Nat.le_of_lt hm₀) hm₀_f
    have hj_m : 2 * m₀ < blocks[b].length := by
      rw [toBlocks_regBlock, regBlockList_length]; omega
    have hk_m : blockStart blocks b + 1 + 2 * m₀ < k := by omega
    have hk1_m : blockStart blocks b + 1 + 2 * m₀ < k + 1 := by omega
    have hcell_m : symTapeOfList k (flattenBlocks blocks)
        ⟨blockStart blocks b + 1 + 2 * m₀, hk1_m⟩ = .one := by
      have hc := symTapeOfList_toBlocks_reg_cell (l := l) st t bm lm r
        (j := 2 * m₀) (by omega) (by simpa [blocks, hb_eq] using hk1_m)
      simpa [blocks, hb_eq, regBlockList_getElem_even hm₀, hm₀_t] using hc
    have hst_hit : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 1)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks b + 1 + 2 * m₀ < k + 1 then
          symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks b + 1 + 2 * m₀, hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .right, .internal (2 * b + 3)⟩ := by
      rw [hop_eq]; dsimp only [microStep]
      rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 1) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_pos (by omega), dif_pos hk1_m, hcell_m]
      simp [show 2 * b + 1 + 2 = 2 * b + 3 by omega]
    have hsim_hit := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b + 1) (s' := 2 * b + 3)
      (by unfold microStride; omega) (by unfold microStride; omega)
      (symTapeOfList k (flattenBlocks blocks)) (symTapeOfList k (flattenBlocks blocks))
      .one .stay .stay .right hst_hit (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks b + 1 + 2 * m₀)
      (kh' := blockStart blocks b + 1 + 2 * m₀ + 1)
      (by simp [stepHead, hk_m])
      (by rw [dif_pos hk1_m, ← hcell_m, Function.update_eq_self])
    have hBv := hv blocks[b] (List.getElem_mem hlen_b)
    have hright : ∀ u ≤ 2 * l - 2 * m₀ - 1,
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (2 * b + 3), dh, wh,
            blockStart blocks b + 1 + 2 * m₀ + 1, symTapeOfList k (flattenBlocks blocks)⟩
          ⟨opIdx * microStride + (2 * b + 3), dh, wh,
            blockStart blocks b + 1 + 2 * m₀ + 1 + u, symTapeOfList k (flattenBlocks blocks)⟩
          u := by
      intro u
      induction u with
      | zero => intro _; simp only [Nat.add_zero]; exact Simulates.refl _
      | succ u' ih =>
        intro hu'
        have hih := ih (by omega)
        have hj_u : 2 * m₀ + 1 + u' < blocks[b].length := by
          rw [toBlocks_regBlock, regBlockList_length]; omega
        have hk_u : blockStart blocks b + 1 + 2 * m₀ + 1 + u' < k := by omega
        have hk1_u : blockStart blocks b + 1 + 2 * m₀ + 1 + u' < k + 1 := by omega
        have hfin_u :
            (⟨blockStart blocks b + 1 + 2 * m₀ + 1 + u', hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks b + 1 + (2 * m₀ + 1 + u'), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hcell_u : symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks b + 1 + 2 * m₀ + 1 + u', hk1_u⟩ ≠ .blank := by
          rw [hfin_u, symTapeOfList_flatten_cell blocks hlen_b hj_u (by omega)]
          exact hBv.2 _ (List.getElem_mem hj_u)
        have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (if hk1 : blockStart blocks b + 1 + 2 * m₀ + 1 + u' < k + 1 then
              symTapeOfList k (flattenBlocks blocks)
                ⟨blockStart blocks b + 1 + 2 * m₀ + 1 + u', hk1⟩ else .blank) =
            ⟨if hk1 : blockStart blocks b + 1 + 2 * m₀ + 1 + u' < k + 1 then
              symTapeOfList k (flattenBlocks blocks)
                ⟨blockStart blocks b + 1 + 2 * m₀ + 1 + u', hk1⟩ else .blank,
              .stay, .stay, .right, .internal (2 * b + 3)⟩ := by
          rw [hop_eq]; dsimp only [microStep]
          rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 3) _ (by omega)]
          dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
            dif_pos hk1_u, if_neg hcell_u]
        have hsim_u := simStep_int (h := h) (data := data) htot xData yAssign hop
          (s := 2 * b + 3) (s' := 2 * b + 3)
          (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
          .stay .stay .right hst_u (dh := dh) (wh := wh) rfl rfl
          (kh := blockStart blocks b + 1 + 2 * m₀ + 1 + u')
          (kh' := blockStart blocks b + 1 + 2 * m₀ + 1 + u' + 1)
          (by simp [stepHead, hk_u])
          (by rw [dif_pos hk1_u, dif_pos hk1_u, Function.update_eq_self])
        have hcomb := hih.trans hsim_u
        rw [show blockStart blocks b + 1 + 2 * m₀ + 1 + (u' + 1) =
          blockStart blocks b + 1 + 2 * m₀ + 1 + u' + 1 by omega]
        exact hcomb
    have hright_l := hright (2 * l - 2 * m₀ - 1) le_rfl
    have hk1_b1 : blockStart blocks (b + 1) < k + 1 := by omega
    have hwb_b1 : symTapeOfList k (flattenBlocks blocks)
        ⟨blockStart blocks (b + 1), hk1_b1⟩ = .blank :=
      symTapeOfList_flatten_blank blocks (by omega) hk1_b1
    have hst_ex : microStep opIdx (symProg.getD opIdx .haltReject) (2 * b + 3)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks (b + 1) < k + 1 then
          symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks (b + 1), hk1⟩ else .blank) =
        ⟨if hk1 : blockStart blocks (b + 1) < k + 1 then
          symTapeOfList k (flattenBlocks blocks)
            ⟨blockStart blocks (b + 1), hk1⟩ else .blank,
          .stay, .stay, .stay, .internal (2 * b + 5 + 2 * (b + 1))⟩ := by
      rw [hop_eq]; dsimp only [microStep]
      rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 3) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        dif_pos hk1_b1, hwb_b1, if_pos rfl]
    have hsim_ex := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 2 * b + 3) (s' := 2 * b + 5 + 2 * (b + 1))
      (by unfold microStride; omega) (by unfold microStride; omega) _ _ _
      .stay .stay .stay hst_ex (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks (b + 1)) (kh' := blockStart blocks (b + 1)) rfl
      (by rw [dif_pos hk1_b1, dif_pos hk1_b1, Function.update_eq_self])
    have hret := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq (2 * b + 5 + 2 * (b + 1)) (b + 1) (.jumpOp onNonZero)
      (by unfold microStride; omega) (symNextAbs_jumpOp_lt hnz)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        rw [hb_eq, fwdChain_none_of_ge b (2 * b) (2 * b + 5 + 2 * (b + 1) + s) _ (by omega)]
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega),
          show 2 * b + 5 + 2 * (b + 1) + s - 2 * b - (5 + 2 * (b + 1)) = s by omega])
      blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; exact hk_len) dh wh
    have hret' := retChain_b_to_zero hret
    have hright_l' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (2 * b + 3), dh, wh, blockStart blocks b + 1 + 2 * m₀ + 1,
          symTapeOfList k (flattenBlocks blocks)⟩
        ⟨opIdx * microStride + (2 * b + 3), dh, wh, blockStart blocks (b + 1),
          symTapeOfList k (flattenBlocks blocks)⟩
        (2 * l - 2 * m₀ - 1) := by
      rw [hbs_succ, show blockStart blocks b + 2 * l + 1 =
        blockStart blocks b + 1 + 2 * m₀ + 1 + (2 * l - 2 * m₀ - 1) by omega]
      exact hright_l
    exact ((((((hfwd'.trans hsim0).trans hpre).trans hsim_hit).trans hright_l').trans
      hsim_ex).trans hret').mono (by rw [hbs_succ]; omega)

/-! ### Part 4D.2: Register-to-register MicroOp simulations (`copyReg`, `addR3ToR0`) -/

lemma BlocksValid_set {blocks : List (List WorkSym)} (hv : BlocksValid blocks)
    (idx : ℕ) {b' : List WorkSym} (hne : b' ≠ []) (hnb : ∀ w ∈ b', w ≠ WorkSym.blank) :
    BlocksValid (blocks.set idx b') := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rw [List.length_set] at hi
  by_cases hie : i = idx
  · subst hie; rw [List.getElem_set_self]; exact ⟨hne, hnb⟩
  · rw [List.getElem_set_ne (by omega : idx ≠ i)]; exact hv _ (List.getElem_mem _)

lemma list_getElem_of_eq {α : Type*} {xs ys : List α} (h : xs = ys) {j : ℕ}
    (hj : j < ys.length) : xs[j]'(by rw [h]; exact hj) = ys[j] := by
  subst h; rfl

lemma list_set_comm {α : Type*} (xs : List α) {i j : ℕ} (hij : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a := by
  apply List.ext_getElem
  · simp
  · intro p hp1 hp2
    simp only [List.length_set] at hp1
    by_cases hpj : p = j
    · subst hpj; rw [List.getElem_set_self, List.getElem_set_ne (by omega : i ≠ p),
        List.getElem_set_self]
    · rw [List.getElem_set_ne (by omega : j ≠ p)]
      by_cases hpi : p = i
      · subst hpi; rw [List.getElem_set_self, List.getElem_set_self]
      · rw [List.getElem_set_ne (by omega : i ≠ p), List.getElem_set_ne (by omega : i ≠ p),
          List.getElem_set_ne (by omega : j ≠ p)]

lemma symTapeOfList_block_cell {k : ℕ} (blocks curBlocks : List (List WorkSym))
    {idx j : ℕ} {B : List WorkSym}
    (hbs : blockStart curBlocks idx = blockStart blocks idx)
    (hidx : idx < curBlocks.length) (hB : curBlocks[idx] = B) (hj : j < B.length)
    (hk1 : blockStart blocks idx + 1 + j < k + 1) :
    symTapeOfList k (flattenBlocks curBlocks) ⟨blockStart blocks idx + 1 + j, hk1⟩ =
      B[j] := by
  have hfin : (⟨blockStart blocks idx + 1 + j, hk1⟩ : Fin (k + 1)) =
      ⟨blockStart curBlocks idx + 1 + j, by rw [hbs]; exact hk1⟩ :=
    Fin.ext (by dsimp only; rw [hbs])
  rw [hfin]
  exact (symTapeOfList_flatten_cell curBlocks hidx (by rw [hB]; exact hj)
    (by rw [hbs]; exact hk1)).trans (list_getElem_of_eq hB hj)

lemma symTapeOfList_set_block_cell {k : ℕ} (blocks curBlocks : List (List WorkSym))
    {idx j : ℕ} {B B' : List WorkSym} (w : WorkSym)
    (hbs : blockStart curBlocks idx = blockStart blocks idx)
    (hidx : idx < curBlocks.length) (hB : curBlocks[idx] = B)
    (hj : j < B.length) (hupd : B.set j w = B')
    (hk1 : blockStart blocks idx + 1 + j < k + 1) :
    Function.update (symTapeOfList k (flattenBlocks curBlocks))
      ⟨blockStart blocks idx + 1 + j, hk1⟩ w =
      symTapeOfList k (flattenBlocks (curBlocks.set idx B')) := by
  have hfin : (⟨blockStart blocks idx + 1 + j, hk1⟩ : Fin (k + 1)) =
      ⟨blockStart curBlocks idx + 1 + j, by rw [hbs]; exact hk1⟩ :=
    Fin.ext (by dsimp only; rw [hbs])
  rw [hfin, symTapeOfList_flatten_set_cell curBlocks hidx (by rw [hB]; exact hj)
    (by rw [hbs]; exact hk1) w]
  congr 2
  rw [hB, hupd]

def mixBlockList (l : ℕ) (bitFn : ℕ → Bool) (markIdx : ℕ) : List WorkSym :=
  (List.range l).flatMap fun j =>
    [if bitFn j then WorkSym.one else WorkSym.zero,
      if j = markIdx then WorkSym.one else WorkSym.zero]

lemma mixBlockList_length (l : ℕ) (bitFn : ℕ → Bool) (markIdx : ℕ) :
    (mixBlockList l bitFn markIdx).length = 2 * l := by
  induction l with
  | zero => simp [mixBlockList]
  | succ l' ih =>
    rw [mixBlockList, List.range_succ, List.flatMap_append, List.length_append]
    have ih' : ((List.range l').flatMap fun j =>
        [if bitFn j then WorkSym.one else WorkSym.zero,
          if j = markIdx then WorkSym.one else WorkSym.zero]).length = 2 * l' := ih
    rw [ih']
    simp [List.flatMap_cons, List.flatMap_nil]
    omega

lemma mixBlockList_getElem_even (bitFn : ℕ → Bool) (markIdx : ℕ) :
    ∀ {l i : ℕ} (hi : i < l),
      (mixBlockList l bitFn markIdx)[2 * i]'(by rw [mixBlockList_length]; omega) =
        if bitFn i then WorkSym.one else WorkSym.zero := by
  intro l
  induction l with
  | zero => intro i hi; omega
  | succ l' ih =>
    intro i hi
    simp only [mixBlockList, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hlen : ((List.range l').flatMap fun j =>
        [if bitFn j then WorkSym.one else WorkSym.zero,
          if j = markIdx then WorkSym.one else WorkSym.zero]).length = 2 * l' :=
      mixBlockList_length l' bitFn markIdx
    by_cases hil : i < l'
    · rw [List.getElem_append_left (by omega)]
      exact ih hil
    · have hieq : i = l' := by omega
      subst hieq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

lemma mixBlockList_getElem_odd (bitFn : ℕ → Bool) (markIdx : ℕ) :
    ∀ {l i : ℕ} (hi : i < l),
      (mixBlockList l bitFn markIdx)[2 * i + 1]'(by rw [mixBlockList_length]; omega) =
        if i = markIdx then WorkSym.one else WorkSym.zero := by
  intro l
  induction l with
  | zero => intro i hi; omega
  | succ l' ih =>
    intro i hi
    simp only [mixBlockList, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hlen : ((List.range l').flatMap fun j =>
        [if bitFn j then WorkSym.one else WorkSym.zero,
          if j = markIdx then WorkSym.one else WorkSym.zero]).length = 2 * l' :=
      mixBlockList_length l' bitFn markIdx
    by_cases hil : i < l'
    · rw [List.getElem_append_left (by omega)]
      exact ih hil
    · have hieq : i = l' := by omega
      subst hieq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

lemma mixBlockList_nonblank {l : ℕ} (bitFn : ℕ → Bool) (markIdx : ℕ) :
    ∀ w ∈ mixBlockList l bitFn markIdx, w ≠ WorkSym.blank := by
  intro w hw
  rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
  rw [mixBlockList_length] at hj
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hi : i < l := by omega
    simp only [show i + i = 2 * i by omega]
    rw [mixBlockList_getElem_even bitFn markIdx hi]
    split_ifs <;> decide
  · have hi : i < l := by omega
    rw [mixBlockList_getElem_odd bitFn markIdx hi]
    split_ifs <;> decide

lemma mixBlockList_getElem_nonblank {l j : ℕ} (bitFn : ℕ → Bool) (markIdx : ℕ)
    (hj : j < (mixBlockList l bitFn markIdx).length) :
    (mixBlockList l bitFn markIdx)[j] ≠ WorkSym.blank :=
  mixBlockList_nonblank bitFn markIdx _ (List.getElem_mem hj)

lemma mixBlockList_valid {l : ℕ} (hl1 : 1 ≤ l) (bitFn : ℕ → Bool) (markIdx : ℕ) :
    mixBlockList l bitFn markIdx ≠ [] ∧
      ∀ w ∈ mixBlockList l bitFn markIdx, w ≠ WorkSym.blank := by
  refine ⟨?_, mixBlockList_nonblank bitFn markIdx⟩
  intro hnil
  have := mixBlockList_length l bitFn markIdx
  rw [hnil, List.length_nil] at this
  omega

lemma mixBlockList_congr {l : ℕ} {f1 f2 : ℕ → Bool} {m1 m2 : ℕ}
    (hf : ∀ i < l, f1 i = f2 i) (hm : ∀ i < l, (i = m1 ↔ i = m2)) :
    mixBlockList l f1 m1 = mixBlockList l f2 m2 := by
  apply List.ext_getElem
  · simp [mixBlockList_length]
  · intro j hj1 hj2
    rw [mixBlockList_length] at hj1
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < l := by omega
      simp only [show i + i = 2 * i by omega]
      rw [mixBlockList_getElem_even f1 m1 hi, mixBlockList_getElem_even f2 m2 hi, hf i hi]
    · have hi : i < l := by omega
      rw [mixBlockList_getElem_odd f1 m1 hi, mixBlockList_getElem_odd f2 m2 hi]
      by_cases h1 : i = m1
      · have h2 : i = m2 := (hm i hi).mp h1
        rw [if_pos h1, if_pos h2]
      · have h2 : i ≠ m2 := fun h => h1 ((hm i hi).mpr h)
        rw [if_neg h1, if_neg h2]

lemma mixBlockList_regBlockList (l val m : ℕ) (hm : l ≤ m) :
    mixBlockList l (fun j => val.testBit (l - 1 - j)) m = regBlockList l val := by
  apply List.ext_getElem
  · simp [mixBlockList_length, regBlockList_length]
  · intro j hj1 hj2
    rw [mixBlockList_length] at hj1
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i < l := by omega
      simp only [show i + i = 2 * i by omega]
      rw [mixBlockList_getElem_even _ _ hi, regBlockList_getElem_even hi]
    · have hi : i < l := by omega
      rw [mixBlockList_getElem_odd _ _ hi, regBlockList_getElem_odd hi, if_neg (by omega)]

lemma mixBlockList_set_even {l i : ℕ} (bitFn : ℕ → Bool) (m : ℕ) (hi : i < l)
    (b : Bool) :
    (mixBlockList l bitFn m).set (2 * i) (if b then WorkSym.one else WorkSym.zero) =
      mixBlockList l (fun j => if j = i then b else bitFn j) m := by
  apply List.ext_getElem
  · simp [mixBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, mixBlockList_length] at hj1
    by_cases hji : j = 2 * i
    · subst hji
      rw [List.getElem_set_self, mixBlockList_getElem_even _ _ hi, if_pos rfl]
    · rw [List.getElem_set_ne (by omega : 2 * i ≠ j)]
      rcases Nat.even_or_odd j with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hp : p < l := by omega
        simp only [show p + p = 2 * p by omega] at hji ⊢
        rw [mixBlockList_getElem_even _ _ hp, mixBlockList_getElem_even _ _ hp,
          if_neg (by omega : p ≠ i)]
      · have hp : p < l := by omega
        rw [mixBlockList_getElem_odd _ _ hp, mixBlockList_getElem_odd _ _ hp]

lemma mixBlockList_set_mark {l i : ℕ} (bitFn : ℕ → Bool) {m : ℕ} (hm : l ≤ m)
    (hi : i < l) :
    (mixBlockList l bitFn m).set (2 * i + 1) WorkSym.one = mixBlockList l bitFn i := by
  apply List.ext_getElem
  · simp [mixBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, mixBlockList_length] at hj1
    by_cases hji : j = 2 * i + 1
    · subst hji
      rw [List.getElem_set_self, mixBlockList_getElem_odd _ _ hi, if_pos rfl]
    · rw [List.getElem_set_ne (by omega : 2 * i + 1 ≠ j)]
      rcases Nat.even_or_odd j with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hp : p < l := by omega
        simp only [show p + p = 2 * p by omega]
        rw [mixBlockList_getElem_even _ _ hp, mixBlockList_getElem_even _ _ hp]
      · have hp : p < l := by omega
        rw [mixBlockList_getElem_odd _ _ hp, mixBlockList_getElem_odd _ _ hp,
          if_neg (by omega : p ≠ m), if_neg (by omega : p ≠ i)]

lemma mixBlockList_clear_mark {l i : ℕ} (bitFn : ℕ → Bool) (hi : i < l) :
    (mixBlockList l bitFn i).set (2 * i + 1) WorkSym.zero = mixBlockList l bitFn l := by
  apply List.ext_getElem
  · simp [mixBlockList_length]
  · intro j hj1 hj2
    rw [List.length_set, mixBlockList_length] at hj1
    by_cases hji : j = 2 * i + 1
    · subst hji
      rw [List.getElem_set_self, mixBlockList_getElem_odd _ _ hi, if_neg (by omega)]
    · rw [List.getElem_set_ne (by omega : 2 * i + 1 ≠ j)]
      rcases Nat.even_or_odd j with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hp : p < l := by omega
        simp only [show p + p = 2 * p by omega]
        rw [mixBlockList_getElem_even _ _ hp, mixBlockList_getElem_even _ _ hp]
      · have hp : p < l := by omega
        rw [mixBlockList_getElem_odd _ _ hp, mixBlockList_getElem_odd _ _ hp,
          if_neg (by omega : p ≠ i), if_neg (by omega : p ≠ l)]

lemma simStep_int_keep {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s s' dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (hs : s < microStride) (hs' : s' < microStride)
    (wt : Fin (k + 1) → WorkSym) (hk1 : kh < k + 1)
    (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) (wt ⟨kh, hk1⟩) =
      ⟨wt ⟨kh, hk1⟩, md, mw, mk, .internal s'⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨opIdx * microStride + s', dh', wh', kh', wt⟩ 1 := by
  refine simStep_int (h := h) (data := data) htot xData yAssign hop hs hs' wt wt (wt ⟨kh, hk1⟩)
    md mw mk ?_ hdh hwh hkh ?_
  · rwa [dif_pos hk1]
  · rw [dif_pos hk1, Function.update_eq_self]

lemma simStep_int_same {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx s s' dh wh kh dh' wh' kh' : ℕ}
    (hop : opIdx < symProgLen) (hs : s < microStride) (hs' : s' < microStride)
    (wt : Fin (k + 1) → WorkSym) (hk1 : kh < k + 1) (w : WorkSym)
    (hw : wt ⟨kh, hk1⟩ = w) (md mw mk : TapeMove)
    (hst : microStep opIdx (symProg.getD opIdx .haltReject) s
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) w =
      ⟨w, md, mw, mk, .internal s'⟩)
    (hdh : stepHead dh (d + 1) md = some dh')
    (hwh : stepHead wh (k + 1) mw = some wh')
    (hkh : stepHead kh k mk = some kh') :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + s, dh, wh, kh, wt⟩
      ⟨opIdx * microStride + s', dh', wh', kh', wt⟩ 1 := by
  refine simStep_int (h := h) (data := data) htot xData yAssign hop hs hs' wt wt w md mw mk ?_
    hdh hwh hkh ?_
  · rwa [dif_pos hk1, hw]
  · rw [dif_pos hk1, ← hw, Function.update_eq_self]

def copyMidBlocks (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (src dst : Fin 7) (ms done md : ℕ) : List (List WorkSym) :=
  let bs := regBlock src
  let bd := regBlock dst
  let blocks := st.toBlocks l t bm lm
  let srcBlk := mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms
  let dstBlk := mixBlockList l (fun j =>
    (if j < done then st.regs src else st.regs dst).testBit (l - 1 - j)) md
  (blocks.set bs srcBlk).set bd dstBlk

lemma copyMidBlocks_length (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (src dst : Fin 7) (ms done md : ℕ) :
    (copyMidBlocks l st t bm lm src dst ms done md).length = (st.toBlocks l t bm lm).length := by
  simp [copyMidBlocks]

lemma copyMidBlocks_getElem_src {l : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    {src dst : Fin 7} (hlt : regBlock src < regBlock dst) (ms done md : ℕ)
    (hbs : regBlock src < (st.toBlocks l t bm lm).length) :
    (copyMidBlocks l st t bm lm src dst ms done md)[regBlock src]'(by
      rw [copyMidBlocks_length]; exact hbs) =
      mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms := by
  have hbs1 : regBlock src < ((st.toBlocks l t bm lm).set (regBlock src)
      (mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms)).length := by
    simpa using hbs
  have hbs2 : regBlock src < (((st.toBlocks l t bm lm).set (regBlock src)
      (mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms)).set (regBlock dst)
      (mixBlockList l (fun j =>
        (if j < done then st.regs src else st.regs dst).testBit (l - 1 - j)) md)).length := by
    simpa using hbs1
  calc (copyMidBlocks l st t bm lm src dst ms done md)[regBlock src]'(by
        rw [copyMidBlocks_length]; exact hbs)
      = (((st.toBlocks l t bm lm).set (regBlock src) _).set
          (regBlock dst) _)[regBlock src]'hbs2 := rfl
    _ = ((st.toBlocks l t bm lm).set (regBlock src) _)[regBlock src]'hbs1 :=
        List.getElem_set_ne (by omega) hbs2
    _ = mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms :=
        List.getElem_set_self hbs1

lemma copyMidBlocks_getElem_dst {l : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (src dst : Fin 7) (ms done md : ℕ)
    (hbd : regBlock dst < (st.toBlocks l t bm lm).length) :
    (copyMidBlocks l st t bm lm src dst ms done md)[regBlock dst]'(by
      rw [copyMidBlocks_length]; exact hbd) =
      mixBlockList l (fun j =>
        (if j < done then st.regs src else st.regs dst).testBit (l - 1 - j)) md := by
  have hbd2 : regBlock dst < (((st.toBlocks l t bm lm).set (regBlock src)
      (mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms)).set (regBlock dst)
      (mixBlockList l (fun j =>
        (if j < done then st.regs src else st.regs dst).testBit (l - 1 - j)) md)).length := by
    simpa using hbd
  calc (copyMidBlocks l st t bm lm src dst ms done md)[regBlock dst]'(by
        rw [copyMidBlocks_length]; exact hbd)
      = (((st.toBlocks l t bm lm).set (regBlock src) _).set
          (regBlock dst) _)[regBlock dst]'hbd2 := rfl
    _ = mixBlockList l (fun j =>
        (if j < done then st.regs src else st.regs dst).testBit (l - 1 - j)) md :=
        List.getElem_set_self hbd2

lemma copyMidBlocks_valid {l : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) (src dst : Fin 7) (ms done md : ℕ) :
    BlocksValid (copyMidBlocks l st t bm lm src dst ms done md) := by
  dsimp only [copyMidBlocks]
  apply BlocksValid_set
  · apply BlocksValid_set (SymTMState.toBlocks_valid hl1 st t bm lm)
    · exact (mixBlockList_valid hl1 _ _).1
    · exact (mixBlockList_valid hl1 _ _).2
  · exact (mixBlockList_valid hl1 _ _).1
  · exact (mixBlockList_valid hl1 _ _).2

lemma copyMidBlocks_blockStart (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    {src dst : Fin 7} (hlt : regBlock src < regBlock dst) (ms done md j : ℕ) :
    blockStart (copyMidBlocks l st t bm lm src dst ms done md) j =
      blockStart (st.toBlocks l t bm lm) j := by
  dsimp only [copyMidBlocks]
  have hlen : (st.toBlocks l t bm lm).length = if st.lib = [] then 9 else 10 :=
    toBlocks_length l st t bm lm
  have hbs_pos := regBlock_pos src
  have hbd_pos := regBlock_pos dst
  have hlen_bs : regBlock src < (st.toBlocks l t bm lm).length := by rw [hlen]; split_ifs <;> omega
  have hlen_bd : regBlock dst < (st.toBlocks l t bm lm).length := by rw [hlen]; split_ifs <;> omega
  have h1 : ∀ p, blockStart ((st.toBlocks l t bm lm).set (regBlock src)
      (mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) ms)) p =
      blockStart (st.toBlocks l t bm lm) p := by
    intro p
    apply blockStart_set_same_len _ _ hlen_bs
    rw [mixBlockList_length, toBlocks_regBlock, regBlockList_length]
  rw [blockStart_set_same_len _ _ (by simp [hlen_bd])]
  · exact h1 j
  · rw [List.getElem_set_ne (by omega), mixBlockList_length, toBlocks_regBlock, regBlockList_length]

lemma copyMidBlocks_eq_toBlocks (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (src dst : Fin 7) :
    copyMidBlocks l st t bm lm src dst l l l =
      ({ st with regs := Function.update st.regs dst (st.regs src % 2 ^ l) } :
        SymTMState).toBlocks l t bm lm := by
  dsimp only [copyMidBlocks]
  have hlen := toBlocks_length l st t bm lm
  have hbs_pos := regBlock_pos src
  have hlt_src : regBlock src < (st.toBlocks l t bm lm).length := by rw [hlen]; split_ifs <;> omega
  have hs_eq : mixBlockList l (fun j => (st.regs src).testBit (l - 1 - j)) l =
      (st.toBlocks l t bm lm)[regBlock src]'hlt_src := by
    rw [toBlocks_regBlock]; exact mixBlockList_regBlockList l (st.regs src) l le_rfl
  have hd_eq : mixBlockList l (fun j =>
      (if j < l then st.regs src else st.regs dst).testBit (l - 1 - j)) l =
      regBlockList l (st.regs src % 2 ^ l) := by
    have h1 : mixBlockList l (fun j =>
        (if j < l then st.regs src else st.regs dst).testBit (l - 1 - j)) l =
        mixBlockList l (fun j => (st.regs src % 2 ^ l).testBit (l - 1 - j)) l := by
      apply mixBlockList_congr
      · intro i hi
        rw [if_pos hi, Nat.testBit_mod_two_pow, decide_eq_true (by omega : l - 1 - i < l),
          Bool.true_and]
      · intro _ _; rfl
    rw [h1]
    exact mixBlockList_regBlockList l (st.regs src % 2 ^ l) l le_rfl
  rw [hs_eq, List.set_getElem_self, hd_eq]
  exact toBlocks_set_reg l st t bm lm dst (st.regs src % 2 ^ l)

lemma run_retChain_lt {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} {op : MicroOp} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = op)
    (off b : ℕ) (dn : SymNext) (hoff : off + 2 * b ≤ microStride)
    (hdn : symNextAbs opIdx dn < vSymTM) (hb : 0 < b)
    (hstep : ∀ s < 2 * b, ∀ ds ws wks,
      microStep opIdx op (off + s) ds ws wks = retChain off b dn s wks)
    (blocks : List (List WorkSym)) (hv : BlocksValid blocks) {a : ℕ}
    (hb_len : a + b ≤ blocks.length) (hk_len : blockStart blocks (a + b) ≤ k)
    (dh wh : ℕ) (_hdh : dh ≤ d + 1) (_hwh : wh ≤ k + 1) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let wt := symTapeOfList k (flattenBlocks blocks)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + off, dh, wh, blockStart blocks (a + b), wt⟩
      ⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩
      (2 * (blockStart blocks (a + b) - blockStart blocks a) + 2 * b + 1) := by
  intro prog wt
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hrun_m : ∀ (m : ℕ), m ≤ n' + 1 →
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + off, dh, wh, blockStart blocks (a + (n' + 1)), wt⟩
        (if m = n' + 1 then ⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩
         else ⟨opIdx * microStride + (off + 2 * m), dh, wh,
           blockStart blocks (a + (n' + 1 - m)), wt⟩)
        (2 * (blockStart blocks (a + (n' + 1)) - blockStart blocks (a + (n' + 1 - m))) +
          2 * m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.sub_zero, Nat.mul_zero, Nat.add_zero,
        Nat.sub_self]
      exact Simulates.refl _
    | succ m' ih =>
      intro hm'
      have hm_lt : m' < n' + 1 := by omega
      have hih := ih (Nat.le_of_lt hm_lt)
      simp only [Nat.ne_of_lt hm_lt, ↓reduceIte] at hih
      set idx := a + (n' + 1 - m' - 1)
      have hidx_eq : a + (n' + 1 - m') = idx + 1 := by omega
      have hbm : idx < blocks.length := by omega
      set B := blocks[idx]
      have hBv := hv B (List.getElem_mem hbm)
      have hk_idx1 : blockStart blocks (idx + 1) < k + 1 :=
        Nat.lt_succ_of_le (le_trans (blockStart_mono (by omega)) hk_len)
      have hwb_idx1 : wt ⟨blockStart blocks (idx + 1), hk_idx1⟩ = .blank :=
        symTapeOfList_flatten_blank blocks (by omega) hk_idx1
      have hpos_idx1 : 0 < blockStart blocks (idx + 1) := by
        rw [blockStart_succ hbm]; omega
      have hs0_lt : 2 * m' < 2 * (n' + 1) := by omega
      have hs0_str : off + 2 * m' < microStride := by omega
      have hst0 := hstep (2 * m') hs0_lt (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks (idx + 1) < k + 1 then
          wt ⟨blockStart blocks (idx + 1), hk1⟩ else .blank)
      rw [← hop_eq] at hst0
      unfold retChain at hst0
      rw [if_pos hs0_lt, if_pos (by omega)] at hst0
      have hkh0 : stepHead (blockStart blocks (idx + 1)) k .left =
          some (blockStart blocks idx + B.length) := by
        have hBlen : B.length = blocks[idx].length := rfl
        rw [blockStart_succ hbm]
        simp [stepHead]
        omega
      have hstep0 : Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (off + 2 * m'), dh, wh, blockStart blocks (idx + 1), wt⟩
          ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
            blockStart blocks idx + B.length, wt⟩ 1 := by
        refine simStep_eq (h := h) (data := data) htot xData yAssign hop hs0_str wt wt _ hst0
          (by
            dsimp only [symNextAbs]
            have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
            have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
            have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
              Nat.succ_mul _ _
            omega)
          rfl rfl hkh0
          (by dsimp only; rw [dif_pos hk_idx1, dif_pos hk_idx1, Function.update_eq_self])
      have hscan : ∀ j ≤ B.length,
          Simulates d k prog xData yAssign
            ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
              blockStart blocks idx + B.length, wt⟩
            ⟨opIdx * microStride + (off + (2 * m' + 1)), dh, wh,
              blockStart blocks idx + (B.length - j), wt⟩ j := by
        intro j
        induction j with
        | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
        | succ j' ihj =>
          intro hj'
          have hj_lt : j' < B.length := by omega
          have hihj := ihj (Nat.le_of_lt hj_lt)
          set p := B.length - j' - 1
          have hp_lt : p < B.length := by omega
          have hp_eq : B.length - j' = p + 1 := by omega
          have hk_p : blockStart blocks idx + 1 + p < k + 1 := by
            have hBlen : B.length = blocks[idx].length := rfl
            have := blockStart_succ hbm
            have := blockStart_mono (blocks := blocks) (by omega : idx + 1 ≤ a + (n' + 1))
            omega
          have hcell : wt ⟨blockStart blocks idx + 1 + p, hk_p⟩ = B[p] :=
            symTapeOfList_flatten_cell blocks hbm hp_lt hk_p
          have hnb : B[p] ≠ .blank := hBv.2 _ (List.getElem_mem hp_lt)
          have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
          have hs1_str : off + (2 * m' + 1) < microStride := by omega
          have hst1 := hstep (2 * m' + 1) hs1_lt (readEndmarkedTape xData d dh)
            (readEndmarkedTape yAssign k wh)
            (if hk1 : blockStart blocks idx + 1 + p < k + 1 then
              wt ⟨blockStart blocks idx + 1 + p, hk1⟩ else .blank)
          rw [← hop_eq] at hst1
          have hst1_rhs : retChain off (n' + 1) dn (2 * m' + 1)
              (if hk1 : blockStart blocks idx + 1 + p < k + 1 then
                wt ⟨blockStart blocks idx + 1 + p, hk1⟩ else .blank) =
              ⟨B[p], .stay, .stay, .left, .internal (off + (2 * m' + 1))⟩ := by
            rw [dif_pos hk_p, hcell]
            unfold retChain
            rw [if_pos hs1_lt, if_neg (by omega), if_neg hnb]
          rw [hst1_rhs] at hst1
          have hkh_p : stepHead (blockStart blocks idx + 1 + p) k .left =
              some (blockStart blocks idx + p) := by
            simp [stepHead]
          have hstepj := simStep_eq (h := h) (data := data) htot xData yAssign
            (dh := dh) (wh := wh) (kh := blockStart blocks idx + 1 + p) hop hs1_str wt wt
            ⟨B[p], .stay, .stay, .left, .internal (off + (2 * m' + 1))⟩
            hst1 (symNextAbs_internal_lt hop hs1_str) rfl rfl hkh_p
            (by dsimp only; rw [dif_pos hk_p, ← hcell, Function.update_eq_self])
          rw [hp_eq, show blockStart blocks idx + (p + 1) =
              blockStart blocks idx + 1 + p by omega] at hihj
          rw [show B.length - (j' + 1) = p by omega]
          exact hihj.trans hstepj
      have hscan_end := hscan B.length le_rfl
      simp only [Nat.sub_self, Nat.add_zero] at hscan_end
      have hk_idx : blockStart blocks idx < k + 1 :=
        Nat.lt_succ_of_le (le_trans (blockStart_mono (by omega)) hk_len)
      have hwb_idx : wt ⟨blockStart blocks idx, hk_idx⟩ = .blank :=
        symTapeOfList_flatten_blank blocks (by omega) hk_idx
      have hs1_lt : 2 * m' + 1 < 2 * (n' + 1) := by omega
      have hs1_str : off + (2 * m' + 1) < microStride := by omega
      have hst_end := hstep (2 * m' + 1) hs1_lt (readEndmarkedTape xData d dh)
        (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks idx < k + 1 then
          wt ⟨blockStart blocks idx, hk1⟩ else .blank)
      rw [← hop_eq] at hst_end
      have hst_end_rhs : retChain off (n' + 1) dn (2 * m' + 1)
          (if hk1 : blockStart blocks idx < k + 1 then
            wt ⟨blockStart blocks idx, hk1⟩ else .blank) =
          ⟨.blank, .stay, .stay, .stay,
            if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
            else .internal (off + (2 * m' + 1 + 1))⟩ := by
        rw [dif_pos hk_idx, hwb_idx]
        unfold retChain
        rw [if_pos hs1_lt, if_neg (by omega), if_pos rfl]
      rw [hst_end_rhs] at hst_end
      have hnext_lt : symNextAbs opIdx
          (if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
           else .internal (off + (2 * m' + 1 + 1))) < vSymTM := by
        split_ifs
        · exact hdn
        · dsimp only [symNextAbs]
          have h1 : opIdx + 1 ≤ symProgLen := Nat.succ_le_of_lt hop
          have h2 : (opIdx + 1) * microStride ≤ vSymTM := Nat.mul_le_mul_right _ h1
          have h3 : (opIdx + 1) * microStride = opIdx * microStride + microStride :=
            Nat.succ_mul _ _
          omega
      have hstep_end := simStep_eq (h := h) (data := data) htot xData yAssign
        (dh := dh) (wh := wh) (kh := blockStart blocks idx) hop hs1_str wt wt
        ⟨.blank, .stay, .stay, .stay,
          if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
          else .internal (off + (2 * m' + 1 + 1))⟩
        hst_end hnext_lt rfl rfl rfl
        (by dsimp only; rw [dif_pos hk_idx, ← hwb_idx, Function.update_eq_self])
      rw [hidx_eq] at hih
      have hcomb := (hih.trans hstep0).trans (hscan_end.trans hstep_end)
      have htarget :
          (⟨symNextAbs opIdx (if 2 * m' + 1 + 1 = 2 * (n' + 1) then dn
            else .internal (off + (2 * m' + 1 + 1))),
           dh, wh, blockStart blocks idx, wt⟩ : VMConfig k) =
          (if m' + 1 = n' + 1 then
            (⟨symNextAbs opIdx dn, dh, wh, blockStart blocks a, wt⟩ : VMConfig k)
           else ⟨opIdx * microStride + (off + 2 * (m' + 1)), dh, wh,
             blockStart blocks (a + (n' + 1 - (m' + 1))), wt⟩) := by
        split_ifs with h1 h2
        · have : idx = a := by omega
          rw [this]
        · omega
        · omega
        · have : a + (n' + 1 - (m' + 1)) = idx := by omega
          have hs_eq : symNextAbs opIdx (.internal (off + (2 * m' + 1 + 1))) =
              opIdx * microStride + (off + 2 * (m' + 1)) := by
            dsimp only [symNextAbs]; omega
          rw [this, hs_eq]
      rw [htarget] at hcomb
      refine hcomb.mono ?_
      have hmono := blockStart_mono (blocks := blocks) (by omega : idx + 1 ≤ a + (n' + 1))
      have hsucc2 : blockStart blocks (idx + 1) = blockStart blocks idx + B.length + 1 :=
        blockStart_succ hbm
      have hsub_eq : a + (n' + 1 - (m' + 1)) = idx := by omega
      rw [hsub_eq]
      omega
  have hfin := hrun_m (n' + 1) le_rfl
  simp only [↓reduceIte, Nat.sub_self, Nat.add_zero] at hfin
  exact hfin.mono (Nat.le_succ _)

lemma microStep_copyReg_s1 {opIdx : ℕ} {src dst : Fin 7} {s : ℕ}
    {ds ws : TapeSym} {wks : WorkSym} (hs : 2 * regBlock src ≤ s)
    (hsc1 : s < 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src)) :
    let bs := regBlock src
    let d := regBlock dst - bs
    let s1 := 2 * bs
    microStep opIdx (.copyReg src dst) s ds ws wks =
      if s = s1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = s1 + 1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = s1 + 2 then ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if s = s1 + 3 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else
        match fwdChain d (2 * d) (s - (s1 + 4)) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (s1 + 4 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal (s1 + 4 + 2 * d)⟩ := by
  dsimp only [microStep]
  rw [fwdChain_none_of_ge _ _ _ _ hs]
  dsimp only
  by_cases h0 : s = 2 * regBlock src
  · rw [if_pos h0, if_pos h0]
  rw [if_neg h0, if_neg h0]
  by_cases h1 : s = 2 * regBlock src + 1
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : s = 2 * regBlock src + 2
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : s = 2 * regBlock src + 3
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3, if_pos hsc1]

lemma microStep_copyReg_c1 {opIdx : ℕ} {src dst : Fin 7} {s : ℕ}
    {ds ws : TapeSym} {wks : WorkSym}
    (hs : 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) ≤ s)
    (hsc2 : s < 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) + 4 +
      2 * (regBlock dst - regBlock src)) :
    let bs := regBlock src
    let d := regBlock dst - bs
    let s1 := 2 * bs
    let c1 := s1 + 4 + 2 * d
    let c2 := c1 + 4 + 2 * d
    microStep opIdx (.copyReg src dst) s ds ws wks =
      if s = c1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = c1 + 1 then ⟨wks, .stay, .stay, .right, .internal (s + 1)⟩
      else if s = c1 + 2 then ⟨.one, .stay, .stay, .left, .internal (s + 1)⟩
      else if s = c1 + 3 then ⟨wks, .stay, .stay, .left, .internal (s + 1)⟩
      else retChain (c1 + 4) d (.internal c2) (s - (c1 + 4)) wks := by
  dsimp only [microStep]
  rw [fwdChain_none_of_ge _ _ _ _ (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hsc2]

lemma copyReg_preamble {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (src dst : Fin 7) (hlt : regBlock src < regBlock dst)
    (hop_eq : symProg.getD opIdx .haltReject = .copyReg src dst)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock dst + 1) ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let bs := regBlock src
    let bd := regBlock dst
    let c2 := 2 * bs + 8 + 4 * (bd - bs)
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨opIdx * microStride + c2, dh, wh, blockStart (st.toBlocks l t bm lm) bs,
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))⟩
      (6 * k + 50) := by
  intro prog bs bd c2
  set blocks := st.toBlocks l t bm lm
  set dist := bd - bs
  have hbs_pos : 1 ≤ bs ∧ bs ≤ 7 := regBlock_pos src
  have hbd_pos : 1 ≤ bd ∧ bd ≤ 7 := regBlock_pos dst
  have hv : BlocksValid blocks := SymTMState.toBlocks_valid hl1 st t bm lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen_bs : bs < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen_bd : bd < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hbs_blk : blocks[bs] = regBlockList l (st.regs src) := toBlocks_regBlock l st t bm lm src
  have hbd_blk : blocks[bd] = regBlockList l (st.regs dst) := toBlocks_regBlock l st t bm lm dst
  have hbs_succ : blockStart blocks (bs + 1) = blockStart blocks bs + 2 * l + 1 := by
    rw [blockStart_succ hlen_bs, hbs_blk, regBlockList_length]
  have hbd_succ : blockStart blocks (bd + 1) = blockStart blocks bd + 2 * l + 1 := by
    rw [blockStart_succ hlen_bd, hbd_blk, regBlockList_length]
  have hmono_bs1 : blockStart blocks (bs + 1) ≤ blockStart blocks bd :=
    blockStart_mono (by omega)
  have hmono_bd1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) :=
    blockStart_mono (by omega)
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  set s1 := 2 * bs
  set c1 := s1 + 4 + 2 * dist
  set srcFn : ℕ → Bool := fun j => (st.regs src).testBit (l - 1 - j)
  set srcBlk : ℕ → List WorkSym := fun m => mixBlockList l srcFn m
  set dstBlk0 := mixBlockList l (fun j =>
    (if j < 0 then st.regs src else st.regs dst).testBit (l - 1 - j)) 0
  have hfwd0 := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 bs (2 * bs) (by unfold microStride; omega) (by unfold microStride; omega)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by omega) (by rw [Nat.zero_add]; omega) dh wh hdh hwh
  have hfwd0' := fwdChain_zero_to_b hfwd0
  have hk1_bs0 : blockStart blocks bs < k + 1 := by omega
  have hk1_bs1 : blockStart blocks bs + 1 < k + 1 := by omega
  have hk1_bs2 : blockStart blocks bs + 2 < k + 1 := by omega
  have hst_m0 : microStep opIdx (symProg.getD opIdx .haltReject) s1
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks bs, hk1_bs0⟩) =
      ⟨symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks bs, hk1_bs0⟩,
        .stay, .stay, .right, .internal (s1 + 1)⟩ := by
    rw [hop_eq, microStep_copyReg_s1 le_rfl (by omega)]
    rw [if_pos rfl]
  have hsim_m0 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := s1) (s' := s1 + 1) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks blocks)) hk1_bs0 .stay .stay .right hst_m0
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1) (by simp [stepHead]; omega)
  have hst_m1 : microStep opIdx (symProg.getD opIdx .haltReject) (s1 + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks bs + 1, hk1_bs1⟩) =
      ⟨symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks bs + 1, hk1_bs1⟩,
        .stay, .stay, .right, .internal (s1 + 2)⟩ := by
    rw [hop_eq, microStep_copyReg_s1 (by omega) (by omega)]
    rw [if_neg (by omega), if_pos rfl]
  have hsim_m1 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := s1 + 1) (s' := s1 + 2) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks blocks)) hk1_bs1 .stay .stay .right hst_m1
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 2) (by simp [stepHead]; omega)
  have hst_m2 : microStep opIdx (symProg.getD opIdx .haltReject) (s1 + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks bs + 2 < k + 1 then
        symTapeOfList k (flattenBlocks blocks) ⟨blockStart blocks bs + 2, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal (s1 + 3)⟩ := by
    rw [hop_eq, microStep_copyReg_s1 (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hb_src_eq : blocks[bs] = srcBlk l := by
    rw [hbs_blk, ← mixBlockList_regBlockList l (st.regs src) l le_rfl]
  have hupd_src0 : (if hk1 : blockStart blocks bs + 2 < k + 1 then
      Function.update (symTapeOfList k (flattenBlocks blocks))
        ⟨blockStart blocks bs + 2, hk1⟩ .one
      else symTapeOfList k (flattenBlocks blocks)) =
      symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0))) := by
    rw [dif_pos hk1_bs2]
    exact symTapeOfList_set_block_cell blocks blocks .one (idx := bs) (j := 1) rfl hlen_bs
      hb_src_eq (by rw [mixBlockList_length]; omega)
      (mixBlockList_set_mark srcFn (i := 0) le_rfl hl1) hk1_bs2
  have hsim_m2 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := s1 + 2) (s' := s1 + 3) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks blocks))
    (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0))))
    .one .stay .stay .left hst_m2 (dh := dh) (wh := wh) rfl rfl (kh := blockStart blocks bs + 2)
    (kh' := blockStart blocks bs + 1) (by simp [stepHead]) hupd_src0
  have hst_m3 : microStep opIdx (symProg.getD opIdx .haltReject) (s1 + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
        ⟨blockStart blocks bs + 1, hk1_bs1⟩) =
      ⟨symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
        ⟨blockStart blocks bs + 1, hk1_bs1⟩, .stay, .stay, .left, .internal (s1 + 4)⟩ := by
    rw [hop_eq, microStep_copyReg_s1 (by omega) (by omega)]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hsim_m3 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := s1 + 3) (s' := s1 + 4) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))) hk1_bs1 .stay .stay .left
    hst_m3 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs) (by simp [stepHead])
  have hv_s0 : BlocksValid (blocks.set bs (srcBlk 0)) :=
    BlocksValid_set hv bs (mixBlockList_valid hl1 _ _).1 (mixBlockList_valid hl1 _ _).2
  have hbs_s0 : ∀ j, blockStart (blocks.set bs (srcBlk 0)) j = blockStart blocks j := by
    intro j
    apply blockStart_set_same_len blocks _ hlen_bs
    rw [mixBlockList_length, hbs_blk, regBlockList_length]
  have hfwd_bs_bd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (s1 + 4) dist (2 * dist) (by unfold microStride; omega)
    (by unfold microStride; omega)
    (fun s hs _ _ wks stf hf => by
      rw [microStep_copyReg_s1 (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show s1 + 4 + s - (s1 + 4) = s by omega, hf])
    (blocks.set bs (srcBlk 0)) hv_s0 (a := bs)
    (by
      simp only [List.length_set]
      dsimp only [blocks] at hlen_bd
      rw [show bs + dist = bd by omega]
      exact Nat.le_of_lt hlen_bd)
    (by
      rw [hbs_s0, show bs + dist = bd by omega]
      exact le_trans hmono_bd1 hk_bd1) dh wh hdh hwh
  have hfwd_bs_bd' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (s1 + 4), dh, wh, blockStart blocks bs,
        symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))⟩
      ⟨opIdx * microStride + c1, dh, wh, blockStart blocks bd,
        symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))⟩
      (2 * (blockStart blocks bd - blockStart blocks bs) + 2 * dist + 1) := by
    have hbd_add : bs + dist = bd := by omega
    rw [hbs_s0 bs, hbs_s0 (bs + dist), hbd_add] at hfwd_bs_bd
    dsimp only at hfwd_bs_bd
    rw [if_neg (by omega : dist ≠ 0)] at hfwd_bs_bd
    exact hfwd_bs_bd
  have hk1_bd0 : blockStart blocks bd < k + 1 := by omega
  have hk1_bd1 : blockStart blocks bd + 1 < k + 1 := by omega
  have hk1_bd2 : blockStart blocks bd + 2 < k + 1 := by omega
  have hst_d0 : microStep opIdx (symProg.getD opIdx .haltReject) c1
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
        ⟨blockStart blocks bd, hk1_bd0⟩) =
      ⟨symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0))) ⟨blockStart blocks bd, hk1_bd0⟩,
        .stay, .stay, .right, .internal (c1 + 1)⟩ := by
    rw [hop_eq, microStep_copyReg_c1 (by omega)
      (by omega)]
    rw [show 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) = c1 by rfl, if_pos rfl]
  have hsim_d0 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := c1) (s' := c1 + 1) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))) hk1_bd0 .stay .stay .right
    hst_d0 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bd + 1)
    (by simp [stepHead]; omega)
  have hst_d1 : microStep opIdx (symProg.getD opIdx .haltReject) (c1 + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
        ⟨blockStart blocks bd + 1, hk1_bd1⟩) =
      ⟨symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
        ⟨blockStart blocks bd + 1, hk1_bd1⟩, .stay, .stay, .right, .internal (c1 + 2)⟩ := by
    rw [hop_eq, microStep_copyReg_c1 (by omega)
      (by omega)]
    rw [show 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) = c1 by rfl,
      if_neg (by omega), if_pos rfl]
  have hsim_d1 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := c1 + 1) (s' := c1 + 2) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))) hk1_bd1 .stay .stay .right
    hst_d1 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bd + 2)
    (by simp [stepHead]; omega)
  have hst_d2 : microStep opIdx (symProg.getD opIdx .haltReject) (c1 + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks bd + 2 < k + 1 then
        symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))
          ⟨blockStart blocks bd + 2, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .left, .internal (c1 + 3)⟩ := by
    rw [hop_eq, microStep_copyReg_c1 (by omega)
      (by omega)]
    rw [show 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) = c1 by rfl,
      if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hb_dst_eq : (blocks.set bs (srcBlk 0))[bd]'(by simp [hlen_bd]) =
      mixBlockList l (fun j =>
        (if j < 0 then st.regs src else st.regs dst).testBit (l - 1 - j)) l := by
    rw [List.getElem_set_ne (by omega), hbd_blk, ← mixBlockList_regBlockList l (st.regs dst) l
      le_rfl]
    apply mixBlockList_congr
    · intro i _; rw [if_neg (by omega)]
    · intro _ _; rfl
  have hupd_dst0 : (if hk1 : blockStart blocks bd + 2 < k + 1 then
      Function.update (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0))))
        ⟨blockStart blocks bd + 2, hk1⟩ .one
      else symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0)))) =
      symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0)) := by
    rw [dif_pos hk1_bd2]
    exact symTapeOfList_set_block_cell blocks (blocks.set bs (srcBlk 0)) .one
      (idx := bd) (j := 1) (hbs_s0 bd) (by simp [hlen_bd]) hb_dst_eq
      (by rw [mixBlockList_length]; omega)
      (mixBlockList_set_mark _ (i := 0) le_rfl hl1) hk1_bd2
  have hsim_d2 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := c1 + 2) (s' := c1 + 3) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks (blocks.set bs (srcBlk 0))))
    (symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0)))
    .one .stay .stay .left hst_d2 (dh := dh) (wh := wh) rfl rfl (kh := blockStart blocks bd + 2)
    (kh' := blockStart blocks bd + 1) (by simp [stepHead]) hupd_dst0
  have hst_d3 : microStep opIdx (symProg.getD opIdx .haltReject) (c1 + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))
        ⟨blockStart blocks bd + 1, hk1_bd1⟩) =
      ⟨symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))
        ⟨blockStart blocks bd + 1, hk1_bd1⟩, .stay, .stay, .left, .internal (c1 + 4)⟩ := by
    rw [hop_eq, microStep_copyReg_c1 (by omega)
      (by omega)]
    rw [show 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) = c1 by rfl,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hsim_d3 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := c1 + 3) (s' := c1 + 4) (by unfold microStride; omega) (by unfold microStride; omega)
    (symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))) hk1_bd1
    .stay .stay .left hst_d3 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bd)
    (by simp [stepHead])
  have hc2_eq : c1 + 4 + 2 * dist = c2 := by dsimp only [c2, c1, s1]; omega
  have hret_bd_bs := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (c1 + 4) dist (.internal c2) (by unfold microStride; omega)
    (symNextAbs_internal_lt hop (by unfold microStride; omega)) (by omega)
    (fun s hs _ _ wks => by
      rw [microStep_copyReg_c1 (by omega)
        (by omega)]
      rw [show 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) = c1 by rfl,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show c1 + 4 + s - (c1 + 4) = s by omega, hc2_eq])
    (copyMidBlocks l st t bm lm src dst 0 0 0) (copyMidBlocks_valid hl1 st t bm lm src dst 0 0 0)
    (a := bs)
    (by
      rw [copyMidBlocks_length, show bs + dist = bd by omega]
      dsimp only [blocks] at hlen_bd; exact Nat.le_of_lt hlen_bd)
    (by
      rw [copyMidBlocks_blockStart l st t bm lm hlt, show bs + dist = bd by omega]
      exact le_trans hmono_bd1 hk_bd1) dh wh hdh hwh
  have hret_bd_bs' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (c1 + 4), dh, wh, blockStart blocks bd,
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))⟩
      ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs,
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))⟩
      (2 * (blockStart blocks bd - blockStart blocks bs) + 2 * dist + 1) := by
    have hbd_add : bs + dist = bd := by omega
    rw [copyMidBlocks_blockStart l st t bm lm hlt _ _ _ bs,
      copyMidBlocks_blockStart l st t bm lm hlt _ _ _ (bs + dist), hbd_add] at hret_bd_bs
    exact hret_bd_bs
  have hpre1 :=
    ((((hfwd0'.trans hsim_m0).trans hsim_m1).trans hsim_m2).trans hsim_m3).trans hfwd_bs_bd'
  have hpre2 :=
    (((hsim_d0.trans hsim_d1).trans hsim_d2).trans hsim_d3).trans hret_bd_bs'
  exact (hpre1.trans hpre2).mono (by omega)

lemma microStep_copyReg_c2 {opIdx : ℕ} {src dst : Fin 7} {s : ℕ}
    {ds ws : TapeSym} {wks : WorkSym}
    (hs : 2 * regBlock src + 8 + 4 * (regBlock dst - regBlock src) ≤ s) :
    let bs := regBlock src
    let bd := regBlock dst
    let d := bd - bs
    let s1 := 2 * bs
    let c1 := s1 + 4 + 2 * d
    let c2 := c1 + 4 + 2 * d
    let off := s - c2
    let c30 := c2 + 10
    let w0 := c30 + 2 * (d - 1)
    let c31 := w0 + 6
    let w1 := c31 + 2 * (d - 1)
    let adv := w1 + 6
    let doneSt := adv + 2 + 2 * d
    microStep opIdx (.copyReg src dst) s ds ws wks =
      if off = 0 then ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
      else if off = 1 then
        if wks = .one then ⟨wks, .stay, .stay, .right, .internal (c2 + 3)⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 2)⟩
      else if off = 2 then
        if wks = .one then ⟨.zero, .stay, .stay, .right, .internal (c2 + 4)⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
      else if off = 3 then
        if wks = .one then ⟨.zero, .stay, .stay, .right, .internal (c2 + 5)⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 1)⟩
      else if off = 4 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c30⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 6)⟩
      else if off = 5 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c31⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 7)⟩
      else if off = 6 then ⟨.one, .stay, .stay, .stay, .internal (c2 + 8)⟩
      else if off = 7 then ⟨.one, .stay, .stay, .stay, .internal (c2 + 9)⟩
      else if off = 8 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c30⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 8)⟩
      else if off = 9 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal c31⟩
        else ⟨wks, .stay, .stay, .right, .internal (c2 + 9)⟩
      else if s < w0 then
        match fwdChain (d - 1) (2 * (d - 1)) (s - c30) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (c30 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal w0⟩
      else if s < c31 then
        let k := s - w0
        if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
        else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w0 + 2)⟩
        else if k = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w0 + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
        else if k = 3 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 4)⟩
        else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 5)⟩
        else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
        else ⟨wks, .stay, .stay, .right, .internal adv⟩
      else if s < w1 then
        match fwdChain (d - 1) (2 * (d - 1)) (s - c31) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (c31 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal w1⟩
      else if s < adv then
        let k := s - w1
        if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
        else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w1 + 2)⟩
        else if k = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w1 + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
        else if k = 3 then ⟨.one, .stay, .stay, .right, .internal (w1 + 4)⟩
        else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w1 + 5)⟩
        else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
        else ⟨wks, .stay, .stay, .right, .internal adv⟩
      else if s = adv then ⟨.one, .stay, .stay, .left, .internal (adv + 1)⟩
      else if s = adv + 1 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (adv + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (adv + 1)⟩
      else if s < doneSt then
        retChain (adv + 2) d (.internal c2) (s - (adv + 2)) wks
      else
        retChain doneSt (bd + 1) (.jumpOp (opIdx + 1)) (s - doneSt) wks := by
  dsimp only [microStep]
  rw [fwdChain_none_of_ge _ _ _ _ (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma microStep_copyReg_c30 {opIdx : ℕ} {src dst : Fin 7} {s : ℕ}
    {ds ws : TapeSym} {wks : WorkSym}
    (hs : 2 * regBlock src + 8 + 4 * (regBlock dst - regBlock src) + 10 ≤ s) :
    let bs := regBlock src
    let bd := regBlock dst
    let d := bd - bs
    let s1 := 2 * bs
    let c1 := s1 + 4 + 2 * d
    let c2 := c1 + 4 + 2 * d
    let c30 := c2 + 10
    let w0 := c30 + 2 * (d - 1)
    let c31 := w0 + 6
    let w1 := c31 + 2 * (d - 1)
    let adv := w1 + 6
    let doneSt := adv + 2 + 2 * d
    microStep opIdx (.copyReg src dst) s ds ws wks =
      if s < w0 then
        match fwdChain (d - 1) (2 * (d - 1)) (s - c30) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (c30 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal w0⟩
      else if s < c31 then
        let k := s - w0
        if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
        else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w0 + 2)⟩
        else if k = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w0 + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (w0 + 1)⟩
        else if k = 3 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 4)⟩
        else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w0 + 5)⟩
        else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
        else ⟨wks, .stay, .stay, .right, .internal adv⟩
      else if s < w1 then
        match fwdChain (d - 1) (2 * (d - 1)) (s - c31) wks with
        | some st => ⟨st.writeWork, st.moveData, st.moveWit, st.moveWork,
            match st.next with | .internal x => .internal (c31 + x) | o => o⟩
        | none => ⟨wks, .stay, .stay, .stay, .internal w1⟩
      else if s < adv then
        let k := s - w1
        if k = 0 then ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
        else if k = 1 then ⟨wks, .stay, .stay, .right, .internal (w1 + 2)⟩
        else if k = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (w1 + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (w1 + 1)⟩
        else if k = 3 then ⟨.one, .stay, .stay, .right, .internal (w1 + 4)⟩
        else if k = 4 then ⟨.zero, .stay, .stay, .right, .internal (w1 + 5)⟩
        else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
        else ⟨wks, .stay, .stay, .right, .internal adv⟩
      else if s = adv then ⟨.one, .stay, .stay, .left, .internal (adv + 1)⟩
      else if s = adv + 1 then
        if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal (adv + 2)⟩
        else ⟨wks, .stay, .stay, .left, .internal (adv + 1)⟩
      else if s < doneSt then
        retChain (adv + 2) d (.internal c2) (s - (adv + 2)) wks
      else
        retChain doneSt (bd + 1) (.jumpOp (opIdx + 1)) (s - doneSt) wks := by
  rw [microStep_copyReg_c2 (by omega)]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma copyReg_srcStep {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (src dst : Fin 7) (hlt : regBlock src < regBlock dst)
    (hop_eq : symProg.getD opIdx .haltReject = .copyReg src dst)
    {l dh : ℕ} (_hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (_hdh : dh ≤ d + 1) {wh : ℕ} (_hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock dst + 1) ≤ k)
    {m : ℕ} (hm : m < l) (bit : Bool) (hbit : (st.regs src).testBit (l - 1 - m) = bit) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let bs := regBlock src
    let bd := regBlock dst
    let dist := bd - bs
    let c2 := 2 * bs + 8 + 4 * dist
    let c30 := c2 + 10
    let w0 := c30 + 2 * (dist - 1)
    let c31 := w0 + 6
    let blocks := st.toBlocks l t bm lm
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs,
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst m m m))⟩
      ⟨opIdx * microStride + (if bit then c31 else c30), dh, wh, blockStart blocks (bs + 1),
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) m m))⟩
      (4 * k + 35) := by
  intro prog bs bd dist c2 c30 w0 c31 blocks
  have hbs_pos := regBlock_pos src
  have hbd_pos := regBlock_pos dst
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen_bs : bs < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen_bd : bd < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hbs_blk : blocks[bs] = regBlockList l (st.regs src) := toBlocks_regBlock l st t bm lm src
  have hbs_succ : blockStart blocks (bs + 1) = blockStart blocks bs + 2 * l + 1 := by
    rw [blockStart_succ hlen_bs, hbs_blk, regBlockList_length]
  have hmono_bs1 : blockStart blocks (bs + 1) ≤ blockStart blocks bd :=
    blockStart_mono (by omega)
  have hmono_bd1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) :=
    blockStart_mono (by omega)
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  have hbd_succ : blockStart blocks (bd + 1) = blockStart blocks bd + 2 * l + 1 := by
    rw [blockStart_succ hlen_bd, toBlocks_regBlock, regBlockList_length]
  have hc31_lt : c31 < microStride := by unfold microStride; omega
  have hmc2_s : 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) + 4 +
      2 * (regBlock dst - regBlock src) = c2 := by
    dsimp only [c2, dist, bs, bd]; omega
  have hc2_lo : 2 * regBlock src + 8 + 4 * (regBlock dst - regBlock src) ≤ c2 := by
    dsimp only [c2, dist, bs, bd]; omega
  set srcFn : ℕ → Bool := fun j => (st.regs src).testBit (l - 1 - j)
  set wt_m := symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst m m m))
  have hk1_s0 : blockStart blocks bs < k + 1 := by omega
  have hst_c2_0 : microStep opIdx (symProg.getD opIdx .haltReject) c2
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_m ⟨blockStart blocks bs, hk1_s0⟩) =
      ⟨wt_m ⟨blockStart blocks bs, hk1_s0⟩, .stay, .stay, .right, .internal (c2 + 1)⟩ := by
    rw [hop_eq, microStep_copyReg_c2 hc2_lo]
    dsimp only; rw [hmc2_s, Nat.sub_self, if_pos rfl]
  have hsim_c2_0 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := c2) (s' := c2 + 1) (by omega) (by omega) wt_m hk1_s0 .stay .stay .right hst_c2_0
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1) (by simp [stepHead]; omega)
  have hscan_src : ∀ i ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (c2 + 1), dh, wh, blockStart blocks bs + 1, wt_m⟩
        ⟨opIdx * microStride + (c2 + 1), dh, wh, blockStart blocks bs + 1 + 2 * i, wt_m⟩
        (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ihi =>
      intro hi'
      have hi_lt : i' < m := by omega
      have hih := ihi (Nat.le_of_lt hi_lt)
      have hk1_e : blockStart blocks bs + 1 + 2 * i' < k + 1 := by omega
      have hk1_o : blockStart blocks bs + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_e : wt_m ⟨blockStart blocks bs + 1 + 2 * i', hk1_e⟩ =
          if srcFn i' then .one else .zero := by
        dsimp only [wt_m]
        rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst m m m)
          (copyMidBlocks_blockStart l st t bm lm hlt m m m bs)
          (by rw [copyMidBlocks_length]; exact hlen_bs)
          (copyMidBlocks_getElem_src st t bm lm hlt m m m hlen_bs)
          (by rw [mixBlockList_length]; omega) hk1_e,
          mixBlockList_getElem_even srcFn m (by omega)]
      have hcell_o : wt_m ⟨blockStart blocks bs + 1 + (2 * i' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt_m]
        rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst m m m)
          (copyMidBlocks_blockStart l st t bm lm hlt m m m bs)
          (by rw [copyMidBlocks_length]; exact hlen_bs)
          (copyMidBlocks_getElem_src st t bm lm hlt m m m hlen_bs)
          (by rw [mixBlockList_length]; omega) hk1_o,
          mixBlockList_getElem_odd srcFn m (by omega), if_neg (by omega)]
      have hst_e : microStep opIdx (symProg.getD opIdx .haltReject) (c2 + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_m ⟨blockStart blocks bs + 1 + 2 * i', hk1_e⟩) =
          ⟨wt_m ⟨blockStart blocks bs + 1 + 2 * i', hk1_e⟩, .stay, .stay, .right,
            .internal (if srcFn i' then c2 + 3 else c2 + 2)⟩ := by
        rw [hop_eq, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        rw [hcell_e]; cases srcFn i' <;> simp
      have hsim_e := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := c2 + 1) (s' := if srcFn i' then c2 + 3 else c2 + 2)
        (by omega) (by split_ifs <;> omega) wt_m hk1_e .stay .stay .right hst_e
        (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1 + (2 * i' + 1))
        (by simp [stepHead]; omega)
      have hst_o : microStep opIdx (symProg.getD opIdx .haltReject)
          (if srcFn i' then c2 + 3 else c2 + 2)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal (c2 + 1)⟩ := by
        rw [hop_eq]
        cases hsf : srcFn i'
        · rw [if_neg (by decide),
            microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
          dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; simp
        · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
          dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
          simp only [Nat.reduceEqDiff, ↓reduceIte]; simp
      have hsim_o := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := if srcFn i' then c2 + 3 else c2 + 2) (s' := c2 + 1)
        (by split_ifs <;> omega) (by omega) wt_m hk1_o .zero hcell_o .stay .stay .right hst_o
        (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1 + 2 * (i' + 1))
        (by simp [stepHead]; omega)
      exact (hih.trans hsim_e).trans hsim_o
  have hscan_m := hscan_src m le_rfl
  have hk1_me : blockStart blocks bs + 1 + 2 * m < k + 1 := by omega
  have hk1_mo : blockStart blocks bs + 1 + (2 * m + 1) < k + 1 := by omega
  have hcell_me : wt_m ⟨blockStart blocks bs + 1 + 2 * m, hk1_me⟩ =
      if bit then .one else .zero := by
    dsimp only [wt_m]
    rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst m m m)
      (copyMidBlocks_blockStart l st t bm lm hlt m m m bs)
      (by rw [copyMidBlocks_length]; exact hlen_bs)
      (copyMidBlocks_getElem_src st t bm lm hlt m m m hlen_bs)
      (by rw [mixBlockList_length]; omega) hk1_me,
      mixBlockList_getElem_even srcFn m hm]
    simp [srcFn, hbit]
  have hcell_mo : wt_m ⟨blockStart blocks bs + 1 + (2 * m + 1), hk1_mo⟩ = .one := by
    dsimp only [wt_m]
    rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst m m m)
      (copyMidBlocks_blockStart l st t bm lm hlt m m m bs)
      (by rw [copyMidBlocks_length]; exact hlen_bs)
      (copyMidBlocks_getElem_src st t bm lm hlt m m m hlen_bs)
      (by rw [mixBlockList_length]; omega) hk1_mo,
      mixBlockList_getElem_odd srcFn m hm, if_pos rfl]
  have hst_me : microStep opIdx (symProg.getD opIdx .haltReject) (c2 + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_m ⟨blockStart blocks bs + 1 + 2 * m, hk1_me⟩) =
      ⟨wt_m ⟨blockStart blocks bs + 1 + 2 * m, hk1_me⟩, .stay, .stay, .right,
        .internal (if bit then c2 + 3 else c2 + 2)⟩ := by
    rw [hop_eq, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
    dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [hcell_me]; cases bit <;> simp
  have hsim_me := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := c2 + 1) (s' := if bit then c2 + 3 else c2 + 2)
    (by omega) (by split_ifs <;> omega) wt_m hk1_me .stay .stay .right hst_me
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1 + (2 * m + 1))
    (by simp [stepHead]; omega)
  have hst_mo : microStep opIdx (symProg.getD opIdx .haltReject)
      (if bit then c2 + 3 else c2 + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks bs + 1 + (2 * m + 1) < k + 1 then
        wt_m ⟨blockStart blocks bs + 1 + (2 * m + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal (if bit then c2 + 5 else c2 + 4)⟩ := by
    rw [hop_eq]
    cases bit
    · rw [if_neg (by decide), microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
      dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
      simp only [Nat.reduceEqDiff, ↓reduceIte, dif_pos hk1_mo, hcell_mo]
      simp
    · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
      dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
      simp only [Nat.reduceEqDiff, ↓reduceIte, dif_pos hk1_mo, hcell_mo]
  set wt_lmm := symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst l m m))
  set wt_m1mm := symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) m m))
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  have hlen_bs1 : bs + 1 < blocks.length := by dsimp only [bs, bd] at *; omega
  have hupd_clr_src : (if hk1 : blockStart blocks bs + 1 + (2 * m + 1) < k + 1 then
      Function.update wt_m ⟨blockStart blocks bs + 1 + (2 * m + 1), hk1⟩ .zero else wt_m) =
      wt_lmm := by
    rw [dif_pos hk1_mo]
    have hset := symTapeOfList_set_block_cell blocks (copyMidBlocks l st t bm lm src dst m m m)
      .zero (idx := bs) (j := 2 * m + 1)
      (copyMidBlocks_blockStart l st t bm lm hlt m m m bs)
      (by rw [copyMidBlocks_length]; exact hlen_bs)
      (copyMidBlocks_getElem_src st t bm lm hlt m m m hlen_bs)
      (by rw [mixBlockList_length]; omega) (mixBlockList_clear_mark srcFn hm) hk1_mo
    rw [hset]
    congr 2
    dsimp only [copyMidBlocks]
    have hcomm := list_set_comm (blocks.set bs (mixBlockList l srcFn m)) (by omega : bs ≠ bd)
      (mixBlockList l srcFn l)
      (mixBlockList l (fun j => (if j < m then st.regs src else st.regs dst).testBit (l - 1 - j))
        m)
    dsimp only [blocks, bs, bd, srcFn] at hcomm ⊢
    rw [← hcomm, List.set_set]
  have hsim_mo := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := if bit then c2 + 3 else c2 + 2) (s' := if bit then c2 + 5 else c2 + 4)
    (by split_ifs <;> omega) (by split_ifs <;> omega) wt_m wt_lmm
    .zero .stay .stay .right hst_mo (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks bs + 1 + (2 * m + 1))
    (kh' := blockStart blocks bs + 1 + 2 * (m + 1)) (by simp [stepHead]; omega) hupd_clr_src
  have hpre_src := ((hsim_c2_0.trans hscan_m).trans hsim_me).trans hsim_mo
  by_cases hm1 : m + 1 < l
  · have hk1_nx : blockStart blocks bs + 1 + 2 * (m + 1) < k + 1 := by omega
    have hk1_nxo : blockStart blocks bs + 1 + (2 * (m + 1) + 1) < k + 1 := by omega
    have hcell_nx : wt_lmm ⟨blockStart blocks bs + 1 + 2 * (m + 1), hk1_nx⟩ ≠ .blank := by
      dsimp only [wt_lmm]
      rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst l m m)
        (copyMidBlocks_blockStart l st t bm lm hlt l m m bs)
        (by rw [copyMidBlocks_length]; exact hlen_bs)
        (copyMidBlocks_getElem_src st t bm lm hlt l m m hlen_bs)
        (by rw [mixBlockList_length]; omega) hk1_nx]
      exact mixBlockList_getElem_nonblank srcFn l (by rw [mixBlockList_length]; omega)
    have hst_45 : microStep opIdx (symProg.getD opIdx .haltReject)
        (if bit then c2 + 5 else c2 + 4)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (wt_lmm ⟨blockStart blocks bs + 1 + 2 * (m + 1), hk1_nx⟩) =
        ⟨wt_lmm ⟨blockStart blocks bs + 1 + 2 * (m + 1), hk1_nx⟩, .stay, .stay, .right,
          .internal (if bit then c2 + 7 else c2 + 6)⟩ := by
      rw [hop_eq]
      cases bit
      · rw [if_neg (by decide), microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_neg hcell_nx]; simp
      · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_neg hcell_nx]
    have hsim_45 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
      (s := if bit then c2 + 5 else c2 + 4) (s' := if bit then c2 + 7 else c2 + 6)
      (by split_ifs <;> omega) (by split_ifs <;> omega) wt_lmm hk1_nx .stay .stay .right hst_45
      (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bs + 1 + (2 * (m + 1) + 1))
      (by simp [stepHead]; omega)
    have hst_67 : microStep opIdx (symProg.getD opIdx .haltReject)
        (if bit then c2 + 7 else c2 + 6)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks bs + 1 + (2 * (m + 1) + 1) < k + 1 then
          wt_lmm ⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1), hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .stay, .internal (if bit then c2 + 9 else c2 + 8)⟩ := by
      rw [hop_eq]
      cases bit
      · rw [if_neg (by decide), microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        simp
      · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hupd_set_src : (if hk1 : blockStart blocks bs + 1 + (2 * (m + 1) + 1) < k + 1 then
        Function.update wt_lmm ⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1), hk1⟩ .one
        else wt_lmm) = wt_m1mm := by
      rw [dif_pos hk1_nxo]
      have hset := symTapeOfList_set_block_cell blocks
        (copyMidBlocks l st t bm lm src dst l m m) .one (idx := bs) (j := 2 * (m + 1) + 1)
        (copyMidBlocks_blockStart l st t bm lm hlt l m m bs)
        (by rw [copyMidBlocks_length]; exact hlen_bs)
        (copyMidBlocks_getElem_src st t bm lm hlt l m m hlen_bs)
        (by rw [mixBlockList_length]; omega) (mixBlockList_set_mark srcFn le_rfl hm1) hk1_nxo
      rw [hset]
      congr 2
      dsimp only [copyMidBlocks]
      have hcomm := list_set_comm (blocks.set bs (mixBlockList l srcFn l)) (by omega : bs ≠ bd)
        (mixBlockList l srcFn (m + 1))
        (mixBlockList l (fun j => (if j < m then st.regs src else st.regs dst).testBit (l - 1 - j))
          m)
      dsimp only [blocks, bs, bd, srcFn] at hcomm ⊢
      rw [← hcomm, List.set_set]
    have hsim_67 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := if bit then c2 + 7 else c2 + 6) (s' := if bit then c2 + 9 else c2 + 8)
      (by split_ifs <;> omega) (by split_ifs <;> omega) wt_lmm wt_m1mm
      .one .stay .stay .stay hst_67 (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks bs + 1 + (2 * (m + 1) + 1))
      (kh' := blockStart blocks bs + 1 + (2 * (m + 1) + 1)) rfl hupd_set_src
    have hscan_end : ∀ u ≤ 2 * l - (2 * (m + 1) + 1),
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (if bit then c2 + 9 else c2 + 8), dh, wh,
            blockStart blocks bs + 1 + (2 * (m + 1) + 1), wt_m1mm⟩
          ⟨opIdx * microStride + (if bit then c2 + 9 else c2 + 8), dh, wh,
            blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u, wt_m1mm⟩ u := by
      intro u
      induction u with
      | zero => intro _; exact Simulates.refl _
      | succ u' ihu =>
        intro hu'
        have hu_lt : u' < 2 * l - (2 * (m + 1) + 1) := by omega
        have hih := ihu (Nat.le_of_lt hu_lt)
        have hk1_u : blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u' < k + 1 := by omega
        have hcell_u : wt_m1mm ⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u', hk1_u⟩ ≠
            .blank := by
          have hfin_u :
              (⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u', hk1_u⟩ : Fin (k + 1)) =
              ⟨blockStart blocks bs + 1 + ((2 * (m + 1) + 1) + u'), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [wt_m1mm]
          rw [hfin_u, symTapeOfList_block_cell blocks
            (copyMidBlocks l st t bm lm src dst (m + 1) m m)
            (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) m m bs)
            (by rw [copyMidBlocks_length]; exact hlen_bs)
            (copyMidBlocks_getElem_src st t bm lm hlt (m + 1) m m hlen_bs)
            (by rw [mixBlockList_length]; omega) (by omega)]
          exact mixBlockList_getElem_nonblank srcFn (m + 1) (by rw [mixBlockList_length]; omega)
        have hst_u : microStep opIdx (symProg.getD opIdx .haltReject)
            (if bit then c2 + 9 else c2 + 8)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (wt_m1mm ⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u', hk1_u⟩) =
            ⟨wt_m1mm ⟨blockStart blocks bs + 1 + (2 * (m + 1) + 1) + u', hk1_u⟩,
              .stay, .stay, .right, .internal (if bit then c2 + 9 else c2 + 8)⟩ := by
          rw [hop_eq]
          cases bit
          · rw [if_neg (by decide),
              microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
            dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_neg hcell_u]
          · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
            dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
            simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [if_neg hcell_u]
        have hsim_u := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
          (s := if bit then c2 + 9 else c2 + 8) (s' := if bit then c2 + 9 else c2 + 8)
          (by split_ifs <;> omega) (by split_ifs <;> omega) wt_m1mm hk1_u
          .stay .stay .right hst_u (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks bs + 1 + (2 * (m + 1) + 1) + (u' + 1))
          (by simp [stepHead]; omega)
        exact hih.trans hsim_u
    have hscan_end' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if bit then c2 + 9 else c2 + 8), dh, wh,
          blockStart blocks bs + 1 + (2 * (m + 1) + 1), wt_m1mm⟩
        ⟨opIdx * microStride + (if bit then c2 + 9 else c2 + 8), dh, wh,
          blockStart blocks (bs + 1), wt_m1mm⟩
        (2 * l - (2 * (m + 1) + 1)) := by
      rw [hbs_succ, show blockStart blocks bs + 2 * l + 1 =
        blockStart blocks bs + 1 + (2 * (m + 1) + 1) + (2 * l - (2 * (m + 1) + 1)) by omega]
      exact hscan_end _ le_rfl
    have hk1_bs1_b : blockStart blocks (bs + 1) < k + 1 := by omega
    have hwb_bs1 : wt_m1mm ⟨blockStart blocks (bs + 1), hk1_bs1_b⟩ = .blank := by
      have hfin_b : (⟨blockStart blocks (bs + 1), hk1_bs1_b⟩ : Fin (k + 1)) =
          ⟨blockStart (copyMidBlocks l st t bm lm src dst (m + 1) m m) (bs + 1), by
            rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bs1_b⟩ :=
        Fin.ext (by dsimp only; rw [copyMidBlocks_blockStart l st t bm lm hlt])
      rw [hfin_b]
      exact symTapeOfList_flatten_blank (copyMidBlocks l st t bm lm src dst (m + 1) m m)
        (by rw [copyMidBlocks_length]; dsimp only [blocks] at hlen_bs1; exact Nat.le_of_lt hlen_bs1)
        (by rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bs1_b)
    have hst_89_ex : microStep opIdx (symProg.getD opIdx .haltReject)
        (if bit then c2 + 9 else c2 + 8)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal (if bit then c31 else c30)⟩ := by
      rw [hop_eq]
      cases bit
      · rw [if_neg (by decide), microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        dsimp only [c30]; rfl
      · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        dsimp only [c31, w0, c30, dist, bs, bd]
    have hsim_89_ex := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := if bit then c2 + 9 else c2 + 8) (s' := if bit then c31 else c30)
      (by split_ifs <;> omega) (by split_ifs <;> omega) wt_m1mm hk1_bs1_b .blank hwb_bs1
      .stay .stay .stay hst_89_ex (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks (bs + 1))
      rfl
    have h2l : 2 * l + 1 ≤ k := by
      have h1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) := blockStart_mono (by omega)
      omega
    exact ((((hpre_src.trans hsim_45).trans hsim_67).trans hscan_end').trans hsim_89_ex).mono
      (by omega)
  · have hml : m + 1 = l := by omega
    have hk1_bs1_b : blockStart blocks (bs + 1) < k + 1 := by omega
    have hhead_eq : blockStart blocks bs + 1 + 2 * (m + 1) = blockStart blocks (bs + 1) := by
      omega
    have hwt_eq : wt_lmm = wt_m1mm := by dsimp only [wt_lmm, wt_m1mm]; rw [hml]
    have hwb_bs1 : wt_m1mm ⟨blockStart blocks (bs + 1), hk1_bs1_b⟩ = .blank := by
      have hfin_b : (⟨blockStart blocks (bs + 1), hk1_bs1_b⟩ : Fin (k + 1)) =
          ⟨blockStart (copyMidBlocks l st t bm lm src dst (m + 1) m m) (bs + 1), by
            rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bs1_b⟩ :=
        Fin.ext (by dsimp only; rw [copyMidBlocks_blockStart l st t bm lm hlt])
      rw [hfin_b]
      exact symTapeOfList_flatten_blank (copyMidBlocks l st t bm lm src dst (m + 1) m m)
        (by rw [copyMidBlocks_length]; dsimp only [blocks] at hlen_bs1; exact Nat.le_of_lt hlen_bs1)
        (by rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bs1_b)
    have hst_45 : microStep opIdx (symProg.getD opIdx .haltReject)
        (if bit then c2 + 5 else c2 + 4)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal (if bit then c31 else c30)⟩ := by
      rw [hop_eq]
      cases bit
      · rw [if_neg (by decide), microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        dsimp only [c30]; rfl
      · rw [if_pos rfl, microStep_copyReg_c2 (Nat.le_trans hc2_lo (Nat.le_add_right _ _))]
        dsimp only; rw [hmc2_s, Nat.add_sub_cancel_left]
        simp only [Nat.reduceEqDiff, ↓reduceIte]
        dsimp only [c31, w0, c30, dist, bs, bd]
    have hsim_45 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := if bit then c2 + 5 else c2 + 4) (s' := if bit then c31 else c30)
      (by split_ifs <;> omega) (by split_ifs <;> omega) wt_m1mm hk1_bs1_b .blank hwb_bs1
      .stay .stay .stay hst_45 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks (bs + 1))
      rfl
    rw [hhead_eq, hwt_eq] at hpre_src
    have h2l : 2 * l + 1 ≤ k := by
      have h1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) := blockStart_mono (by omega)
      omega
    exact (hpre_src.trans hsim_45).mono (by omega)

lemma copyReg_dstStep_adv {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (src dst : Fin 7) (hlt : regBlock src < regBlock dst)
    (hop_eq : symProg.getD opIdx .haltReject = .copyReg src dst)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock dst + 1) ≤ k)
    {m : ℕ} (hm1 : m + 1 < l) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let bs := regBlock src
    let bd := regBlock dst
    let dist := bd - bs
    let c2 := 2 * bs + 8 + 4 * dist
    let c30 := c2 + 10
    let w0 := c30 + 2 * (dist - 1)
    let c31 := w0 + 6
    let w1 := c31 + 2 * (dist - 1)
    let adv := w1 + 6
    let blocks := st.toBlocks l t bm lm
    let wt_next := symTapeOfList k
      (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (adv + 1), dh, wh, blockStart blocks bd + 1 + 2 * (m + 1),
        wt_next⟩
      ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs, wt_next⟩ (4 * k + 35) := by
  intro prog bs bd dist c2 c30 w0 c31 w1 adv blocks wt_next
  have hbs_pos := regBlock_pos src
  have hbd_pos := regBlock_pos dst
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen_bs : bs < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen_bd : bd < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hbd_succ : blockStart blocks (bd + 1) = blockStart blocks bd + 2 * l + 1 := by
    rw [blockStart_succ hlen_bd, toBlocks_regBlock, regBlockList_length]
  have hmono_bd1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) :=
    blockStart_mono (by omega)
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  have hadv_lt : adv + 2 + 2 * dist < microStride := by unfold microStride; omega
  have hmc2 : 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) + 4 +
      2 * (regBlock dst - regBlock src) = c2 := by
    dsimp only [c2, dist, bs, bd]; omega
  have hscan_left : ∀ u ≤ 2 * (m + 1) + 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (adv + 1), dh, wh, blockStart blocks bd + 1 + 2 * (m + 1),
          wt_next⟩
        ⟨opIdx * microStride + (adv + 1), dh, wh,
          blockStart blocks bd + (2 * (m + 1) + 1 - u), wt_next⟩ u := by
    intro u
    induction u with
    | zero =>
      intro _
      have h0 : blockStart blocks bd + (2 * (m + 1) + 1 - 0) =
          blockStart blocks bd + 1 + 2 * (m + 1) := by omega
      rw [h0]; exact Simulates.refl _
    | succ u' ihu =>
      intro hu'
      have hu_lt : u' < 2 * (m + 1) + 1 := by omega
      have hih := ihu (Nat.le_of_lt hu_lt)
      set j := 2 * (m + 1) - u'
      have hk1_u : blockStart blocks bd + (2 * (m + 1) + 1 - u') < k + 1 := by omega
      have hcell_u : wt_next ⟨blockStart blocks bd + (2 * (m + 1) + 1 - u'), hk1_u⟩ ≠
          .blank := by
        have hfin_u :
            (⟨blockStart blocks bd + (2 * (m + 1) + 1 - u'), hk1_u⟩ : Fin (k + 1)) =
            ⟨blockStart blocks bd + 1 + j, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [wt_next]
        rw [hfin_u, symTapeOfList_block_cell blocks
          (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1))
          (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) (m + 1) (m + 1) bd)
          (by rw [copyMidBlocks_length]; exact hlen_bd)
          (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) (m + 1) (m + 1) hlen_bd)
          (by rw [mixBlockList_length]; omega) (by omega)]
        exact mixBlockList_getElem_nonblank _ (m + 1) _
      have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (adv + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_next ⟨blockStart blocks bd + (2 * (m + 1) + 1 - u'), hk1_u⟩) =
          ⟨wt_next ⟨blockStart blocks bd + (2 * (m + 1) + 1 - u'), hk1_u⟩,
            .stay, .stay, .left, .internal (adv + 1)⟩ := by
        rw [hop_eq, microStep_copyReg_c30
          (by dsimp only [adv, w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
        dsimp only; rw [hmc2]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos rfl, if_neg hcell_u]
      have hsim_u := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := adv + 1) (s' := adv + 1) (by omega) (by omega) wt_next hk1_u
        .stay .stay .left hst_u (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks bd + (2 * (m + 1) + 1 - (u' + 1)))
        (by simp [stepHead]; omega)
      exact hih.trans hsim_u
  have hscan_l' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (adv + 1), dh, wh, blockStart blocks bd + 1 + 2 * (m + 1),
        wt_next⟩
      ⟨opIdx * microStride + (adv + 1), dh, wh, blockStart blocks bd, wt_next⟩
      (2 * (m + 1) + 1) := by
    simpa only [Nat.sub_self, Nat.add_zero] using hscan_left (2 * (m + 1) + 1) le_rfl
  have hk1_d0 : blockStart blocks bd < k + 1 := by omega
  have hwb_d0 : wt_next ⟨blockStart blocks bd, hk1_d0⟩ = .blank := by
    have hfin_b : (⟨blockStart blocks bd, hk1_d0⟩ : Fin (k + 1)) =
        ⟨blockStart (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)) bd, by
          rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_d0⟩ :=
      Fin.ext (by dsimp only; rw [copyMidBlocks_blockStart l st t bm lm hlt])
    dsimp only [wt_next]
    rw [hfin_b]
    exact symTapeOfList_flatten_blank
      (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1))
      (by rw [copyMidBlocks_length]; dsimp only [blocks] at hlen_bd; omega)
      (by rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_d0)
  have hst_adv1 : microStep opIdx (symProg.getD opIdx .haltReject) (adv + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .stay, .internal (adv + 2)⟩ := by
    rw [hop_eq, microStep_copyReg_c30
      (by dsimp only [adv, w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
    dsimp only; rw [hmc2]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, if_pos rfl]
  have hsim_adv1 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := adv + 1) (s' := adv + 2) (by omega) (by omega) wt_next hk1_d0 .blank hwb_d0
    .stay .stay .stay hst_adv1 (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bd) rfl
  have hret_bd_len : bs + dist ≤
      (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)).length := by
    rw [copyMidBlocks_length, show bs + dist = bd by omega]
    dsimp only [blocks] at hlen_bd; exact Nat.le_of_lt hlen_bd
  have hret_bd_k :
      blockStart (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)) (bs + dist) ≤
        k := by
    rw [copyMidBlocks_blockStart l st t bm lm hlt, show bs + dist = bd by omega]
    exact le_trans hmono_bd1 hk_bd1
  have hret_back := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (adv + 2) dist (.internal c2) (by omega)
    (symNextAbs_internal_lt hop (by omega)) (by omega)
    (fun s hs _ _ wks => by
      have hlt_ret : adv + 2 + s < adv + 2 + 2 * dist := Nat.add_lt_add_left hs (adv + 2)
      rw [microStep_copyReg_c30
        (by dsimp only [adv, w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
      dsimp only; rw [hmc2]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos hlt_ret,
        show adv + 2 + s - (adv + 2) = s by omega])
    (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1))
    (copyMidBlocks_valid hl1 st t bm lm src dst (m + 1) (m + 1) (m + 1)) (a := bs)
    hret_bd_len hret_bd_k dh wh hdh hwh
  have hret_back' : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (adv + 2), dh, wh, blockStart blocks bd, wt_next⟩
      ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs, wt_next⟩
      (2 * (blockStart blocks bd - blockStart blocks bs) + 2 * dist + 1) := by
    have hbd_add : bs + dist = bd := by omega
    rw [copyMidBlocks_blockStart l st t bm lm hlt _ _ _ bs,
      copyMidBlocks_blockStart l st t bm lm hlt _ _ _ (bs + dist), hbd_add] at hret_back
    exact hret_back
  have h2l : 2 * l + 1 ≤ k := by
    have hbd1 : blockStart blocks bs ≤ blockStart blocks (bd + 1) := blockStart_mono (by omega)
    have hbd2 : blockStart blocks (bs + 1) ≤ blockStart blocks (bd + 1) :=
      blockStart_mono (by omega)
    omega
  exact ((hscan_l'.trans hsim_adv1).trans hret_back').mono (by omega)

lemma copyReg_dstStep {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (src dst : Fin 7) (hlt : regBlock src < regBlock dst)
    (hop_eq : symProg.getD opIdx .haltReject = .copyReg src dst)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock dst + 1) ≤ k)
    {m : ℕ} (hm : m < l) (bit : Bool) (hbit : (st.regs src).testBit (l - 1 - m) = bit) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let bs := regBlock src
    let bd := regBlock dst
    let dist := bd - bs
    let c2 := 2 * bs + 8 + 4 * dist
    let c30 := c2 + 10
    let w0 := c30 + 2 * (dist - 1)
    let c31 := w0 + 6
    let blocks := st.toBlocks l t bm lm
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if bit then c31 else c30), dh, wh, blockStart blocks (bs + 1),
        symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) m m))⟩
      (if m + 1 < l then
        ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs,
          symTapeOfList k (flattenBlocks
            (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)))⟩
      else
        ⟨(opIdx + 1) * microStride, dh, wh, 0,
          symTapeOfList k (flattenBlocks
            (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)))⟩)
      (10 * k + 80) := by
  intro prog bs bd dist c2 c30 w0 c31 blocks
  have hbs_pos := regBlock_pos src
  have hbd_pos := regBlock_pos dst
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen_bs : bs < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen_bd : bd < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen_bd1 : bd + 1 ≤ blocks.length := by omega
  have hbs_succ : blockStart blocks (bs + 1) = blockStart blocks bs + 2 * l + 1 := by
    rw [blockStart_succ hlen_bs, toBlocks_regBlock, regBlockList_length]
  have hbd_succ : blockStart blocks (bd + 1) = blockStart blocks bd + 2 * l + 1 := by
    rw [blockStart_succ hlen_bd, toBlocks_regBlock, regBlockList_length]
  have hmono_bs1 : blockStart blocks (bs + 1) ≤ blockStart blocks bd :=
    blockStart_mono (by omega)
  have hmono_bd1 : blockStart blocks bd ≤ blockStart blocks (bd + 1) :=
    blockStart_mono (by omega)
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  set w1 := c31 + 2 * (dist - 1)
  set adv := w1 + 6
  set doneSt := adv + 2 + 2 * dist
  have hds_lt : doneSt + 2 * (bd + 1) < microStride := by unfold microStride; omega
  set wt_m1mm := symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) m m))
  set wBase := if bit then w1 else w0
  have hmc2 : 2 * regBlock src + 4 + 2 * (regBlock dst - regBlock src) + 4 +
      2 * (regBlock dst - regBlock src) = c2 := by
    dsimp only [c2, dist, bs, bd]; omega
  have hwBase_bound : wBase + 6 ≤ adv := by dsimp only [wBase]; split_ifs <;> omega
  have hk_bd1 : blockStart blocks (bd + 1) ≤ k := hk_len
  have hbd_add : bs + 1 + (dist - 1) = bd := by dsimp only [dist, bs, bd] at *; omega
  have hc3_to_w : Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if bit then c31 else c30), dh, wh,
        blockStart blocks (bs + 1), wt_m1mm⟩
      ⟨opIdx * microStride + wBase, dh, wh, blockStart blocks bd, wt_m1mm⟩ (2 * k + 25) := by
    by_cases hd1 : dist = 1
    · have hbd_eq : bs + 1 = bd := by omega
      have hw_eq : (if bit then c31 else c30) = wBase := by
        dsimp only [wBase, w0, w1]; rw [hd1]
      rw [← hbd_eq, hw_eq]
      exact (Simulates.refl _).mono (by omega)
    · have hfw_d := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
        hop hop_eq (if bit then c31 else c30) (dist - 1) (2 * (dist - 1))
        (by split_ifs <;> omega) (by split_ifs <;> omega)
        (fun s hs _ _ wks stf hf => by
          cases bit
          · rw [if_neg (by decide), microStep_copyReg_c30
              (by dsimp only [c30, c2, dist, bs, bd]; omega)]
            dsimp only; rw [hmc2]
            rw [if_pos (by omega), show c30 + s - c30 = s by omega, hf]
          · rw [if_pos rfl, microStep_copyReg_c30
              (by dsimp only [c31, w0, c30, c2, dist, bs, bd]; omega)]
            dsimp only; rw [hmc2]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
              show c31 + s - c31 = s by omega, hf])
        (copyMidBlocks l st t bm lm src dst (m + 1) m m)
        (copyMidBlocks_valid hl1 st t bm lm src dst (m + 1) m m) (a := bs + 1)
        (by
          rw [copyMidBlocks_length, hbd_add]
          dsimp only [blocks] at hlen_bd; exact Nat.le_of_lt hlen_bd)
        (by
          rw [copyMidBlocks_blockStart l st t bm lm hlt, hbd_add]
          exact le_trans hmono_bd1 hk_bd1)
        dh wh hdh hwh
      have htgt_eq : (if dist - 1 = 0 then (if bit then c31 else c30)
          else (if bit then c31 else c30) + 2 * (dist - 1)) = wBase := by
        dsimp only [wBase, w0, w1]; split_ifs <;> omega
      rw [copyMidBlocks_blockStart l st t bm lm hlt _ _ _ (bs + 1),
        copyMidBlocks_blockStart l st t bm lm hlt _ _ _ (bs + 1 + (dist - 1)),
        hbd_add] at hfw_d
      dsimp only at hfw_d
      rw [htgt_eq] at hfw_d
      have hbd_add' : bs + 1 + (dist - 1) = bd := hbd_add
      have hle1 : blockStart (st.toBlocks l t bm lm) bd ≤ k := le_trans hmono_bd1 hk_bd1
      have hle2 : blockStart (st.toBlocks l t bm lm) (bs + 1) ≤
          blockStart (st.toBlocks l t bm lm) bd := hmono_bs1
      exact hfw_d.mono (by omega)
  have hk1_d0 : blockStart blocks bd < k + 1 := by omega
  have hw_step0 : ∀ (off : ℕ) (hoff : off < 6), ∀ wks,
      microStep opIdx (symProg.getD opIdx .haltReject) (wBase + off)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) wks =
        if off = 0 then ⟨wks, .stay, .stay, .right, .internal (wBase + 1)⟩
        else if off = 1 then ⟨wks, .stay, .stay, .right, .internal (wBase + 2)⟩
        else if off = 2 then
          if wks = .one then ⟨wks, .stay, .stay, .left, .internal (wBase + 3)⟩
          else ⟨wks, .stay, .stay, .right, .internal (wBase + 1)⟩
        else if off = 3 then
          ⟨if bit then .one else .zero, .stay, .stay, .right, .internal (wBase + 4)⟩
        else if off = 4 then ⟨.zero, .stay, .stay, .right, .internal (wBase + 5)⟩
        else if wks = .blank then ⟨wks, .stay, .stay, .stay, .internal doneSt⟩
        else ⟨wks, .stay, .stay, .right, .internal adv⟩ := by
    intro koff hkoff wks
    rw [hop_eq]
    cases hbt : bit
    · have hw0 : wBase = w0 := by simp [wBase, hbt]
      rw [hw0, microStep_copyReg_c30 (by dsimp only [w0, c30, c2, dist, bs, bd]; omega)]
      dsimp only; rw [hmc2]
      rw [if_neg (by omega), if_pos (by omega), show w0 + koff - w0 = koff by omega]
      dsimp only [w0, c30, c31, w1, adv, doneSt, dist, bs, bd]
      simp
    · have hw1 : wBase = w1 := by simp [wBase, hbt]
      rw [hw1, microStep_copyReg_c30
        (by dsimp only [w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
      dsimp only; rw [hmc2]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show w1 + koff - w1 = koff by omega]
      dsimp only [w0, c30, c31, w1, adv, doneSt, dist, bs, bd]
      simp
  have hst_w0 : microStep opIdx (symProg.getD opIdx .haltReject) wBase
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_m1mm ⟨blockStart blocks bd, hk1_d0⟩) =
      ⟨wt_m1mm ⟨blockStart blocks bd, hk1_d0⟩, .stay, .stay, .right, .internal (wBase + 1)⟩ := by
    have hs := hw_step0 0 (by omega)
    rw [Nat.add_zero] at hs
    rw [hop_eq] at hs ⊢
    rw [hs]; simp
  have hsim_w0 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := wBase) (s' := wBase + 1) (by omega) (by omega) wt_m1mm hk1_d0 .stay .stay .right hst_w0
    (dh := dh) (wh := wh) rfl rfl (kh' := blockStart blocks bd + 1) (by simp [stepHead]; omega)
  have hscan_dst : ∀ i ≤ m,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (wBase + 1), dh, wh, blockStart blocks bd + 1, wt_m1mm⟩
        ⟨opIdx * microStride + (wBase + 1), dh, wh, blockStart blocks bd + 1 + 2 * i, wt_m1mm⟩
        (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ihi =>
      intro hi'
      have hi_lt : i' < m := by omega
      have hih := ihi (Nat.le_of_lt hi_lt)
      have hk1_e : blockStart blocks bd + 1 + 2 * i' < k + 1 := by omega
      have hk1_o : blockStart blocks bd + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_o : wt_m1mm ⟨blockStart blocks bd + 1 + (2 * i' + 1), hk1_o⟩ = .zero := by
        dsimp only [wt_m1mm]
        rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst (m + 1) m m)
          (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) m m bd)
          (by rw [copyMidBlocks_length]; exact hlen_bd)
          (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) m m hlen_bd)
          (by rw [mixBlockList_length]; omega) hk1_o,
          mixBlockList_getElem_odd _ m (by omega), if_neg (by omega)]
      have hst_e : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_m1mm ⟨blockStart blocks bd + 1 + 2 * i', hk1_e⟩) =
          ⟨wt_m1mm ⟨blockStart blocks bd + 1 + 2 * i', hk1_e⟩, .stay, .stay, .right,
            .internal (wBase + 2)⟩ := by
        have hs := hw_step0 1 (by omega)
        rw [hop_eq] at hs ⊢
        rw [hs]; simp
      have hsim_e := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := wBase + 1) (s' := wBase + 2) (by omega) (by omega) wt_m1mm hk1_e
        .stay .stay .right hst_e (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks bd + 1 + (2 * i' + 1)) (by simp [stepHead]; omega)
      have hst_o : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 2)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal (wBase + 1)⟩ := by
        have hs := hw_step0 2 (by omega)
        rw [hop_eq] at hs ⊢
        rw [hs]; simp
      have hsim_o := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := wBase + 2) (s' := wBase + 1) (by omega) (by omega) wt_m1mm hk1_o .zero hcell_o
        .stay .stay .right hst_o (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks bd + 1 + 2 * (i' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim_e).trans hsim_o
  have hscan_dm := hscan_dst m le_rfl
  have hk1_dme : blockStart blocks bd + 1 + 2 * m < k + 1 := by omega
  have hk1_dmo : blockStart blocks bd + 1 + (2 * m + 1) < k + 1 := by omega
  have hcell_dmo : wt_m1mm ⟨blockStart blocks bd + 1 + (2 * m + 1), hk1_dmo⟩ = .one := by
    dsimp only [wt_m1mm]
    rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst (m + 1) m m)
      (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) m m bd)
      (by rw [copyMidBlocks_length]; exact hlen_bd)
      (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) m m hlen_bd)
      (by rw [mixBlockList_length]; omega) hk1_dmo,
      mixBlockList_getElem_odd _ m hm, if_pos rfl]
  have hst_w1 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_m1mm ⟨blockStart blocks bd + 1 + 2 * m, hk1_dme⟩) =
      ⟨wt_m1mm ⟨blockStart blocks bd + 1 + 2 * m, hk1_dme⟩,
        .stay, .stay, .right, .internal (wBase + 2)⟩ := by
    have hs := hw_step0 1 (by omega)
    rw [hop_eq] at hs ⊢
    rw [hs]; simp
  have hsim_w1 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := wBase + 1) (s' := wBase + 2) (by omega) (by omega) wt_m1mm hk1_dme
    .stay .stay .right hst_w1 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks bd + 1 + (2 * m + 1)) (by simp [stepHead]; omega)
  have hst_w2 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .one =
      ⟨.one, .stay, .stay, .left, .internal (wBase + 3)⟩ := by
    have hs := hw_step0 2 (by omega)
    rw [hop_eq] at hs ⊢
    rw [hs]; simp
  have hsim_w2 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := wBase + 2) (s' := wBase + 3) (by omega) (by omega) wt_m1mm hk1_dmo .one hcell_dmo
    .stay .stay .left hst_w2 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks bd + 1 + 2 * m) (by simp [stepHead])
  set wt_m1m1m := symTapeOfList k
    (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) m))
  set wt_m1m1l := symTapeOfList k
    (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) l))
  have hdst_congr : mixBlockList l
      (fun j => if j = m then bit else
        (if j < m then st.regs src else st.regs dst).testBit (l - 1 - j)) m =
      mixBlockList l (fun j =>
        (if j < m + 1 then st.regs src else st.regs dst).testBit (l - 1 - j)) m := by
    apply mixBlockList_congr
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; simp [hbit]
      · by_cases hltj : j < m <;> simp [hjm, hltj, show (j < m + 1) ↔ j < m by omega]
    · intro _ _; rfl
  have hst_w3 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks bd + 1 + 2 * m < k + 1 then
        wt_m1mm ⟨blockStart blocks bd + 1 + 2 * m, hk1⟩ else .blank) =
      ⟨if bit then .one else .zero, .stay, .stay, .right, .internal (wBase + 4)⟩ := by
    have hs := hw_step0 3 (by omega)
    rw [hop_eq] at hs ⊢
    rw [hs]; simp
  have hupd_w3 : (if hk1 : blockStart blocks bd + 1 + 2 * m < k + 1 then
      Function.update wt_m1mm ⟨blockStart blocks bd + 1 + 2 * m, hk1⟩
        (if bit then .one else .zero) else wt_m1mm) = wt_m1m1m := by
    rw [dif_pos hk1_dme]
    have hset := symTapeOfList_set_block_cell blocks
      (copyMidBlocks l st t bm lm src dst (m + 1) m m) (if bit then .one else .zero)
      (idx := bd) (j := 2 * m)
      (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) m m bd)
      (by rw [copyMidBlocks_length]; exact hlen_bd)
      (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) m m hlen_bd)
      (by rw [mixBlockList_length]; omega)
      ((mixBlockList_set_even _ m hm bit).trans hdst_congr) hk1_dme
    dsimp only [wt_m1mm, wt_m1m1m]
    rw [hset]
    congr 2
    simp only [copyMidBlocks, bd, List.set_set]
  have hsim_w3 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := wBase + 3) (s' := wBase + 4) (by omega) (by omega) wt_m1mm wt_m1m1m
    (if bit then .one else .zero) .stay .stay .right hst_w3 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks bd + 1 + 2 * m) (kh' := blockStart blocks bd + 1 + (2 * m + 1))
    (by simp [stepHead]; omega) hupd_w3
  have hst_w4 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 4)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks bd + 1 + (2 * m + 1) < k + 1 then
        wt_m1m1m ⟨blockStart blocks bd + 1 + (2 * m + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .right, .internal (wBase + 5)⟩ := by
    have hs := hw_step0 4 (by omega)
    rw [hop_eq] at hs ⊢
    rw [hs]; simp
  have hupd_w4 : (if hk1 : blockStart blocks bd + 1 + (2 * m + 1) < k + 1 then
      Function.update wt_m1m1m ⟨blockStart blocks bd + 1 + (2 * m + 1), hk1⟩ .zero
      else wt_m1m1m) = wt_m1m1l := by
    rw [dif_pos hk1_dmo]
    have hset := symTapeOfList_set_block_cell blocks
      (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) m) .zero (idx := bd) (j := 2 * m + 1)
      (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) (m + 1) m bd)
      (by rw [copyMidBlocks_length]; exact hlen_bd)
      (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) (m + 1) m hlen_bd)
      (by rw [mixBlockList_length]; omega) (mixBlockList_clear_mark _ hm) hk1_dmo
    dsimp only [wt_m1m1m, wt_m1m1l]
    rw [hset]
    congr 2
    simp only [copyMidBlocks, bd, List.set_set]
  have hsim_w4 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := wBase + 4) (s' := wBase + 5) (by omega) (by omega) wt_m1m1m wt_m1m1l
    .zero .stay .stay .right hst_w4 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks bd + 1 + (2 * m + 1))
    (kh' := blockStart blocks bd + 1 + 2 * (m + 1)) (by simp [stepHead]; omega) hupd_w4
  have hcw := hc3_to_w
  have hstep_dst1 := hcw.trans (hsim_w0.trans hscan_dm)
  have hstep_dst2 := ((hsim_w1.trans hsim_w2).trans hsim_w3).trans hsim_w4
  have hpre_w5 := hstep_dst1.trans hstep_dst2
  by_cases hm1 : m + 1 < l
  · have hk1_dnx : blockStart blocks bd + 1 + 2 * (m + 1) < k + 1 := by omega
    have hk1_dnxo : blockStart blocks bd + 1 + (2 * (m + 1) + 1) < k + 1 := by omega
    have hcell_dnx : wt_m1m1l ⟨blockStart blocks bd + 1 + 2 * (m + 1), hk1_dnx⟩ ≠ .blank := by
      dsimp only [wt_m1m1l]
      rw [symTapeOfList_block_cell blocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) l)
        (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) (m + 1) l bd)
        (by rw [copyMidBlocks_length]; exact hlen_bd)
        (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) (m + 1) l hlen_bd)
        (by rw [mixBlockList_length]; omega) hk1_dnx]
      exact mixBlockList_getElem_nonblank _ l _
    have hst_w5 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 5)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (wt_m1m1l ⟨blockStart blocks bd + 1 + 2 * (m + 1), hk1_dnx⟩) =
        ⟨wt_m1m1l ⟨blockStart blocks bd + 1 + 2 * (m + 1), hk1_dnx⟩,
          .stay, .stay, .right, .internal adv⟩ := by
      have hs := hw_step0 5 (by omega)
      rw [hop_eq] at hs ⊢
      rw [hs]; simp [hcell_dnx]
    have hsim_w5 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
      (s := wBase + 5) (s' := adv) (by omega) (by omega) wt_m1m1l hk1_dnx
      .stay .stay .right hst_w5 (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks bd + 1 + (2 * (m + 1) + 1)) (by simp [stepHead]; omega)
    have hst_adv0 : microStep opIdx (symProg.getD opIdx .haltReject) adv
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks bd + 1 + (2 * (m + 1) + 1) < k + 1 then
          wt_m1m1l ⟨blockStart blocks bd + 1 + (2 * (m + 1) + 1), hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .left, .internal (adv + 1)⟩ := by
      rw [hop_eq, microStep_copyReg_c30
        (by dsimp only [adv, w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
      dsimp only; rw [hmc2]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl]
    set wt_next := symTapeOfList k
      (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)))
    have hupd_adv0 : (if hk1 : blockStart blocks bd + 1 + (2 * (m + 1) + 1) < k + 1 then
        Function.update wt_m1m1l ⟨blockStart blocks bd + 1 + (2 * (m + 1) + 1), hk1⟩ .one
        else wt_m1m1l) = wt_next := by
      rw [dif_pos hk1_dnxo]
      have hset := symTapeOfList_set_block_cell blocks
        (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) l) .one
        (idx := bd) (j := 2 * (m + 1) + 1)
        (copyMidBlocks_blockStart l st t bm lm hlt (m + 1) (m + 1) l bd)
        (by rw [copyMidBlocks_length]; exact hlen_bd)
        (copyMidBlocks_getElem_dst st t bm lm src dst (m + 1) (m + 1) l hlen_bd)
        (by rw [mixBlockList_length]; omega) (mixBlockList_set_mark _ le_rfl hm1) hk1_dnxo
      dsimp only [wt_m1m1l, wt_next]
      rw [hset]
      congr 2
      simp only [copyMidBlocks, bd, List.set_set]
    have hsim_adv0 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := adv) (s' := adv + 1) (by omega) (by omega) wt_m1m1l wt_next
      .one .stay .stay .left hst_adv0 (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks bd + 1 + (2 * (m + 1) + 1))
      (kh' := blockStart blocks bd + 1 + 2 * (m + 1)) (by simp [stepHead]) hupd_adv0
    have hadv := copyReg_dstStep_adv (h := h) (data := data) htot xData yAssign hop
      src dst hlt hop_eq hl1 st t bm lm hdh hwh hk_len hm1
    rw [if_pos hm1]
    have h2l : 2 * l ≤ k := by omega
    exact (((hpre_w5.trans hsim_w5).trans hsim_adv0).trans hadv).mono (by omega)
  · have hml : m + 1 = l := by omega
    have hk1_bd1 : blockStart blocks (bd + 1) < k + 1 := by omega
    have hhead_eq : blockStart blocks bd + 1 + 2 * (m + 1) = blockStart blocks (bd + 1) := by
      omega
    have hmid_eq : copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) l =
        copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1) := by rw [hml]
    set wt_next := symTapeOfList k
      (flattenBlocks (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)))
    have hwt_eq : wt_m1m1l = wt_next := by dsimp only [wt_m1m1l, wt_next]; rw [hmid_eq]
    have hwb_bd1 : wt_next ⟨blockStart blocks (bd + 1), hk1_bd1⟩ = .blank := by
      have hfin_b : (⟨blockStart blocks (bd + 1), hk1_bd1⟩ : Fin (k + 1)) =
          ⟨blockStart (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1)) (bd + 1), by
            rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bd1⟩ :=
        Fin.ext (by dsimp only; rw [copyMidBlocks_blockStart l st t bm lm hlt])
      dsimp only [wt_next]
      rw [hfin_b]
      exact symTapeOfList_flatten_blank
        (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1))
        (by rw [copyMidBlocks_length]; exact hlen_bd1)
        (by rw [copyMidBlocks_blockStart l st t bm lm hlt]; exact hk1_bd1)
    have hst_w5 : microStep opIdx (symProg.getD opIdx .haltReject) (wBase + 5)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal doneSt⟩ := by
      have hs := hw_step0 5 (by omega)
      rw [hop_eq] at hs ⊢
      rw [hs]; simp
    have hsim_w5 : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (wBase + 5), dh, wh, blockStart blocks bd + 1 + 2 * (m + 1),
          wt_m1m1l⟩
        ⟨opIdx * microStride + doneSt, dh, wh, blockStart blocks (bd + 1), wt_next⟩ 1 := by
      rw [hhead_eq, hwt_eq]
      exact simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := wBase + 5) (s' := doneSt) (by omega) (by omega) wt_next hk1_bd1 .blank hwb_bd1
        .stay .stay .stay hst_w5 (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks (bd + 1)) rfl
    have hret_done := run_retChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq doneSt (bd + 1) (.jumpOp (opIdx + 1)) (by omega) (symNextAbs_jumpOp_lt hop1)
      (fun s hs _ _ wks => by
        rw [microStep_copyReg_c30
          (by dsimp only [doneSt, adv, w1, c31, w0, c30, c2, dist, bs, bd]; omega)]
        dsimp only; rw [hmc2]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show doneSt + s - doneSt = s by omega])
      (copyMidBlocks l st t bm lm src dst (m + 1) (m + 1) (m + 1))
      (copyMidBlocks_valid hl1 st t bm lm src dst (m + 1) (m + 1) (m + 1)) (a := 0)
      (by rw [copyMidBlocks_length, Nat.zero_add]; exact hlen_bd1)
      (by rw [copyMidBlocks_blockStart l st t bm lm hlt, Nat.zero_add]; exact hk_len) dh wh
    have hret_done' := retChain_b_to_zero hret_done
    rw [copyMidBlocks_blockStart l st t bm lm hlt] at hret_done'
    rw [if_neg hm1]
    have hle_bd : blockStart (st.toBlocks l t bm lm) bd ≤ k := le_trans hmono_bd1 hk_bd1
    have hbd1_le : blockStart (st.toBlocks l t bm lm) (bd + 1) ≤ k := hk_len
    have h2l : 2 * l ≤ k := by omega
    exact ((hpre_w5.trans hsim_w5).trans hret_done').mono (by omega)

lemma run_copyReg {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (src dst : Fin 7) (hlt : regBlock src < regBlock dst)
    (hop_eq : symProg.getD opIdx .haltReject = .copyReg src dst)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) (regBlock dst + 1) ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState :=
      { st with regs := Function.update st.regs dst (st.regs src % 2 ^ l) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (6 * k + 50 + l * (14 * k + 115)) := by
  intro prog st'
  set blocks := st.toBlocks l t bm lm
  set bs := regBlock src
  set bd := regBlock dst
  set c2 := 2 * bs + 8 + 4 * (bd - bs)
  have hpre := copyReg_preamble (h := h) (data := data) htot xData yAssign hop src dst
    hlt hop_eq hl1 st t bm lm hdh hwh hk_len
  have hloop : ∀ m ≤ l - 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs,
          symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst 0 0 0))⟩
        ⟨opIdx * microStride + c2, dh, wh, blockStart blocks bs,
          symTapeOfList k (flattenBlocks (copyMidBlocks l st t bm lm src dst m m m))⟩
        (m * (14 * k + 115)) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.zero_mul]; exact Simulates.refl _
    | succ m' ihm =>
      intro hm'
      have hm'_lt : m' < l := by omega
      have hm'1_lt : m' + 1 < l := by omega
      have h0 := ihm (by omega)
      have hmid := copyReg_srcStep (h := h) (data := data) htot xData yAssign hop
        src dst hlt hop_eq hl1 st t bm lm hdh hwh hk_len hm'_lt
        ((st.regs src).testBit (l - 1 - m')) rfl
      have hd := copyReg_dstStep (h := h) (data := data) htot xData yAssign hop hop1
        src dst hlt hop_eq hl1 st t bm lm hdh hwh hk_len hm'_lt
        ((st.regs src).testBit (l - 1 - m')) rfl
      simp only [show m' + 1 < l ↔ True from iff_true_intro hm'1_lt, ↓reduceIte] at hd
      have hstep := (h0.trans hmid).trans hd
      have heq : m' * (14 * k + 115) + (4 * k + 35) + (10 * k + 80) =
          (m' + 1) * (14 * k + 115) := by
        rw [Nat.succ_mul m' (14 * k + 115)]; omega
      rw [heq] at hstep
      exact hstep
  have hl' := hloop (l - 1) le_rfl
  have hl1_lt : l - 1 < l := by omega
  have hl_succ : l - 1 + 1 = l := by omega
  have hmid := copyReg_srcStep (h := h) (data := data) htot xData yAssign hop
    src dst hlt hop_eq hl1 st t bm lm hdh hwh hk_len hl1_lt
    ((st.regs src).testBit (l - 1 - (l - 1))) rfl
  have hlast := copyReg_dstStep (h := h) (data := data) htot xData yAssign hop hop1
    src dst hlt hop_eq hl1 st t bm lm hdh hwh hk_len hl1_lt
    ((st.regs src).testBit (l - 1 - (l - 1))) rfl
  have hfin_end :
      copyMidBlocks l st t bm lm src dst (l - 1 + 1) (l - 1 + 1) (l - 1 + 1) =
        st'.toBlocks l t bm lm := by
    rw [hl_succ, copyMidBlocks_eq_toBlocks]
  have h_nlt : (l - 1 + 1 < l) ↔ False := iff_false_intro (by omega)
  simp only [h_nlt, ↓reduceIte, hfin_end] at hlast
  have htot_sim := ((hpre.trans hl').trans hmid).trans hlast
  have hmul : (l - 1) * (14 * k + 115) + (4 * k + 35) + (10 * k + 80) =
      l * (14 * k + 115) := by
    have h1 : (l - 1 + 1) * (14 * k + 115) = (l - 1) * (14 * k + 115) + (14 * k + 115) :=
      Nat.succ_mul _ _
    rw [hl_succ] at h1
    omega
  exact htot_sim.mono (by omega)

/-! ### Part 4D.3: `addR3ToR0` Simulation (`r0 := (r0 + r3) % 2 ^ l`) -/

def carryBool (a b : ℕ) : ℕ → Bool
  | 0 => false
  | m + 1 =>
    let ca := a.testBit m
    let cb := b.testBit m
    let cc := carryBool a b m
    (ca && cb) || (cc && (ca ^^ cb))

lemma mod_pow_succ_eq (x m : ℕ) :
    x % 2 ^ (m + 1) = x % 2 ^ m + (if x.testBit m then 2 ^ m else 0) := by
  have h1 : x.testBit m = ((x / 2 ^ m) % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : x % 2 ^ (m + 1) = 2 ^ m * ((x / 2 ^ m) % 2) + x % 2 ^ m := by
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ _ _
    have hdiv := Nat.div_add_mod (x / 2 ^ m) 2
    have hmod := Nat.div_add_mod x (2 ^ m)
    have hx : x =
        2 ^ (m + 1) * (x / 2 ^ m / 2) + (2 ^ m * ((x / 2 ^ m) % 2) + x % 2 ^ m) := by
      calc x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := hmod.symm
        _ = 2 ^ m * (2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by rw [hdiv]
        _ = 2 ^ (m + 1) * (x / 2 ^ m / 2) + (2 ^ m * ((x / 2 ^ m) % 2) + x % 2 ^ m) := by
          rw [hp]; ring
    have hlt : 2 ^ m * ((x / 2 ^ m) % 2) + x % 2 ^ m < 2 ^ (m + 1) := by
      have hm1 : (x / 2 ^ m) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
      have hm2 : x % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      have hmul : 2 ^ m * ((x / 2 ^ m) % 2) ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ hm1
      rw [hp]; omega
    conv_lhs => rw [hx]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with hm | hm <;> simp [hm, Nat.add_comm]

lemma carryBool_spec (a b m : ℕ) :
    carryBool a b m = decide (2 ^ m ≤ a % 2 ^ m + b % 2 ^ m) := by
  induction m with
  | zero => simp [carryBool, Nat.mod_one]
  | succ m' ih =>
    have ha_lt : a % 2 ^ m' < 2 ^ m' := Nat.mod_lt _ (Nat.two_pow_pos m')
    have hb_lt : b % 2 ^ m' < 2 ^ m' := Nat.mod_lt _ (Nat.two_pow_pos m')
    have hp : 2 ^ (m' + 1) = 2 ^ m' * 2 := Nat.pow_succ _ _
    rw [carryBool, ih, mod_pow_succ_eq a m', mod_pow_succ_eq b m']
    cases a.testBit m' <;> cases b.testBit m' <;>
      by_cases hr : 2 ^ m' ≤ a % 2 ^ m' + b % 2 ^ m' <;>
      simp [hr, hp] <;> omega

lemma add_bit_testBit (a b m : ℕ) :
    (a + b).testBit m = ((a.testBit m ^^ b.testBit m) ^^ carryBool a b m) := by
  have htb : ∀ x, x.testBit m = ((x / 2 ^ m) % 2 == 1) := by
    intro x; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have ha_lt : a % 2 ^ m < 2 ^ m := Nat.mod_lt _ hp
  have hb_lt : b % 2 ^ m < 2 ^ m := Nat.mod_lt _ hp
  have hab : a + b = (a / 2 ^ m + b / 2 ^ m) * 2 ^ m + (a % 2 ^ m + b % 2 ^ m) := by
    have h1 := Nat.div_add_mod a (2 ^ m)
    have h2 := Nat.div_add_mod b (2 ^ m)
    rw [Nat.add_mul, Nat.mul_comm (a / 2 ^ m), Nat.mul_comm (b / 2 ^ m)]
    omega
  have hdiv : (a + b) / 2 ^ m =
      a / 2 ^ m + b / 2 ^ m + (a % 2 ^ m + b % 2 ^ m) / 2 ^ m := by
    rw [hab, Nat.add_comm ((a / 2 ^ m + b / 2 ^ m) * 2 ^ m), Nat.add_mul_div_right _ _ hp,
      Nat.add_comm]
  have hrc : (a % 2 ^ m + b % 2 ^ m) / 2 ^ m = if carryBool a b m then 1 else 0 := by
    rw [carryBool_spec]
    by_cases hr : 2 ^ m ≤ a % 2 ^ m + b % 2 ^ m
    · rw [if_pos (decide_eq_true hr)]
      have hsub : a % 2 ^ m + b % 2 ^ m = (a % 2 ^ m + b % 2 ^ m - 2 ^ m) + 1 * 2 ^ m := by omega
      rw [hsub, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega)]
    · rw [if_neg (by simp [hr]), Nat.div_eq_of_lt (by omega)]
  rw [htb (a + b), hdiv, hrc, htb a, htb b]
  have hmod : (a / 2 ^ m + b / 2 ^ m + (if carryBool a b m then 1 else 0)) % 2 =
      ((a / 2 ^ m) % 2 + (b / 2 ^ m) % 2 + (if carryBool a b m then 1 else 0)) % 2 := by
    omega
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ m) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ m) with hb | hb <;>
    cases carryBool a b m <;> simp [ha, hb]

def addMidBlocks (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (markR3 done markR0 : ℕ) : List (List WorkSym) :=
  ((st.toBlocks l t bm lm).set 3
    (mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3)).set 7
    (mixBlockList l (fun j =>
      (if l - 1 - j < done then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j))
      markR0)

lemma addMidBlocks_length (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (markR3 done markR0 : ℕ) :
    (addMidBlocks l st t bm lm markR3 done markR0).length = (st.toBlocks l t bm lm).length := by
  simp [addMidBlocks]

lemma addMidBlocks_getElem_r3 {l : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (markR3 done markR0 : ℕ) (h3 : 3 < (st.toBlocks l t bm lm).length) :
    (addMidBlocks l st t bm lm markR3 done markR0)[3]'(by
      rw [addMidBlocks_length]; exact h3) =
      mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3 := by
  have h3_1 : 3 < ((st.toBlocks l t bm lm).set 3
      (mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3)).length := by
    simpa using h3
  have h3_2 : 3 < (((st.toBlocks l t bm lm).set 3
      (mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3)).set 7
      (mixBlockList l (fun j =>
        (if l - 1 - j < done then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j))
        markR0)).length := by
    simpa using h3_1
  calc (addMidBlocks l st t bm lm markR3 done markR0)[3]'(by
        rw [addMidBlocks_length]; exact h3)
      = (((st.toBlocks l t bm lm).set 3 _).set 7 _)[3]'h3_2 := rfl
    _ = ((st.toBlocks l t bm lm).set 3 _)[3]'h3_1 := List.getElem_set_ne (by omega) h3_2
    _ = mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3 :=
        List.getElem_set_self h3_1

lemma addMidBlocks_getElem_r0 {l : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (markR3 done markR0 : ℕ) (h7 : 7 < (st.toBlocks l t bm lm).length) :
    (addMidBlocks l st t bm lm markR3 done markR0)[7]'(by
      rw [addMidBlocks_length]; exact h7) =
      mixBlockList l (fun j =>
        (if l - 1 - j < done then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j))
        markR0 := by
  have h7_2 : 7 < (((st.toBlocks l t bm lm).set 3
      (mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3)).set 7
      (mixBlockList l (fun j =>
        (if l - 1 - j < done then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j))
        markR0)).length := by
    simpa using h7
  calc (addMidBlocks l st t bm lm markR3 done markR0)[7]'(by
        rw [addMidBlocks_length]; exact h7)
      = (((st.toBlocks l t bm lm).set 3 _).set 7 _)[7]'h7_2 := rfl
    _ = mixBlockList l (fun j =>
        (if l - 1 - j < done then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j))
        markR0 := List.getElem_set_self h7_2

lemma addMidBlocks_valid {l : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool)
    (bm lm : Option ℕ) (markR3 done markR0 : ℕ) :
    BlocksValid (addMidBlocks l st t bm lm markR3 done markR0) := by
  dsimp only [addMidBlocks]
  apply BlocksValid_set
  · exact BlocksValid_set (SymTMState.toBlocks_valid hl1 st t bm lm) 3
      (mixBlockList_valid hl1 _ _).1 (mixBlockList_valid hl1 _ _).2
  · exact (mixBlockList_valid hl1 _ _).1
  · exact (mixBlockList_valid hl1 _ _).2

lemma addMidBlocks_blockStart (l : ℕ) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (markR3 done markR0 j : ℕ) :
    blockStart (addMidBlocks l st t bm lm markR3 done markR0) j =
      blockStart (st.toBlocks l t bm lm) j := by
  have hblen : (st.toBlocks l t bm lm).length = if st.lib = [] then 9 else 10 :=
    toBlocks_length l st t bm lm
  have hlen3 : 3 < (st.toBlocks l t bm lm).length := by rw [hblen]; split_ifs <;> omega
  have hlen7 : 7 < (st.toBlocks l t bm lm).length := by rw [hblen]; split_ifs <;> omega
  have h3_blk : (st.toBlocks l t bm lm)[3] = regBlockList l (st.regs 3) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 3
  have h7_blk : (st.toBlocks l t bm lm)[7] = regBlockList l (st.regs 0) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
  have hlen_set3 : 7 < ((st.toBlocks l t bm lm).set 3
      (mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) markR3)).length := by
    simpa using hlen7
  dsimp only [addMidBlocks]
  rw [blockStart_set_same_len _ _ hlen_set3]
  · exact blockStart_set_same_len _ _ hlen3
      (by rw [mixBlockList_length, h3_blk, regBlockList_length]) j
  · rw [mixBlockList_length, List.getElem_set_ne (by omega) hlen_set3,
      h7_blk, regBlockList_length]

lemma addMidBlocks_eq_toBlocks {l : ℕ} (st : SymTMState) (t : Bool) (bm lm : Option ℕ) :
    addMidBlocks l st t bm lm l l l =
      ({ st with regs := Function.update st.regs 0 ((st.regs 0 + st.regs 3) % 2 ^ l) } :
        SymTMState).toBlocks l t bm lm := by
  have hblen : (st.toBlocks l t bm lm).length = if st.lib = [] then 9 else 10 :=
    toBlocks_length l st t bm lm
  have hlen3 : 3 < (st.toBlocks l t bm lm).length := by rw [hblen]; split_ifs <;> omega
  have h3_blk : (st.toBlocks l t bm lm)[3] = regBlockList l (st.regs 3) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 3
  have hr3 : mixBlockList l (fun j => (st.regs 3).testBit (l - 1 - j)) l =
      (st.toBlocks l t bm lm)[3] := by
    rw [h3_blk, mixBlockList_regBlockList l (st.regs 3) l le_rfl]
  have hr0 : mixBlockList l (fun j =>
      (if l - 1 - j < l then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j)) l =
      regBlockList l ((st.regs 0 + st.regs 3) % 2 ^ l) := by
    rw [← mixBlockList_regBlockList l ((st.regs 0 + st.regs 3) % 2 ^ l) (m := l) le_rfl]
    apply mixBlockList_congr
    · intro j _
      have hlt : l - 1 - j < l := by omega
      simp only [hlt, ↓reduceIte, Nat.testBit_mod_two_pow]
      simp
    · intro _ _; rfl
  dsimp only [addMidBlocks]
  rw [hr3, List.set_getElem_self hlen3, hr0]
  simpa [regBlock] using toBlocks_set_reg l st t bm lm 0 ((st.regs 0 + st.regs 3) % 2 ^ l)

lemma addR3ToR0_preamble {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .addR3ToR0)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 8 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks := st.toBlocks l t bm lm
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks blocks)⟩
      ⟨opIdx * microStride + 30, dh, wh, blockStart blocks 3,
        symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm (l - 1) 0 (l - 1)))⟩
      (8 * k + 60) := by
  intro prog blocks
  have hk8 : blockStart blocks 8 ≤ k := hk_len
  have hv : BlocksValid blocks := SymTMState.toBlocks_valid hl1 st t bm lm
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen3 : 3 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen4 : 4 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen7 : 7 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen8 : 8 ≤ blocks.length := by rw [hblen]; split_ifs <;> omega
  have h3_blk : blocks[3] = regBlockList l (st.regs 3) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 3
  have h7_blk : blocks[7] = regBlockList l (st.regs 0) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
  have hb3_succ : blockStart blocks 4 = blockStart blocks 3 + 2 * l + 1 := by
    rw [blockStart_succ hlen3, h3_blk, regBlockList_length]
  have hb7_succ : blockStart blocks 8 = blockStart blocks 7 + 2 * l + 1 := by
    rw [blockStart_succ hlen7, h7_blk, regBlockList_length]
  have hm34 : blockStart blocks 3 ≤ blockStart blocks 4 := blockStart_mono (by omega)
  have hm47 : blockStart blocks 4 ≤ blockStart blocks 7 := blockStart_mono (by omega)
  have hm78 : blockStart blocks 7 ≤ blockStart blocks 8 := blockStart_mono (by omega)
  have hfwd0 := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 0 3 6 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]; rw [Nat.zero_add, hf]
      rcases stf with ⟨w, md, mw, mk, nx⟩
      cases nx with | internal _ => simp only [Nat.zero_add] | _ => rfl)
    blocks hv (a := 0) (by rw [Nat.zero_add]; exact Nat.le_of_lt hlen3)
    (by rw [Nat.zero_add]; omega) dh wh hdh hwh
  have hfwd0' := fwdChain_zero_to_b hfwd0
  set wt0 := symTapeOfList k (flattenBlocks blocks)
  have hfwd_r3 := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 6 1 2 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 3 6 (6 + s) _ (by omega)]
      dsimp only
      rw [if_pos (by omega), show 6 + s - 6 = s by omega, hf])
    blocks hv (a := 3) (by omega)
    (le_trans (blockStart_mono (by omega : 3 + 1 ≤ 8)) hk8) dh wh hdh hwh
  dsimp only at hfwd_r3
  have hk1_b4 : blockStart blocks 4 < k + 1 := by omega
  have hk1_b3e : blockStart blocks 3 + 2 * l < k + 1 := by omega
  have hst8 : microStep opIdx (symProg.getD opIdx .haltReject) 8
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt0 ⟨blockStart blocks 4, hk1_b4⟩) =
      ⟨wt0 ⟨blockStart blocks 4, hk1_b4⟩, .stay, .stay, .left, .internal 9⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim8 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 8) (s' := 9) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 hk1_b4 .stay .stay .left hst8 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 3 + 2 * l) (by rw [hb3_succ]; simp [stepHead])
  set r3Fn : ℕ → Bool := fun j => (st.regs 3).testBit (l - 1 - j)
  set b_r3m := blocks.set 3 (mixBlockList l r3Fn (l - 1))
  set wt1 := symTapeOfList k (flattenBlocks b_r3m)
  have hst9 : microStep opIdx (symProg.getD opIdx .haltReject) 9
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 3 + 2 * l < k + 1 then
        wt0 ⟨blockStart blocks 3 + 2 * l, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .right, .internal 10⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hb3_mix : blocks[3] = mixBlockList l r3Fn l := by
    rw [h3_blk, ← mixBlockList_regBlockList l (st.regs 3) l le_rfl]
  have hupd1 : (if hk1 : blockStart blocks 3 + 2 * l < k + 1 then
      Function.update wt0 ⟨blockStart blocks 3 + 2 * l, hk1⟩ .one else wt0) = wt1 := by
    rw [dif_pos hk1_b3e]
    have hfin : (⟨blockStart blocks 3 + 2 * l, hk1_b3e⟩ : Fin (k + 1)) =
        ⟨blockStart blocks 3 + 1 + (2 * (l - 1) + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hk1_fin : blockStart blocks 3 + 1 + (2 * (l - 1) + 1) < k + 1 := by omega
    dsimp only [wt0, wt1, b_r3m]
    rw [hfin]
    exact symTapeOfList_set_block_cell blocks blocks .one (idx := 3) (j := 2 * (l - 1) + 1) rfl
      hlen3 hb3_mix (by rw [mixBlockList_length]; omega)
      (mixBlockList_set_mark r3Fn le_rfl (by omega)) hk1_fin
  have hsim9 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 9) (s' := 10) (by unfold microStride; decide) (by unfold microStride; decide)
    wt0 wt1 .one .stay .stay .right hst9 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 3 + 2 * l) (kh' := blockStart blocks 4)
    (by rw [hb3_succ]; simp [stepHead]; omega) hupd1
  have hv1 : BlocksValid b_r3m :=
    BlocksValid_set hv 3 (mixBlockList_valid hl1 _ _).1 (mixBlockList_valid hl1 _ _).2
  have hbs1 : ∀ j, blockStart b_r3m j = blockStart blocks j := fun j =>
    blockStart_set_same_len blocks _ hlen3
      (by rw [mixBlockList_length, h3_blk, regBlockList_length]) j
  have hfwd1 := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 10 4 8 (by unfold microStride; decide) (by unfold microStride; decide)
    (fun s hs _ _ wks stf hf => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 3 6 (10 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 10 + s - 10 = s by omega, hf])
    b_r3m hv1 (a := 4) (by dsimp only [b_r3m]; rw [List.length_set]; exact hlen8)
    (by rw [hbs1]; exact hk8) dh wh hdh hwh
  rw [hbs1, hbs1] at hfwd1
  dsimp only at hfwd1
  have hk1_b8 : blockStart blocks 8 < k + 1 := by omega
  have hk1_b7e : blockStart blocks 7 + 2 * l < k + 1 := by omega
  have hwb8 : wt1 ⟨blockStart blocks 8, hk1_b8⟩ = .blank := by
    have hfin8 : (⟨blockStart blocks 8, hk1_b8⟩ : Fin (k + 1)) =
        ⟨blockStart b_r3m 8, by rw [hbs1]; exact hk1_b8⟩ :=
      Fin.ext (by dsimp only; exact (hbs1 8).symm)
    dsimp only [wt1]
    rw [hfin8]
    exact symTapeOfList_flatten_blank b_r3m (i := 8)
      (by dsimp only [b_r3m]; rw [List.length_set]; exact hlen8) (by rw [hbs1]; exact hk1_b8)
  have hst18 : microStep opIdx (symProg.getD opIdx .haltReject) 18
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
      ⟨.blank, .stay, .stay, .left, .internal 19⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hsim18 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := 18) (s' := 19) (by unfold microStride; decide) (by unfold microStride; decide)
    wt1 hk1_b8 .blank hwb8 .stay .stay .left hst18 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 7 + 2 * l) (by rw [hb7_succ]; simp [stepHead])
  set wt2 := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm (l - 1) 0 (l - 1)))
  have hst19 : microStep opIdx (symProg.getD opIdx .haltReject) 19
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 + 2 * l < k + 1 then
        wt1 ⟨blockStart blocks 7 + 2 * l, hk1⟩ else .blank) =
      ⟨.one, .stay, .stay, .right, .internal 20⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; simp
  have hb7_mix : b_r3m[7] = mixBlockList l (fun j =>
      (if l - 1 - j < 0 then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j)) l := by
    have hb7_eq : b_r3m[7] = blocks[7] := by
      dsimp only [b_r3m]; exact List.getElem_set_ne (by omega) _
    rw [hb7_eq, h7_blk, ← mixBlockList_regBlockList l (st.regs 0) l le_rfl]
    apply mixBlockList_congr
    · intro j _; simp
    · intro _ _; rfl
  have hk1_b7fin : blockStart blocks 7 + 1 + (2 * (l - 1) + 1) < k + 1 := by omega
  have hupd2 : (if hk1 : blockStart blocks 7 + 2 * l < k + 1 then
      Function.update wt1 ⟨blockStart blocks 7 + 2 * l, hk1⟩ .one else wt1) = wt2 := by
    rw [dif_pos hk1_b7e]
    have hfin : (⟨blockStart blocks 7 + 2 * l, hk1_b7e⟩ : Fin (k + 1)) =
        ⟨blockStart blocks 7 + 1 + (2 * (l - 1) + 1), hk1_b7fin⟩ :=
      Fin.ext (by dsimp only; omega)
    dsimp only [wt1, wt2]
    rw [hfin]
    exact symTapeOfList_set_block_cell blocks b_r3m .one (idx := 7) (j := 2 * (l - 1) + 1)
      (hbs1 7) (by dsimp only [b_r3m]; rw [List.length_set]; exact hlen7) hb7_mix
      (by rw [mixBlockList_length]; omega) (mixBlockList_set_mark _ le_rfl (by omega))
      hk1_b7fin
  have hsim19 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 19) (s' := 20) (by unfold microStride; decide) (by unfold microStride; decide)
    wt1 wt2 .one .stay .stay .right hst19 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 7 + 2 * l) (kh' := blockStart blocks 8)
    (by rw [hb7_succ]; simp [stepHead]; omega) hupd2
  have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq 20 5 (.internal 30) (by unfold microStride; decide)
    (symNextAbs_internal_lt hop (by unfold microStride; decide)) (by decide)
    (fun s hs _ _ wks => by
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 3 6 (20 + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 20 + s - 20 = s by omega])
    (addMidBlocks l st t bm lm (l - 1) 0 (l - 1))
    (addMidBlocks_valid hl1 st t bm lm (l - 1) 0 (l - 1)) (a := 3)
    (by rw [addMidBlocks_length]; exact hlen8)
    (by rw [addMidBlocks_blockStart]; exact hk8) dh wh hdh hwh
  rw [addMidBlocks_blockStart, addMidBlocks_blockStart] at hret
  have hk8' : blockStart (st.toBlocks l t bm lm) 8 ≤ k := hk_len
  have hm38 : blockStart (st.toBlocks l t bm lm) 3 ≤
      blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
  have hm48' : blockStart (st.toBlocks l t bm lm) 4 ≤
      blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
  have hm78 : blockStart (st.toBlocks l t bm lm) 7 ≤
      blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
  have hm37 : blockStart (st.toBlocks l t bm lm) 3 ≤
      blockStart (st.toBlocks l t bm lm) 7 := blockStart_mono (by omega)
  have hm34 : blockStart (st.toBlocks l t bm lm) 3 ≤
      blockStart (st.toBlocks l t bm lm) 4 := blockStart_mono (by omega)
  have h31 : blockStart blocks (3 + 1) = blockStart (st.toBlocks l t bm lm) 4 := rfl
  have h44 : blockStart blocks (4 + 4) = blockStart (st.toBlocks l t bm lm) 8 := rfl
  have h35 : blockStart (st.toBlocks l t bm lm) (3 + 5) =
      blockStart (st.toBlocks l t bm lm) 8 := rfl
  simp only [h35] at hsim18 hsim19 hret
  simp only [h44] at hsim8 hsim9 hfwd1 hsim18 hsim19
  simp only [h31] at hfwd_r3 hfwd1 hsim18 hsim19
  exact (((((hfwd0'.trans hfwd_r3).trans hsim8).trans hsim9).trans hfwd1).trans
    hsim18).trans (hsim19.trans hret) |>.mono (by omega)

lemma addR3ToR0_r3Step {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .addR3ToR0)
    {l dh : ℕ} (_hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (_hdh : dh ≤ d + 1) {wh : ℕ} (_hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 8 ≤ k)
    {m : ℕ} (hm : m < l) (c b : Bool) (hb : (st.regs 3).testBit m = b) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks := st.toBlocks l t bm lm
    let cb : ℕ := (if c then 2 else 0) + (if b then 1 else 0)
    let markR3' : ℕ := if m + 1 < l then l - 1 - (m + 1) else l
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if c then 31 else 30), dh, wh, blockStart blocks 3,
        symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm (l - 1 - m) m (l - 1 - m)))⟩
      ⟨opIdx * microStride + (50 + 8 * cb), dh, wh, blockStart blocks 3,
        symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' m (l - 1 - m)))⟩
      (6 * k + 50) := by
  intro prog blocks cb markR3'
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen3 : 3 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h3_blk : blocks[3] = regBlockList l (st.regs 3) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 3
  have hb3_succ : blockStart blocks 4 = blockStart blocks 3 + 2 * l + 1 := by
    rw [blockStart_succ hlen3, h3_blk, regBlockList_length]
  have hm48 : blockStart blocks 4 ≤ blockStart blocks 8 := blockStart_mono (by omega)
  have hk8 : blockStart blocks 8 ≤ k := hk_len
  set pos : ℕ := l - 1 - m
  have hpos_lt : pos < l := by omega
  set r3Fn : ℕ → Bool := fun j => (st.regs 3).testBit (l - 1 - j)
  set wt_in := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm pos m pos))
  set wt_clr := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm l m pos))
  set wt_out := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' m pos))
  have hk1_b3 : blockStart blocks 3 < k + 1 := by omega
  have hk1_e : blockStart blocks 3 + 1 + 2 * pos < k + 1 := by omega
  have hk1_o : blockStart blocks 3 + 1 + (2 * pos + 1) < k + 1 := by omega
  have hst_30 : microStep opIdx (symProg.getD opIdx .haltReject) (if c then 31 else 30)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_in ⟨blockStart blocks 3, hk1_b3⟩) =
      ⟨wt_in ⟨blockStart blocks 3, hk1_b3⟩, .stay, .stay, .right,
        .internal (if c then 33 else 32)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases c <;> simp
  have hsim_30 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := if c then 31 else 30) (s' := if c then 33 else 32)
    (by cases c <;> unfold microStride <;> decide)
    (by cases c <;> unfold microStride <;> decide)
    wt_in hk1_b3 .stay .stay .right hst_30 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 3 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ i ≤ pos,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if c then 33 else 32), dh, wh, blockStart blocks 3 + 1, wt_in⟩
        ⟨opIdx * microStride + (if c then 33 else 32), dh, wh,
          blockStart blocks 3 + 1 + 2 * i, wt_in⟩ (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ihi =>
      intro hi'
      have hi_lt : i' < pos := by omega
      have hih := ihi (Nat.le_of_lt hi_lt)
      have hk1_ei : blockStart blocks 3 + 1 + 2 * i' < k + 1 := by omega
      have hk1_oi : blockStart blocks 3 + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_ei : wt_in ⟨blockStart blocks 3 + 1 + 2 * i', hk1_ei⟩ =
          if r3Fn i' then .one else .zero := by
        dsimp only [wt_in]
        rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm pos m pos)
          (addMidBlocks_blockStart l st t bm lm pos m pos 3)
          (by rw [addMidBlocks_length]; exact hlen3)
          (addMidBlocks_getElem_r3 st t bm lm pos m pos hlen3)
          (by rw [mixBlockList_length]; omega) hk1_ei,
          mixBlockList_getElem_even r3Fn pos (by omega)]
      have hcell_oi : wt_in ⟨blockStart blocks 3 + 1 + (2 * i' + 1), hk1_oi⟩ = .zero := by
        dsimp only [wt_in]
        rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm pos m pos)
          (addMidBlocks_blockStart l st t bm lm pos m pos 3)
          (by rw [addMidBlocks_length]; exact hlen3)
          (addMidBlocks_getElem_r3 st t bm lm pos m pos hlen3)
          (by rw [mixBlockList_length]; omega) hk1_oi,
          mixBlockList_getElem_odd r3Fn pos (by omega), if_neg (by omega)]
      set cbi : ℕ := (if c then 2 else 0) + (if r3Fn i' then 1 else 0)
      have hst_ei : microStep opIdx (symProg.getD opIdx .haltReject) (if c then 33 else 32)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_in ⟨blockStart blocks 3 + 1 + 2 * i', hk1_ei⟩) =
          ⟨wt_in ⟨blockStart blocks 3 + 1 + 2 * i', hk1_ei⟩, .stay, .stay, .right,
            .internal (34 + cbi)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain, cbi]
        rw [hcell_ei]; cases c <;> cases r3Fn i' <;> simp
      have hsim_ei := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := if c then 33 else 32) (s' := 34 + cbi)
        (by cases c <;> unfold microStride <;> decide)
        (by dsimp only [cbi]; cases c <;> cases r3Fn i' <;> unfold microStride <;> decide)
        wt_in hk1_ei .stay .stay .right hst_ei (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 3 + 1 + (2 * i' + 1)) (by simp [stepHead]; omega)
      have hst_oi : microStep opIdx (symProg.getD opIdx .haltReject) (34 + cbi)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal (if c then 33 else 32)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain, cbi]
        cases c <;> cases r3Fn i' <;> simp
      have hsim_oi := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := 34 + cbi) (s' := if c then 33 else 32)
        (by dsimp only [cbi]; cases c <;> cases r3Fn i' <;> unfold microStride <;> decide)
        (by cases c <;> unfold microStride <;> decide)
        wt_in hk1_oi .zero hcell_oi .stay .stay .right hst_oi (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 3 + 1 + 2 * (i' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim_ei).trans hsim_oi
  have hscan_m := hscan pos le_rfl
  have hcell_e : wt_in ⟨blockStart blocks 3 + 1 + 2 * pos, hk1_e⟩ =
      if b then .one else .zero := by
    dsimp only [wt_in]
    rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm pos m pos)
      (addMidBlocks_blockStart l st t bm lm pos m pos 3)
      (by rw [addMidBlocks_length]; exact hlen3)
      (addMidBlocks_getElem_r3 st t bm lm pos m pos hlen3)
      (by rw [mixBlockList_length]; omega) hk1_e,
      mixBlockList_getElem_even r3Fn pos hpos_lt]
    have hm_eq : l - 1 - pos = m := by omega
    simp [r3Fn, hm_eq, hb]
  have hcell_o : wt_in ⟨blockStart blocks 3 + 1 + (2 * pos + 1), hk1_o⟩ = .one := by
    dsimp only [wt_in]
    rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm pos m pos)
      (addMidBlocks_blockStart l st t bm lm pos m pos 3)
      (by rw [addMidBlocks_length]; exact hlen3)
      (addMidBlocks_getElem_r3 st t bm lm pos m pos hlen3)
      (by rw [mixBlockList_length]; omega) hk1_o,
      mixBlockList_getElem_odd r3Fn pos hpos_lt, if_pos rfl]
  have hst_32 : microStep opIdx (symProg.getD opIdx .haltReject) (if c then 33 else 32)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_in ⟨blockStart blocks 3 + 1 + 2 * pos, hk1_e⟩) =
      ⟨wt_in ⟨blockStart blocks 3 + 1 + 2 * pos, hk1_e⟩, .stay, .stay, .right,
        .internal (34 + cb)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, cb]
    rw [hcell_e]; cases c <;> cases b <;> simp
  have hsim_32 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := if c then 33 else 32) (s' := 34 + cb)
    (by cases c <;> unfold microStride <;> decide)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_in hk1_e .stay .stay .right hst_32 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 3 + 1 + (2 * pos + 1)) (by simp [stepHead]; omega)
  have hst_34 : microStep opIdx (symProg.getD opIdx .haltReject) (34 + cb)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 3 + 1 + (2 * pos + 1) < k + 1 then
        wt_in ⟨blockStart blocks 3 + 1 + (2 * pos + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .left, .internal (38 + cb)⟩ := by
    rw [hop_eq, dif_pos hk1_o, hcell_o]; dsimp only [microStep, fwdChain, cb]
    cases c <;> cases b <;> simp
  have hupd_clr : (if hk1 : blockStart blocks 3 + 1 + (2 * pos + 1) < k + 1 then
      Function.update wt_in ⟨blockStart blocks 3 + 1 + (2 * pos + 1), hk1⟩ .zero
      else wt_in) = wt_clr := by
    rw [dif_pos hk1_o]
    have hset := symTapeOfList_set_block_cell blocks (addMidBlocks l st t bm lm pos m pos)
      .zero (idx := 3) (j := 2 * pos + 1) (addMidBlocks_blockStart l st t bm lm pos m pos 3)
      (by rw [addMidBlocks_length]; exact hlen3)
      (addMidBlocks_getElem_r3 st t bm lm pos m pos hlen3)
      (by rw [mixBlockList_length]; omega) (mixBlockList_clear_mark r3Fn hpos_lt) hk1_o
    dsimp only [wt_in, wt_clr]
    rw [hset]
    congr 2
  have hsim_34 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := 34 + cb) (s' := 38 + cb)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_in wt_clr .zero .stay .stay .left hst_34 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 3 + 1 + (2 * pos + 1)) (kh' := blockStart blocks 3 + 1 + 2 * pos)
    (by simp [stepHead]) hupd_clr
  have hst_38 : microStep opIdx (symProg.getD opIdx .haltReject) (38 + cb)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_clr ⟨blockStart blocks 3 + 1 + 2 * pos, hk1_e⟩) =
      ⟨wt_clr ⟨blockStart blocks 3 + 1 + 2 * pos, hk1_e⟩, .stay, .stay, .left,
        .internal (42 + cb)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, cb]; cases c <;> cases b <;> simp
  have hsim_38 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := 38 + cb) (s' := 42 + cb)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_clr hk1_e .stay .stay .left hst_38 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 3 + 2 * pos) (by simp [stepHead]; try omega)
  have hpre_42 :=
    ((((hsim_30.trans hscan_m).trans hsim_32).trans hsim_34).trans hsim_38)
  by_cases hm1 : m + 1 < l
  · have hpos1 : 0 < pos := by omega
    have hmark_eq : markR3' = pos - 1 := by dsimp only [markR3', pos]; rw [if_pos hm1]; omega
    have hk1_prev : blockStart blocks 3 + 2 * pos < k + 1 := by omega
    have hcell_prev : wt_clr ⟨blockStart blocks 3 + 2 * pos, hk1_prev⟩ ≠ .blank := by
      have hfin : (⟨blockStart blocks 3 + 2 * pos, hk1_prev⟩ : Fin (k + 1)) =
          ⟨blockStart blocks 3 + 1 + (2 * (pos - 1) + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only [wt_clr]
      rw [hfin, symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm l m pos)
        (addMidBlocks_blockStart l st t bm lm l m pos 3)
        (by rw [addMidBlocks_length]; exact hlen3)
        (addMidBlocks_getElem_r3 st t bm lm l m pos hlen3)
        (by rw [mixBlockList_length]; omega) (by omega)]
      exact mixBlockList_getElem_nonblank r3Fn l (by rw [mixBlockList_length]; omega)
    have hst_42_mark : microStep opIdx (symProg.getD opIdx .haltReject) (42 + cb)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks 3 + 2 * pos < k + 1 then
          wt_clr ⟨blockStart blocks 3 + 2 * pos, hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .stay, .internal (46 + cb)⟩ := by
      rw [hop_eq, dif_pos hk1_prev]; dsimp only [microStep, fwdChain, cb]
      cases c <;> cases b <;> simp [hcell_prev]
    have hupd_out : (if hk1 : blockStart blocks 3 + 2 * pos < k + 1 then
        Function.update wt_clr ⟨blockStart blocks 3 + 2 * pos, hk1⟩ .one else wt_clr) = wt_out := by
      rw [dif_pos hk1_prev]
      have hfin : (⟨blockStart blocks 3 + 2 * pos, hk1_prev⟩ : Fin (k + 1)) =
          ⟨blockStart blocks 3 + 1 + (2 * (pos - 1) + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hk1_fin : blockStart blocks 3 + 1 + (2 * (pos - 1) + 1) < k + 1 := by omega
      have hset := symTapeOfList_set_block_cell blocks (addMidBlocks l st t bm lm l m pos) .one
        (idx := 3) (j := 2 * (pos - 1) + 1) (addMidBlocks_blockStart l st t bm lm l m pos 3)
        (by rw [addMidBlocks_length]; exact hlen3)
        (addMidBlocks_getElem_r3 st t bm lm l m pos hlen3)
        (by rw [mixBlockList_length]; omega) (mixBlockList_set_mark r3Fn le_rfl (by omega))
        hk1_fin
      dsimp only [wt_clr, wt_out]
      rw [hfin, hset, hmark_eq]
      congr 2
    have hsim_42_mark := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := 42 + cb) (s' := 46 + cb)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      wt_clr wt_out .one .stay .stay .stay hst_42_mark (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks 3 + 2 * pos) (kh' := blockStart blocks 3 + 2 * pos) rfl hupd_out
    have hscan_l : ∀ u ≤ 2 * pos,
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (46 + cb), dh, wh, blockStart blocks 3 + 2 * pos, wt_out⟩
          ⟨opIdx * microStride + (46 + cb), dh, wh,
            blockStart blocks 3 + (2 * pos - u), wt_out⟩ u := by
      intro u
      induction u with
      | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
      | succ u' ihu =>
        intro hu'
        have hu_lt : u' < 2 * pos := by omega
        have hih := ihu (Nat.le_of_lt hu_lt)
        have hk1_u : blockStart blocks 3 + (2 * pos - u') < k + 1 := by omega
        have hcell_u : wt_out ⟨blockStart blocks 3 + (2 * pos - u'), hk1_u⟩ ≠ .blank := by
          have hfin : (⟨blockStart blocks 3 + (2 * pos - u'), hk1_u⟩ : Fin (k + 1)) =
              ⟨blockStart blocks 3 + 1 + (2 * pos - 1 - u'), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [wt_out]
          rw [hfin, symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm markR3' m pos)
            (addMidBlocks_blockStart l st t bm lm markR3' m pos 3)
            (by rw [addMidBlocks_length]; exact hlen3)
            (addMidBlocks_getElem_r3 st t bm lm markR3' m pos hlen3)
            (by rw [mixBlockList_length]; omega) (by omega)]
          exact mixBlockList_getElem_nonblank r3Fn markR3' (by rw [mixBlockList_length]; omega)
        have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (46 + cb)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (wt_out ⟨blockStart blocks 3 + (2 * pos - u'), hk1_u⟩) =
            ⟨wt_out ⟨blockStart blocks 3 + (2 * pos - u'), hk1_u⟩, .stay, .stay, .left,
              .internal (46 + cb)⟩ := by
          rw [hop_eq]; dsimp only [microStep, fwdChain, cb]
          cases c <;> cases b <;> simp [hcell_u]
        have hsim_u := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
          (s := 46 + cb) (s' := 46 + cb)
          (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
          (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
          wt_out hk1_u .stay .stay .left hst_u (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks 3 + (2 * pos - (u' + 1))) (by simp [stepHead]; omega)
        exact hih.trans hsim_u
    have hscan_l' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (46 + cb), dh, wh, blockStart blocks 3 + 2 * pos, wt_out⟩
        ⟨opIdx * microStride + (46 + cb), dh, wh, blockStart blocks 3, wt_out⟩ (2 * pos) := by
      simpa only [Nat.sub_self, Nat.add_zero] using hscan_l (2 * pos) le_rfl
    have hwb3 : wt_out ⟨blockStart blocks 3, hk1_b3⟩ = .blank := by
      dsimp only [wt_out]
      have hfin : (⟨blockStart blocks 3, hk1_b3⟩ : Fin (k + 1)) =
          ⟨blockStart (addMidBlocks l st t bm lm markR3' m pos) 3, by
            rw [addMidBlocks_blockStart]; exact hk1_b3⟩ :=
        Fin.ext (by dsimp only; rw [addMidBlocks_blockStart])
      rw [hfin]
      exact symTapeOfList_flatten_blank (addMidBlocks l st t bm lm markR3' m pos)
        (by rw [addMidBlocks_length]; dsimp only [blocks] at hlen3; exact Nat.le_of_lt hlen3)
        (by rw [addMidBlocks_blockStart]; exact hk1_b3)
    have hst_46_end : microStep opIdx (symProg.getD opIdx .haltReject) (46 + cb)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal (50 + 8 * cb)⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain, cb]; cases c <;> cases b <;> simp
    have hsim_46_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := 46 + cb) (s' := 50 + 8 * cb)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      wt_out hk1_b3 .blank hwb3 .stay .stay .stay hst_46_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 3) rfl
    have h2l : 2 * l + 1 ≤ k := by omega
    exact (((hpre_42.trans hsim_42_mark).trans hscan_l').trans hsim_46_end).mono (by omega)
  · have hpos0 : pos = 0 := by omega
    have hmark_eq : markR3' = l := by dsimp only [markR3']; rw [if_neg hm1]
    have hwt_eq : wt_clr = wt_out := by dsimp only [wt_clr, wt_out]; rw [hmark_eq]
    have hwb3 : wt_out ⟨blockStart blocks 3, hk1_b3⟩ = .blank := by
      dsimp only [wt_out]
      have hfin : (⟨blockStart blocks 3, hk1_b3⟩ : Fin (k + 1)) =
          ⟨blockStart (addMidBlocks l st t bm lm markR3' m pos) 3, by
            rw [addMidBlocks_blockStart]; exact hk1_b3⟩ :=
        Fin.ext (by dsimp only; rw [addMidBlocks_blockStart])
      rw [hfin]
      exact symTapeOfList_flatten_blank (addMidBlocks l st t bm lm markR3' m pos)
        (by rw [addMidBlocks_length]; dsimp only [blocks] at hlen3; exact Nat.le_of_lt hlen3)
        (by rw [addMidBlocks_blockStart]; exact hk1_b3)
    have hst_42_end : microStep opIdx (symProg.getD opIdx .haltReject) (42 + cb)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal (50 + 8 * cb)⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain, cb]; cases c <;> cases b <;> simp
    have hsim_42_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := 42 + cb) (s' := 50 + 8 * cb)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
      wt_out hk1_b3 .blank hwb3 .stay .stay .stay hst_42_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 3) rfl
    rw [hpos0, Nat.mul_zero, Nat.add_zero, hwt_eq] at hpre_42
    exact (hpre_42.trans hsim_42_end).mono (by omega)

lemma addR3ToR0_r0Step_tail {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .addR3ToR0)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 8 ≤ k)
    {m : ℕ} (hm : m < l) (nc : Bool) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks := st.toBlocks l t bm lm
    let pos : ℕ := l - 1 - m
    let markR3' : ℕ := if m + 1 < l then l - 1 - (m + 1) else l
    let wt_clr := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' (m + 1) l))
    let wt_out :=
      symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' (m + 1) markR3'))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (if nc then 111 else 110), dh, wh,
        blockStart blocks 7 + 1 + 2 * pos, wt_clr⟩
      (if m + 1 < l then
        ⟨opIdx * microStride + (if nc then 31 else 30), dh, wh, blockStart blocks 3, wt_out⟩
      else
        ⟨(opIdx + 1) * microStride, dh, wh, 0, wt_out⟩)
      (6 * k + 50) := by
  intro prog blocks pos markR3' wt_clr wt_out
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen7 : 7 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have hlen8 : 8 ≤ blocks.length := by rw [hblen]; split_ifs <;> omega
  have h7_blk : blocks[7] = regBlockList l (st.regs 0) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
  have hb7_succ : blockStart blocks 8 = blockStart blocks 7 + 2 * l + 1 := by
    rw [blockStart_succ hlen7, h7_blk, regBlockList_length]
  have hk8 : blockStart blocks 8 ≤ k := hk_len
  set r0Fn1 : ℕ → Bool := fun j =>
    (if l - 1 - j < m + 1 then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j)
  have hk1_e : blockStart blocks 7 + 1 + 2 * pos < k + 1 := by omega
  have hst_110 : microStep opIdx (symProg.getD opIdx .haltReject) (if nc then 111 else 110)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_clr ⟨blockStart blocks 7 + 1 + 2 * pos, hk1_e⟩) =
      ⟨wt_clr ⟨blockStart blocks 7 + 1 + 2 * pos, hk1_e⟩, .stay, .stay, .left,
        .internal (if nc then 113 else 112)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain]; cases nc <;> simp
  have hsim_110 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := if nc then 111 else 110) (s' := if nc then 113 else 112)
    (by cases nc <;> unfold microStride <;> decide)
    (by cases nc <;> unfold microStride <;> decide)
    wt_clr hk1_e .stay .stay .left hst_110 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 7 + 2 * pos) (by simp [stepHead]; try omega)
  by_cases hm1 : m + 1 < l
  · have hpos1 : 0 < pos := by omega
    have hmark_eq : markR3' = pos - 1 := by dsimp only [markR3', pos]; rw [if_pos hm1]; omega
    have hk1_prev : blockStart blocks 7 + 2 * pos < k + 1 := by omega
    have hcell_prev : wt_clr ⟨blockStart blocks 7 + 2 * pos, hk1_prev⟩ ≠ .blank := by
      have hfin : (⟨blockStart blocks 7 + 2 * pos, hk1_prev⟩ : Fin (k + 1)) =
          ⟨blockStart blocks 7 + 1 + (2 * (pos - 1) + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      dsimp only [wt_clr]
      rw [hfin, symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm markR3' (m + 1) l)
        (addMidBlocks_blockStart l st t bm lm markR3' (m + 1) l 7)
        (by rw [addMidBlocks_length]; exact hlen7)
        (addMidBlocks_getElem_r0 st t bm lm markR3' (m + 1) l hlen7)
        (by rw [mixBlockList_length]; omega) (by omega)]
      exact mixBlockList_getElem_nonblank r0Fn1 l (by rw [mixBlockList_length]; omega)
    have hst_112 : microStep opIdx (symProg.getD opIdx .haltReject) (if nc then 113 else 112)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
        (if hk1 : blockStart blocks 7 + 2 * pos < k + 1 then
          wt_clr ⟨blockStart blocks 7 + 2 * pos, hk1⟩ else .blank) =
        ⟨.one, .stay, .stay, .stay, .internal (if nc then 115 else 114)⟩ := by
      rw [hop_eq, dif_pos hk1_prev]; dsimp only [microStep, fwdChain]
      cases nc <;> simp [hcell_prev]
    have hupd_out : (if hk1 : blockStart blocks 7 + 2 * pos < k + 1 then
        Function.update wt_clr ⟨blockStart blocks 7 + 2 * pos, hk1⟩ .one else wt_clr) = wt_out := by
      rw [dif_pos hk1_prev]
      have hfin : (⟨blockStart blocks 7 + 2 * pos, hk1_prev⟩ : Fin (k + 1)) =
          ⟨blockStart blocks 7 + 1 + (2 * (pos - 1) + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hk1_fin : blockStart blocks 7 + 1 + (2 * (pos - 1) + 1) < k + 1 := by omega
      have hset := symTapeOfList_set_block_cell blocks
        (addMidBlocks l st t bm lm markR3' (m + 1) l) .one (idx := 7) (j := 2 * (pos - 1) + 1)
        (addMidBlocks_blockStart l st t bm lm markR3' (m + 1) l 7)
        (by rw [addMidBlocks_length]; exact hlen7)
        (addMidBlocks_getElem_r0 st t bm lm markR3' (m + 1) l hlen7)
        (by rw [mixBlockList_length]; omega) (mixBlockList_set_mark r0Fn1 le_rfl (by omega))
        hk1_fin
      dsimp only [wt_clr, wt_out]
      rw [hfin, hset, hmark_eq]
      congr 2
    have hsim_112 := simStep_int (h := h) (data := data) htot xData yAssign hop
      (s := if nc then 113 else 112) (s' := if nc then 115 else 114)
      (by cases nc <;> unfold microStride <;> decide)
      (by cases nc <;> unfold microStride <;> decide)
      wt_clr wt_out .one .stay .stay .stay hst_112 (dh := dh) (wh := wh) rfl rfl
      (kh := blockStart blocks 7 + 2 * pos) (kh' := blockStart blocks 7 + 2 * pos) rfl hupd_out
    have hscan_l : ∀ u ≤ 2 * pos,
        Simulates d k prog xData yAssign
          ⟨opIdx * microStride + (if nc then 115 else 114), dh, wh,
            blockStart blocks 7 + 2 * pos, wt_out⟩
          ⟨opIdx * microStride + (if nc then 115 else 114), dh, wh,
            blockStart blocks 7 + (2 * pos - u), wt_out⟩ u := by
      intro u
      induction u with
      | zero => intro _; simp only [Nat.sub_zero]; exact Simulates.refl _
      | succ u' ihu =>
        intro hu'
        have hu_lt : u' < 2 * pos := by omega
        have hih := ihu (Nat.le_of_lt hu_lt)
        have hk1_u : blockStart blocks 7 + (2 * pos - u') < k + 1 := by omega
        have hcell_u : wt_out ⟨blockStart blocks 7 + (2 * pos - u'), hk1_u⟩ ≠ .blank := by
          have hfin : (⟨blockStart blocks 7 + (2 * pos - u'), hk1_u⟩ : Fin (k + 1)) =
              ⟨blockStart blocks 7 + 1 + (2 * pos - 1 - u'), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          dsimp only [wt_out]
          rw [hfin, symTapeOfList_block_cell blocks
            (addMidBlocks l st t bm lm markR3' (m + 1) markR3')
            (addMidBlocks_blockStart l st t bm lm markR3' (m + 1) markR3' 7)
            (by rw [addMidBlocks_length]; exact hlen7)
            (addMidBlocks_getElem_r0 st t bm lm markR3' (m + 1) markR3' hlen7)
            (by rw [mixBlockList_length]; omega) (by omega)]
          exact mixBlockList_getElem_nonblank r0Fn1 markR3' (by rw [mixBlockList_length]; omega)
        have hst_u : microStep opIdx (symProg.getD opIdx .haltReject) (if nc then 115 else 114)
            (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
            (wt_out ⟨blockStart blocks 7 + (2 * pos - u'), hk1_u⟩) =
            ⟨wt_out ⟨blockStart blocks 7 + (2 * pos - u'), hk1_u⟩, .stay, .stay, .left,
              .internal (if nc then 115 else 114)⟩ := by
          rw [hop_eq]; dsimp only [microStep, fwdChain]; cases nc <;> simp [hcell_u]
        have hsim_u := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
          (s := if nc then 115 else 114) (s' := if nc then 115 else 114)
          (by cases nc <;> unfold microStride <;> decide)
          (by cases nc <;> unfold microStride <;> decide)
          wt_out hk1_u .stay .stay .left hst_u (dh := dh) (wh := wh) rfl rfl
          (kh' := blockStart blocks 7 + (2 * pos - (u' + 1))) (by simp [stepHead]; omega)
        exact hih.trans hsim_u
    have hscan_l' : Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (if nc then 115 else 114), dh, wh,
          blockStart blocks 7 + 2 * pos, wt_out⟩
        ⟨opIdx * microStride + (if nc then 115 else 114), dh, wh,
          blockStart blocks 7, wt_out⟩ (2 * pos) := by
      simpa only [Nat.sub_self, Nat.add_zero] using hscan_l (2 * pos) le_rfl
    have hk1_b7 : blockStart blocks 7 < k + 1 := by omega
    have hwb7 : wt_out ⟨blockStart blocks 7, hk1_b7⟩ = .blank := by
      dsimp only [wt_out]
      have hfin : (⟨blockStart blocks 7, hk1_b7⟩ : Fin (k + 1)) =
          ⟨blockStart (addMidBlocks l st t bm lm markR3' (m + 1) markR3') 7, by
            rw [addMidBlocks_blockStart]; exact hk1_b7⟩ :=
        Fin.ext (by dsimp only; rw [addMidBlocks_blockStart])
      rw [hfin]
      exact symTapeOfList_flatten_blank (addMidBlocks l st t bm lm markR3' (m + 1) markR3')
        (by rw [addMidBlocks_length]; dsimp only [blocks] at hlen7; exact Nat.le_of_lt hlen7)
        (by rw [addMidBlocks_blockStart]; exact hk1_b7)
    have hst_114 : microStep opIdx (symProg.getD opIdx .haltReject) (if nc then 115 else 114)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal (if nc then 138 else 116)⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; cases nc <;> simp
    have hsim_114 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := if nc then 115 else 114) (s' := if nc then 138 else 116)
      (by cases nc <;> unfold microStride <;> decide)
      (by cases nc <;> unfold microStride <;> decide)
      wt_out hk1_b7 .blank hwb7 .stay .stay .stay hst_114 (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 7) rfl
    have hret := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq (if nc then 138 else 116) 4 (.internal (if nc then 31 else 30))
      (by cases nc <;> unfold microStride <;> decide)
      (symNextAbs_internal_lt hop (by cases nc <;> unfold microStride <;> decide)) (by decide)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        cases nc
        · rw [if_neg (by decide)]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [fwdChain, retChain]
        · rw [if_pos rfl]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [fwdChain, retChain])
      (addMidBlocks l st t bm lm markR3' (m + 1) markR3')
      (addMidBlocks_valid hl1 st t bm lm markR3' (m + 1) markR3') (a := 3)
      (by rw [addMidBlocks_length]; exact Nat.le_of_lt hlen7)
      (by rw [addMidBlocks_blockStart]; exact le_trans (blockStart_mono (by omega : 3 + 4 ≤ 8)) hk8)
      dh wh hdh hwh
    rw [addMidBlocks_blockStart, addMidBlocks_blockStart] at hret
    rw [if_pos hm1]
    have hm38 : blockStart (st.toBlocks l t bm lm) 3 ≤
        blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
    have hs34 : blockStart (st.toBlocks l t bm lm) (3 + 4) =
        blockStart (st.toBlocks l t bm lm) 7 := rfl
    have hm37 : blockStart (st.toBlocks l t bm lm) 3 ≤
        blockStart (st.toBlocks l t bm lm) 7 := blockStart_mono (by omega)
    have hm78 : blockStart (st.toBlocks l t bm lm) 7 ≤
        blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
    have h7_blk : blocks[7] = regBlockList l (st.regs 0) := by
      simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
    have hb7_succ : blockStart blocks 8 = blockStart blocks 7 + 2 * l + 1 := by
      rw [blockStart_succ hlen7, h7_blk, regBlockList_length]
    rw [hs34] at hret
    exact ((((hsim_110.trans hsim_112).trans hscan_l').trans hsim_114).trans hret).mono (by omega)
  · have hpos0 : pos = 0 := by omega
    have hmark_eq : markR3' = l := by dsimp only [markR3']; rw [if_neg hm1]
    have hwt_eq : wt_clr = wt_out := by dsimp only [wt_clr, wt_out]; rw [hmark_eq]
    have hk1_b7 : blockStart blocks 7 < k + 1 := by omega
    have hwb7 : wt_out ⟨blockStart blocks 7, hk1_b7⟩ = .blank := by
      dsimp only [wt_out]
      have hfin : (⟨blockStart blocks 7, hk1_b7⟩ : Fin (k + 1)) =
          ⟨blockStart (addMidBlocks l st t bm lm markR3' (m + 1) markR3') 7, by
            rw [addMidBlocks_blockStart]; exact hk1_b7⟩ :=
        Fin.ext (by dsimp only; rw [addMidBlocks_blockStart])
      rw [hfin]
      exact symTapeOfList_flatten_blank (addMidBlocks l st t bm lm markR3' (m + 1) markR3')
        (by rw [addMidBlocks_length]; dsimp only [blocks] at hlen7; exact Nat.le_of_lt hlen7)
        (by rw [addMidBlocks_blockStart]; exact hk1_b7)
    have hst_112_end : microStep opIdx (symProg.getD opIdx .haltReject) (if nc then 113 else 112)
        (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .blank =
        ⟨.blank, .stay, .stay, .stay, .internal 124⟩ := by
      rw [hop_eq]; dsimp only [microStep, fwdChain]; cases nc <;> simp
    have hsim_112_end := simStep_int_same (h := h) (data := data) htot xData yAssign hop
      (s := if nc then 113 else 112) (s' := 124)
      (by cases nc <;> unfold microStride <;> decide)
      (by unfold microStride; decide)
      wt_out hk1_b7 .blank hwb7 .stay .stay .stay hst_112_end (dh := dh) (wh := wh) rfl rfl
      (kh' := blockStart blocks 7) rfl
    have hret_done := run_retChain_lt (k := k) (d := d) (h := h) (data := data) htot xData yAssign
      hop hop_eq 124 7 (.jumpOp (opIdx + 1)) (by unfold microStride; decide)
      (symNextAbs_jumpOp_lt hop1) (by decide)
      (fun s hs _ _ wks => by
        dsimp only [microStep]
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨
            s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [fwdChain, retChain])
      (addMidBlocks l st t bm lm markR3' (m + 1) markR3')
      (addMidBlocks_valid hl1 st t bm lm markR3' (m + 1) markR3') (a := 0)
      (by rw [addMidBlocks_length]; exact Nat.le_of_lt hlen7)
      (by
        rw [addMidBlocks_blockStart, Nat.zero_add]
        exact le_trans (blockStart_mono (by omega)) hk8)
      dh wh hdh hwh
    have hret_done' := retChain_b_to_zero hret_done
    rw [addMidBlocks_blockStart] at hret_done'
    rw [hpos0, Nat.mul_zero, Nat.add_zero, hwt_eq] at hsim_110 ⊢
    rw [if_neg hm1]
    have hm78 : blockStart (st.toBlocks l t bm lm) 7 ≤
        blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
    have hk7 : blockStart (st.toBlocks l t bm lm) 7 ≤ k := le_trans hm78 hk8
    have h7_blk : blocks[7] = regBlockList l (st.regs 0) := by
      simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
    have hb7_succ : blockStart blocks 8 = blockStart blocks 7 + 2 * l + 1 := by
      rw [blockStart_succ hlen7, h7_blk, regBlockList_length]
    exact ((hsim_110.trans hsim_112_end).trans hret_done').mono (by omega)

lemma addR3ToR0_r0Step {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .addR3ToR0)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 8 ≤ k)
    {m : ℕ} (hm : m < l) (c b : Bool)
    (hc : carryBool (st.regs 0) (st.regs 3) m = c) (hb : (st.regs 3).testBit m = b) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let blocks := st.toBlocks l t bm lm
    let cb : ℕ := (if c then 2 else 0) + (if b then 1 else 0)
    let markR3' : ℕ := if m + 1 < l then l - 1 - (m + 1) else l
    let nc : Bool := carryBool (st.regs 0) (st.regs 3) (m + 1)
    let wt_in := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' m (l - 1 - m)))
    let wt_out :=
      symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' (m + 1) markR3'))
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride + (50 + 8 * cb), dh, wh, blockStart blocks 3, wt_in⟩
      (if m + 1 < l then
        ⟨opIdx * microStride + (if nc then 31 else 30), dh, wh, blockStart blocks 3, wt_out⟩
      else
        ⟨(opIdx + 1) * microStride, dh, wh, 0, wt_out⟩)
      (10 * k + 80) := by
  intro prog blocks cb markR3' nc wt_in wt_out
  have hblen : blocks.length = if st.lib = [] then 9 else 10 := toBlocks_length l st t bm lm
  have hlen7 : 7 < blocks.length := by rw [hblen]; split_ifs <;> omega
  have h7_blk : blocks[7] = regBlockList l (st.regs 0) := by
    simpa [regBlock] using toBlocks_regBlock l st t bm lm 0
  have hb7_succ : blockStart blocks 8 = blockStart blocks 7 + 2 * l + 1 := by
    rw [blockStart_succ hlen7, h7_blk, regBlockList_length]
  have hk8 : blockStart blocks 8 ≤ k := hk_len
  set pos : ℕ := l - 1 - m
  have hpos_lt : pos < l := by omega
  set s0 : ℕ := 82 + 7 * cb
  set dBit : Bool := (st.regs 0).testBit m
  set sumBit : Bool := (dBit ^^ b) ^^ c
  have hnc_eq : nc = ((dBit && b) || (c && (dBit || b))) := by
    dsimp only [nc, carryBool, dBit]; rw [hc, hb]
    cases (st.regs 0).testBit m <;> cases b <;> cases c <;> decide
  set r0Fn : ℕ → Bool := fun j =>
    (if l - 1 - j < m then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j)
  set r0Fn1 : ℕ → Bool := fun j =>
    (if l - 1 - j < m + 1 then st.regs 0 + st.regs 3 else st.regs 0).testBit (l - 1 - j)
  set wt_sum := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' (m + 1) pos))
  set wt_clr := symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm markR3' (m + 1) l))
  have hfwd := run_fwdChain (k := k) (d := d) (h := h) (data := data) htot xData yAssign
    hop hop_eq (50 + 8 * cb) 4 (32 - cb)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (fun s hs _ _ wks stf hf => by
      have hcb : cb < 4 := by dsimp only [cb]; cases c <;> cases b <;> decide
      have hdiv : (50 + 8 * cb + s - 50) / 8 = cb := by omega
      have hmod : (50 + 8 * cb + s - 50) % 8 = s := by omega
      dsimp only [microStep]
      rw [fwdChain_none_of_ge 3 6 (50 + 8 * cb + s) _ (by omega)]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hdiv, hmod, hf])
    (addMidBlocks l st t bm lm markR3' m pos)
    (addMidBlocks_valid hl1 st t bm lm markR3' m pos) (a := 3)
    (by rw [addMidBlocks_length]; exact Nat.le_of_lt hlen7)
    (by rw [addMidBlocks_blockStart]; exact le_trans (blockStart_mono (by omega : 3 + 4 ≤ 8)) hk8)
    dh wh hdh hwh
  rw [addMidBlocks_blockStart, addMidBlocks_blockStart] at hfwd
  dsimp only at hfwd
  have hs0_eq : 50 + 8 * cb + (32 - cb) = s0 := by
    dsimp only [s0, cb]; cases c <;> cases b <;> decide
  rw [hs0_eq] at hfwd
  have hk1_b7 : blockStart blocks 7 < k + 1 := by omega
  have hk1_e : blockStart blocks 7 + 1 + 2 * pos < k + 1 := by omega
  have hk1_o : blockStart blocks 7 + 1 + (2 * pos + 1) < k + 1 := by omega
  have hst_s0 : microStep opIdx (symProg.getD opIdx .haltReject) s0
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_in ⟨blockStart blocks 7, hk1_b7⟩) =
      ⟨wt_in ⟨blockStart blocks 7, hk1_b7⟩, .stay, .stay, .right, .internal (s0 + 1)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]
    cases c <;> cases b <;> simp
  have hsim_s0 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := s0) (s' := s0 + 1)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_in hk1_b7 .stay .stay .right hst_s0 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 7 + 1) (by simp [stepHead]; omega)
  have hscan : ∀ i ≤ pos,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + (s0 + 1), dh, wh, blockStart blocks 7 + 1, wt_in⟩
        ⟨opIdx * microStride + (s0 + 1), dh, wh, blockStart blocks 7 + 1 + 2 * i, wt_in⟩
        (2 * i) := by
    intro i
    induction i with
    | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero]; exact Simulates.refl _
    | succ i' ihi =>
      intro hi'
      have hi_lt : i' < pos := by omega
      have hih := ihi (Nat.le_of_lt hi_lt)
      have hk1_ei : blockStart blocks 7 + 1 + 2 * i' < k + 1 := by omega
      have hk1_oi : blockStart blocks 7 + 1 + (2 * i' + 1) < k + 1 := by omega
      have hcell_oi : wt_in ⟨blockStart blocks 7 + 1 + (2 * i' + 1), hk1_oi⟩ = .zero := by
        dsimp only [wt_in]
        rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm markR3' m pos)
          (addMidBlocks_blockStart l st t bm lm markR3' m pos 7)
          (by rw [addMidBlocks_length]; exact hlen7)
          (addMidBlocks_getElem_r0 st t bm lm markR3' m pos hlen7)
          (by rw [mixBlockList_length]; omega) hk1_oi,
          mixBlockList_getElem_odd r0Fn pos (by omega), if_neg (by omega)]
      have hst_ei : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + 1)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
          (wt_in ⟨blockStart blocks 7 + 1 + 2 * i', hk1_ei⟩) =
          ⟨wt_in ⟨blockStart blocks 7 + 1 + 2 * i', hk1_ei⟩, .stay, .stay, .right,
            .internal (s0 + 2)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]
        cases c <;> cases b <;> simp
      have hsim_ei := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
        (s := s0 + 1) (s' := s0 + 2)
        (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
        (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
        wt_in hk1_ei .stay .stay .right hst_ei (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 7 + 1 + (2 * i' + 1)) (by simp [stepHead]; omega)
      have hst_oi : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + 2)
          (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .zero =
          ⟨.zero, .stay, .stay, .right, .internal (s0 + 1)⟩ := by
        rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]
        cases c <;> cases b <;> simp
      have hsim_oi := simStep_int_same (h := h) (data := data) htot xData yAssign hop
        (s := s0 + 2) (s' := s0 + 1)
        (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
        (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
        wt_in hk1_oi .zero hcell_oi .stay .stay .right hst_oi (dh := dh) (wh := wh) rfl rfl
        (kh' := blockStart blocks 7 + 1 + 2 * (i' + 1)) (by simp [stepHead]; omega)
      exact (hih.trans hsim_ei).trans hsim_oi
  have hscan_m := hscan pos le_rfl
  have hcell_e : wt_in ⟨blockStart blocks 7 + 1 + 2 * pos, hk1_e⟩ =
      if dBit then .one else .zero := by
    dsimp only [wt_in]
    rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm markR3' m pos)
      (addMidBlocks_blockStart l st t bm lm markR3' m pos 7)
      (by rw [addMidBlocks_length]; exact hlen7)
      (addMidBlocks_getElem_r0 st t bm lm markR3' m pos hlen7)
      (by rw [mixBlockList_length]; omega) hk1_e,
      mixBlockList_getElem_even r0Fn pos hpos_lt]
    have hm_eq : l - 1 - pos = m := by omega
    simp [r0Fn, hm_eq, dBit]
  have hcell_o : wt_in ⟨blockStart blocks 7 + 1 + (2 * pos + 1), hk1_o⟩ = .one := by
    dsimp only [wt_in]
    rw [symTapeOfList_block_cell blocks (addMidBlocks l st t bm lm markR3' m pos)
      (addMidBlocks_blockStart l st t bm lm markR3' m pos 7)
      (by rw [addMidBlocks_length]; exact hlen7)
      (addMidBlocks_getElem_r0 st t bm lm markR3' m pos hlen7)
      (by rw [mixBlockList_length]; omega) hk1_o,
      mixBlockList_getElem_odd r0Fn pos hpos_lt, if_pos rfl]
  have hst_s1 : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + 1)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (wt_in ⟨blockStart blocks 7 + 1 + 2 * pos, hk1_e⟩) =
      ⟨wt_in ⟨blockStart blocks 7 + 1 + 2 * pos, hk1_e⟩, .stay, .stay, .right,
        .internal (s0 + 2)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]; cases c <;> cases b <;> simp
  have hsim_s1 := simStep_int_keep (h := h) (data := data) htot xData yAssign hop
    (s := s0 + 1) (s' := s0 + 2)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_in hk1_e .stay .stay .right hst_s1 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 7 + 1 + (2 * pos + 1)) (by simp [stepHead]; omega)
  have hst_s2 : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + 2)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh) .one =
      ⟨.one, .stay, .stay, .left, .internal (s0 + 3)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]; cases c <;> cases b <;> simp
  have hsim_s2 := simStep_int_same (h := h) (data := data) htot xData yAssign hop
    (s := s0 + 2) (s' := s0 + 3)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    wt_in hk1_o .one hcell_o .stay .stay .left hst_s2 (dh := dh) (wh := wh) rfl rfl
    (kh' := blockStart blocks 7 + 1 + 2 * pos) (by simp [stepHead])
  have hst_s3 : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + 3)
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 + 1 + 2 * pos < k + 1 then
        wt_in ⟨blockStart blocks 7 + 1 + 2 * pos, hk1⟩ else .blank) =
      ⟨if sumBit then .one else .zero, .stay, .stay, .right,
        .internal (s0 + (if nc then 5 else 4))⟩ := by
    rw [hop_eq, dif_pos hk1_e, hcell_e, hnc_eq]
    rcases Bool.dichotomy ((st.regs 0).testBit m) with hd | hd
    · cases c <;> cases b <;> simp [microStep, fwdChain, s0, cb, sumBit, dBit, hd]
    · cases c <;> cases b <;> simp [microStep, fwdChain, s0, cb, sumBit, dBit, hd]
  have hmix_eq : mixBlockList l (fun j => if j = pos then sumBit else r0Fn j) pos =
      mixBlockList l r0Fn1 pos := by
    apply mixBlockList_congr
    · intro j _
      by_cases hj : j = pos
      · subst hj
        have hlt1 : l - 1 - pos < m + 1 := by omega
        have hm_eq : l - 1 - pos = m := by omega
        dsimp only [r0Fn1, sumBit, dBit]
        rw [if_pos rfl, if_pos hlt1, hm_eq, add_bit_testBit, hc, hb]
      · have hne : l - 1 - j ≠ m := by omega
        have hiff : (l - 1 - j < m + 1) ↔ (l - 1 - j < m) := by omega
        rw [if_neg hj]
        dsimp only [r0Fn, r0Fn1]
        simp only [hiff]
    · intro _ _; rfl
  have hupd_sum : (if hk1 : blockStart blocks 7 + 1 + 2 * pos < k + 1 then
      Function.update wt_in ⟨blockStart blocks 7 + 1 + 2 * pos, hk1⟩
        (if sumBit then .one else .zero) else wt_in) = wt_sum := by
    rw [dif_pos hk1_e]
    have hset := symTapeOfList_set_block_cell blocks (addMidBlocks l st t bm lm markR3' m pos)
      (if sumBit then .one else .zero) (idx := 7) (j := 2 * pos)
      (addMidBlocks_blockStart l st t bm lm markR3' m pos 7)
      (by rw [addMidBlocks_length]; exact hlen7)
      (addMidBlocks_getElem_r0 st t bm lm markR3' m pos hlen7)
      (by rw [mixBlockList_length]; omega)
      (by rw [mixBlockList_set_even r0Fn pos hpos_lt sumBit, hmix_eq]) hk1_e
    dsimp only [wt_in, wt_sum]
    rw [hset]
    rfl
  have hsim_s3 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := s0 + 3) (s' := s0 + (if nc then 5 else 4))
    (by dsimp only [s0, cb]; cases c <;> cases b <;> unfold microStride <;> decide)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> cases nc <;> unfold microStride <;> decide)
    wt_in wt_sum (if sumBit then .one else .zero) .stay .stay .right hst_s3
    (dh := dh) (wh := wh) rfl rfl (kh := blockStart blocks 7 + 1 + 2 * pos)
    (kh' := blockStart blocks 7 + 1 + (2 * pos + 1)) (by simp [stepHead]; omega) hupd_sum
  have hst_s4 : microStep opIdx (symProg.getD opIdx .haltReject) (s0 + (if nc then 5 else 4))
      (readEndmarkedTape xData d dh) (readEndmarkedTape yAssign k wh)
      (if hk1 : blockStart blocks 7 + 1 + (2 * pos + 1) < k + 1 then
        wt_sum ⟨blockStart blocks 7 + 1 + (2 * pos + 1), hk1⟩ else .blank) =
      ⟨.zero, .stay, .stay, .left, .internal (if nc then 111 else 110)⟩ := by
    rw [hop_eq]; dsimp only [microStep, fwdChain, s0, cb]
    cases c <;> cases b <;> cases nc <;> simp
  have hupd_clr : (if hk1 : blockStart blocks 7 + 1 + (2 * pos + 1) < k + 1 then
      Function.update wt_sum ⟨blockStart blocks 7 + 1 + (2 * pos + 1), hk1⟩ .zero
      else wt_sum) = wt_clr := by
    rw [dif_pos hk1_o]
    have hset := symTapeOfList_set_block_cell blocks
      (addMidBlocks l st t bm lm markR3' (m + 1) pos) .zero (idx := 7) (j := 2 * pos + 1)
      (addMidBlocks_blockStart l st t bm lm markR3' (m + 1) pos 7)
      (by rw [addMidBlocks_length]; exact hlen7)
      (addMidBlocks_getElem_r0 st t bm lm markR3' (m + 1) pos hlen7)
      (by rw [mixBlockList_length]; omega) (mixBlockList_clear_mark r0Fn1 hpos_lt) hk1_o
    dsimp only [wt_sum, wt_clr]
    rw [hset]
    congr 2
  have hsim_s4 := simStep_int (h := h) (data := data) htot xData yAssign hop
    (s := s0 + (if nc then 5 else 4)) (s' := if nc then 111 else 110)
    (by dsimp only [s0, cb]; cases c <;> cases b <;> cases nc <;> unfold microStride <;> decide)
    (by cases nc <;> unfold microStride <;> decide)
    wt_sum wt_clr .zero .stay .stay .left hst_s4 (dh := dh) (wh := wh) rfl rfl
    (kh := blockStart blocks 7 + 1 + (2 * pos + 1)) (kh' := blockStart blocks 7 + 1 + 2 * pos)
    (by simp [stepHead]) hupd_clr
  have htt := addR3ToR0_r0Step_tail (h := h) (data := data) htot xData yAssign
    hop hop1 hop_eq hl1 st t bm lm hdh hwh hk_len hm nc
  have hpre := (((((hfwd.trans hsim_s0).trans hscan_m).trans hsim_s1).trans hsim_s2).trans
    hsim_s3).trans hsim_s4
  have hm37 : blockStart (st.toBlocks l t bm lm) 3 ≤
      blockStart (st.toBlocks l t bm lm) 7 := blockStart_mono (by omega)
  have hm78 : blockStart (st.toBlocks l t bm lm) 7 ≤
      blockStart (st.toBlocks l t bm lm) 8 := blockStart_mono (by omega)
  have h34_le : blockStart (st.toBlocks l t bm lm) (3 + 4) ≤ k := by
    rw [show (3 + 4 : ℕ) = 7 by omega]; exact le_trans hm78 hk_len
  exact (hpre.trans htt).mono (by omega)

lemma run_addR3ToR0 {k d h : ℕ} {data : List Bool}
    (htot : symHdrLen k + d ≤ k) (xData yAssign : ℕ → Bool)
    {opIdx : ℕ} (hop : opIdx < symProgLen) (hop1 : opIdx + 1 < symProgLen)
    (hop_eq : symProg.getD opIdx .haltReject = .addR3ToR0)
    {l dh : ℕ} (hl1 : 1 ≤ l) (st : SymTMState) (t : Bool) (bm lm : Option ℕ)
    (hdh : dh ≤ d + 1) {wh : ℕ} (hwh : wh ≤ k + 1)
    (hk_len : blockStart (st.toBlocks l t bm lm) 8 ≤ k) :
    let prog : Fin k → Bool := fun idx => encodeSymProgBit k d h data idx.val
    let st' : SymTMState :=
      { st with regs := Function.update st.regs 0 ((st.regs 0 + st.regs 3) % 2 ^ l) }
    Simulates d k prog xData yAssign
      ⟨opIdx * microStride, dh, wh, 0, symTapeOfList k (flattenBlocks (st.toBlocks l t bm lm))⟩
      ⟨(opIdx + 1) * microStride, dh, wh, 0,
        symTapeOfList k (flattenBlocks (st'.toBlocks l t bm lm))⟩
      (8 * k + 60 + l * (16 * k + 130)) := by
  intro prog st'
  set blocks := st.toBlocks l t bm lm
  have hpre := addR3ToR0_preamble (h := h) (data := data) htot xData yAssign hop
    hop_eq hl1 st t bm lm hdh hwh hk_len
  have hc0 : carryBool (st.regs 0) (st.regs 3) 0 = false := rfl
  have hloop : ∀ m ≤ l - 1,
      Simulates d k prog xData yAssign
        ⟨opIdx * microStride + 30, dh, wh, blockStart blocks 3,
          symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm (l - 1) 0 (l - 1)))⟩
        ⟨opIdx * microStride + (if carryBool (st.regs 0) (st.regs 3) m then 31 else 30),
          dh, wh, blockStart blocks 3,
          symTapeOfList k (flattenBlocks (addMidBlocks l st t bm lm (l - 1 - m) m (l - 1 - m)))⟩
        (m * (16 * k + 130)) := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [hc0, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_mul]
      exact Simulates.refl _
    | succ m' ihm =>
      intro hm'
      have hm'_lt : m' < l := by omega
      have hm'1_lt : m' + 1 < l := by omega
      have h0 := ihm (by omega)
      have hr3 := addR3ToR0_r3Step (h := h) (data := data) htot xData yAssign hop
        hop_eq hl1 st t bm lm hdh hwh hk_len hm'_lt
        (carryBool (st.regs 0) (st.regs 3) m') ((st.regs 3).testBit m') rfl
      have hr0 := addR3ToR0_r0Step (h := h) (data := data) htot xData yAssign hop hop1
        hop_eq hl1 st t bm lm hdh hwh hk_len hm'_lt
        (carryBool (st.regs 0) (st.regs 3) m') ((st.regs 3).testBit m') rfl rfl
      simp only [show m' + 1 < l ↔ True from iff_true_intro hm'1_lt, ↓reduceIte] at hr0 hr3
      have hstep := (h0.trans hr3).trans hr0
      have heq : m' * (16 * k + 130) + (6 * k + 50) + (10 * k + 80) =
          (m' + 1) * (16 * k + 130) := by
        rw [Nat.succ_mul m' (16 * k + 130)]; omega
      rw [heq] at hstep
      exact hstep
  have hl' := hloop (l - 1) le_rfl
  have hl1_lt : l - 1 < l := by omega
  have hl_succ : l - 1 + 1 = l := by omega
  have hr3 := addR3ToR0_r3Step (h := h) (data := data) htot xData yAssign hop
    hop_eq hl1 st t bm lm hdh hwh hk_len hl1_lt
    (carryBool (st.regs 0) (st.regs 3) (l - 1)) ((st.regs 3).testBit (l - 1)) rfl
  have hr0 := addR3ToR0_r0Step (h := h) (data := data) htot xData yAssign hop hop1
    hop_eq hl1 st t bm lm hdh hwh hk_len hl1_lt
    (carryBool (st.regs 0) (st.regs 3) (l - 1)) ((st.regs 3).testBit (l - 1)) rfl rfl
  have h_nlt : (l - 1 + 1 < l) ↔ False := iff_false_intro (by omega)
  have hfin_end :
      addMidBlocks l st t bm lm l (l - 1 + 1) l = st'.toBlocks l t bm lm := by
    rw [hl_succ, addMidBlocks_eq_toBlocks]
  simp only [h_nlt, ↓reduceIte] at hr3 hr0
  rw [hfin_end] at hr0
  have htot_sim := ((hpre.trans hl').trans hr3).trans hr0
  have hmul : (l - 1) * (16 * k + 130) + (6 * k + 50) + (10 * k + 80) =
      l * (16 * k + 130) := by
    have h1 : (l - 1 + 1) * (16 * k + 130) = (l - 1) * (16 * k + 130) + (16 * k + 130) :=
      Nat.succ_mul _ _
    rw [hl_succ] at h1
    omega
  exact htot_sim.mono (by omega)

end Superlinear.CompressionBridge
