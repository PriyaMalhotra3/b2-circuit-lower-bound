# Line-by-line guide to the 3-file TCB (trusted computing base)

In formal verification, Lean's kernel checks every step of the proof mechanically, so you do not need to read the 619,581-line proof body. What still requires human review is the TCB (trusted computing base): the ~300 lines of Lean specification that define what the theorem actually says.

This guide lets you audit those lines top-down, even if you do not write Lean regularly. Every code block is copied verbatim from the source file with a link to its exact line range, paired with a `| Code | Line | Meaning |` table so you can trace every branch (`if`/`else`/`match`) yourself instead of relying on a summary.

## What you are checking

Four questions cover the entire specification:

1. **[FinalTheorem.lean#L39-L50](superlinear_lean/Superlinear/FinalTheorem.lean#L39-L50):** Does the headline theorem state the eventual bound `(1 / 10) N sqrt(log_2 N)` with real division, base-2 logarithm, square root, strict `<`, and no extra hypotheses?
2. **[Circuits.lean#L52-L87](model_transfer_lean/ModelTransfer/Circuits.lean#L52-L87):** Does `B2Circuit` define standard full-`B_2` circuits honestly, and can it compute every Boolean function on `N ≥ 1` bits?
3. **[Spec.lean#L39-L233](superlinear_lean/Superlinear/Spec.lean#L39-L233):** Does `verifierAccepts` run in deterministic polynomial time with a polynomial witness bound?
4. **[Spec.lean#L237-L251](superlinear_lean/Superlinear/Spec.lean#L237-L251):** Does `L_NP` simply check whether an accepted witness exists, with no hidden advice or oracle?

<details>
<summary><strong>Quick Lean 4 syntax cheat sheet</strong> (click to expand if you don't read Lean regularly)</summary>

| Lean syntax | Meaning |
| --- | --- |
| `ℕ`, `ℝ`, `Bool`, `List Bool` | Natural numbers (`0, 1, 2, ...`), real numbers, `{false, true}`, finite bitstrings `{0, 1}*`. |
| `Fin k` | The set `{0, 1, ..., k - 1}` (an integer `i.val` paired with a proof that `i.val < k`). |
| `Fin n → Bool` | A function from `{0, ..., n - 1}` to `{false, true}`, i.e., a length-`n` bitstring `{0, 1}^n`. |
| `Option α` | Either `some x` (a valid result `x : α`) or `none` (invalid / rejected). |
| `⟨a, b⟩` | Constructs a record, tuple, or `Fin` value `(value, in-bounds proof)`. |
| `by omega` / `Nat.lt_of_lt_of_le ...` | Machine-checked proof terms showing an index is in bounds. Erased at runtime; they do not affect computation. |
| `termination_by ...` / `decreasing_by ...` | Proofs that a recursive function terminates. Erased at runtime; ensures every definition is total. |
| `letI := Classical.propDecidable` / `decide (...)` | Converts a mathematical proposition (such as `∃ w, ...`) into a `Bool` definitionally. Does not add an oracle or change which inputs are accepted. |
| `Function.update f i val` | Returns function `f` with entry `i` overwritten to `val` (used to write one cell on the work tape). |
| `w.getD j false` | Returns element `j` of list `w`, or `false` if `j ≥ w.length` ("get with default"; in `Spec.lean`, `readEndmarkedTape` only queries `0 ≤ pos - 1 < w.length`). |

</details>

---

## Part 1: The headline theorem statement ([FinalTheorem.lean#L39-L50](superlinear_lean/Superlinear/FinalTheorem.lean#L39-L50))

From `FinalTheorem.lean` (the actual proved theorem, with zero `sorry`):

```lean
theorem np_superlinear_b2_lower_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) :=
  main_contradiction_from_bridges
    ComputationBridge.computationLangs
    GeometryBridge.geometryBridgeProp_proved
    WalksBridge.walksBridgeProp_proved
    CompressionBridge.compressionDiagBridgeProp_proved
    ComputationBridge.transferBridgeProp_proved
    ComputationBridge.programsFitInL_proved
```

> **In plain English:** For all sufficiently large input lengths `N`, **every** full-`B_2` circuit `C` that correctly computes `L_NP` on all `2^N` inputs must have strictly more than `(1 / 10) N sqrt(log_2 N)` gates (equivalently, no circuit of size `≤ (1 / 10) N sqrt(log_2 N)` can compute `L_NP` at any large `N`).

| Code | Line | Meaning |
| --- | --- | --- |
| `∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →` | [FinalTheorem.lean L40](superlinear_lean/Superlinear/FinalTheorem.lean#L40) | There exists a finite threshold `N₀` such that the conclusion holds at **every** input length `N ≥ N₀` (eventual, not merely infinitely often). `N₀` is purely existential and not computed explicitly. |
| `∀ C : ModelTransfer.B2Circuit N,` | [FinalTheorem.lean L41](superlinear_lean/Superlinear/FinalTheorem.lean#L41) | For every nonuniform full-`B_2` circuit on `N` input bits (the witness is not an input wire; circuits at different `N` need not be related). |
| `(∀ x : Fin N → Bool, C.eval x = L_NP N x) →` | [FinalTheorem.lean L42](superlinear_lean/Superlinear/FinalTheorem.lean#L42) | Assuming `C` agrees with `L_NP N` on all `2^N` inputs. |
| `(1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ)` | [FinalTheorem.lean L43](superlinear_lean/Superlinear/FinalTheorem.lean#L43) | Real-number arithmetic (`1 / 10 = 0.1`, not truncated natural-number division `0`), Mathlib's base-2 logarithm `Real.logb 2`, Mathlib's square root `Real.sqrt`, and strict `<`. |
| `main_contradiction_from_bridges ...` | [FinalTheorem.lean L44-L50](superlinear_lean/Superlinear/FinalTheorem.lean#L44-L50) | This is the **proof body** (everything after `:=`): it combines all five independently proved parts of the argument (geometry, walks, compression/diagonalization, model transfer, and program compilation) to close the proof with zero remaining assumptions. Lean's kernel checks all five proofs, so you do not need to audit them here (see [OVERVIEW.md](../OVERVIEW.md) or [PROOF_GUIDE.md](PROOF_GUIDE.md) for how they fit together). |

Only two custom definitions appear in the statement (before `:=`): **`ModelTransfer.B2Circuit`** (explained in Part 2 below) and **`Superlinear.L_NP`** (explained in Part 3 below). Everything else (`ℕ`, `ℝ`, `Fin`, `Real.sqrt`, `Real.logb`) comes from Lean 4 and Mathlib.

**Why does [Challenge.lean](superlinear_lean/Challenge.lean#L50-L55) also exist?** Each package includes a separate `Challenge.lean` file listing the target statements (with `sorry`) as a frozen lockfile so no one can accidentally weaken a theorem statement while working on the proof. `./lean/verify.sh` pins its SHA-256 hash and checks that `FinalTheorem.lean` matches it word-for-word; the proof never imports `Challenge.lean`, and once you read `FinalTheorem.lean` above you do not need to read `Challenge.lean`.

---

## Part 2: Full-`B_2` circuits ([Circuits.lean](model_transfer_lean/ModelTransfer/Circuits.lean#L52-L87), lines 52-87)

`Circuits.lean` has 189 lines total, but only lines 52-87 enter the TCB. Lines 1-50 and 89-189 are internal helpers (`vecConcat`, `packParams`, and multilinear polynomial folding used inside the proof's `T4`-`T5` bridge) and are not referenced by the headline theorem statement.

### Block 2a: Gates and circuit structure ([Circuits.lean#L52-L63](model_transfer_lean/ModelTransfer/Circuits.lean#L52-L63))

```lean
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
```

| Code | Line | Meaning |
| --- | --- | --- |
| `structure B2Gate (k : ℕ)` | [L53-L56](model_transfer_lean/ModelTransfer/Circuits.lean#L53-L56) | A single gate takes two wire indices `in1, in2 ∈ {0, ..., k - 1}` (`Fin k`) and an arbitrary function `tt : {false, true}^2 → {false, true}` (all 16 binary truth tables, including AND, OR, XOR, NOT-of-one-input, and constants). |
| `structure B2Circuit (n : ℕ)` / `numGates` | [L60-L61](model_transfer_lean/ModelTransfer/Circuits.lean#L60-L61) | A circuit on `n` input bits declares its gate count `numGates : ℕ`. |
| `gates : (g : Fin numGates) → B2Gate (n + g.val)` | [L62](model_transfer_lean/ModelTransfer/Circuits.lean#L62) | Wires `0 .. n - 1` are inputs and gate `g` defines wire `n + g`. Requiring `in1, in2 < n + g` guarantees every gate reads only strictly earlier wires (no cycles). |
| `out : Fin (n + numGates)` | [L63](model_transfer_lean/ModelTransfer/Circuits.lean#L63) | Selects one output wire from `{0, ..., n + numGates - 1}`. |

### Block 2b: Evaluation ([Circuits.lean#L65-L87](model_transfer_lean/ModelTransfer/Circuits.lean#L65-L87))

```lean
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
```

| Code | Line | Meaning |
| --- | --- | --- |
| `def B2Circuit.evalWire ... : Fin (n + C.numGates) → Bool` | [L66-L68](model_transfer_lean/ModelTransfer/Circuits.lean#L66-L68) | Given circuit `C`, input `x : {0, 1}^n`, and wire index `w ∈ {0, ..., n + C.numGates - 1}`, return that wire's Boolean value. |
| `if hlt : w < n then x ⟨w, hlt⟩` | [L69](model_transfer_lean/ModelTransfer/Circuits.lean#L69) | If `w < n`, return input bit `x[w]`. |
| `let g := ⟨w - n, ...⟩; let gate := C.gates g` | [L70-L72](model_transfer_lean/ModelTransfer/Circuits.lean#L70-L72) | Otherwise `w ≥ n`; look up gate `g = w - n`. |
| `let a := ...; let b := ...; gate.tt a b` | [L73-L75](model_transfer_lean/ModelTransfer/Circuits.lean#L73-L75) | Recursively evaluate `gate.in1` into `a` and `gate.in2` into `b`, then apply `gate.tt`. |
| `termination_by w => w.val` / `decreasing_by ...` | [L76-L83](model_transfer_lean/ModelTransfer/Circuits.lean#L76-L83) | Proofs that both recursive calls use wire indices strictly smaller than `w` (`gate.in1.val < n + (w - n) = w`, and similarly for `in2`), confirming evaluation runs on a finite DAG (directed acyclic graph). |
| `def B2Circuit.eval ... := C.evalWire x C.out` | [L86-L87](model_transfer_lean/ModelTransfer/Circuits.lean#L86-L87) | Returns the value on the designated output wire `C.out`. |

### Points to verify in Part 2

- **Fan-out, repeated inputs, unary/constant gates, and projections:** Any number of later gates can reuse the same earlier wire (unrestricted fan-out); `in1 = in2` is allowed; `tt` can ignore one or both inputs (giving NOT and constants); and `out` can be `< n` (0-gate projection).
- **Output negation and constant output wires:** Counting them as 1 gate changes minimum circuit size by at most `±1`, which is negligible compared to `(1/10) N sqrt(log_2 N)`.
- **Every Boolean function is computable (the statement is not vacuously true):** The theorem says *"for every circuit `C` computing `L_NP`, `C.numGates > ...`."* If a bug in `B2Circuit` prevented circuits from computing `L_NP` at all, that implication would be trivially ("vacuously") true. For every `N ≥ 1`, every Boolean function `f : {0, 1}^N → {0, 1}` can be built as a `B2Circuit N` (for `N = 0`, `B2Gate 0` is empty, which does not matter since the theorem holds for all `N ≥ N₀` covering large `N ≥ 1`).

---

## Part 3: The explicit NP language `L_NP` ([Spec.lean](superlinear_lean/Superlinear/Spec.lean), lines 39-251)

**Why check `Spec.lean` carefully?** Proving a superlinear (or even exponential) circuit lower bound for an arbitrary or exponential-time language is already elementary by Shannon counting (almost every Boolean function on `N` bits requires exponential circuits). The theorem is nontrivial only because `L_NP` belongs to NP: every accepted input has a polynomial-length witness that a deterministic polynomial-time verifier accepts.

```text
Input x (N bits):  [ 1^v 0 | 48v transition entries | 0...0 ] [ M data bits ]
                   |<----------- r = floor(sqrt N) ---------->|<-- M = N-r -->|
Witness w (<= (N+2)^500 bits)  -->  3-tape deterministic TM, <= (N+2)^10000 steps
```

### Block 3a: Resource bounds and input split ([Spec.lean#L39-L53](superlinear_lean/Superlinear/Spec.lean#L39-L53))

```lean
/-- Witness length bound `W(N) = (N + 2)^500` (`proof.md ## Lang`). -/
def W_bound (N : ℕ) : ℕ :=
  (N + 2) ^ 500

/-- Step clock bound `T(N) = (N + 2)^10000` (`proof.md ## Lang`). -/
def T_bound (N : ℕ) : ℕ :=
  (N + 2) ^ 10000

/-- Program prefix length `r = ⌊√N⌋` (`proof.md ## Lang`). -/
def progPrefixLen (N : ℕ) : ℕ :=
  Nat.sqrt N

/-- Data suffix length `M = N - ⌊√N⌋` (`proof.md ## Lang`). -/
def dataLen (N : ℕ) : ℕ :=
  N - progPrefixLen N
```

| Code | Line | Meaning |
| --- | --- | --- |
| `def W_bound (N : ℕ) := (N + 2) ^ 500` | [L40-L41](superlinear_lean/Superlinear/Spec.lean#L40-L41) | Maximum allowed witness length `(N + 2)^500`. |
| `def T_bound (N : ℕ) := (N + 2) ^ 10000` | [L44-L45](superlinear_lean/Superlinear/Spec.lean#L44-L45) | Maximum number of machine transitions `(N + 2)^10000`. |
| `def progPrefixLen (N : ℕ) := Nat.sqrt N` | [L48-L49](superlinear_lean/Superlinear/Spec.lean#L48-L49) | First `r = ⌊√N⌋` bits of the input encode a verifier program (`Nat.sqrt` is integer floor square root). |
| `def dataLen (N : ℕ) := N - progPrefixLen N` | [L52-L53](superlinear_lean/Superlinear/Spec.lean#L52-L53) | Remaining `M = N - r` bits of the input are the data fed to that program. |

**Note:** The exponents `500` and `10000` are large fixed constants chosen for headroom (so the formalization does not have to optimize Turing-machine constants); both bounds remain strictly polynomial in `N`.

### Block 3b: Finite tape alphabets and 2-bit decoders ([Spec.lean#L55-L127](superlinear_lean/Superlinear/Spec.lean#L55-L127))

<details>
<summary>Show verbatim Lean (Spec.lean L55-L127: 73 lines of routine alphabet and bit-decoder definitions)</summary>

```lean
/-- Endmarked binary tape alphabet (`leftEnd`, `bit0`, `bit1`, `rightEnd`). -/
inductive TapeSym : Type
  | leftEnd
  | bit0
  | bit1
  | rightEnd
  deriving DecidableEq, Repr

/-- Work tape alphabet (`blank`, `zero`, `one`). -/
inductive WorkSym : Type
  | blank
  | zero
  | one
  deriving DecidableEq, Repr

/-- Head move direction (`left`, `stay`, `right`). -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Decode a 2-bit big-endian pair into a `WorkSym` (`00=blank, 01=0, 10=1; 11=none`). -/
def decodeWorkSym : Bool → Bool → Option WorkSym
  | false, false => some WorkSym.blank
  | false, true => some WorkSym.zero
  | true, false => some WorkSym.one
  | true, true => none

/-- Decode a 2-bit big-endian pair into a `TapeMove` (`00=left, 01=stay, 10=right; 11=none`). -/
def decodeTapeMove : Bool → Bool → Option TapeMove
  | false, false => some TapeMove.left
  | false, true => some TapeMove.stay
  | true, false => some TapeMove.right
  | true, true => none

/-- Read a big-endian unsigned natural number from a slice `f[off .. off + len)`. -/
def readBigEndian (len : ℕ) (f : ℕ → Bool) (off : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | len' + 1 =>
    let tail := readBigEndian len' f (off + 1)
    (if f off then 2 ^ len' else 0) + tail

/-- Bit width `⌈log₂(v + 2)⌉` for next-state indices in `{0, ..., v + 1}`. -/
def stateBitWidth (v : ℕ) : ℕ :=
  Nat.clog 2 (v + 2)

/-- Bit width of one transition entry (`2 + 6 + ⌈log₂(v + 2)⌉`). -/
def transEntryWidth (v : ℕ) : ℕ :=
  8 + stateBitWidth v

/-- Lexicographic ordinal `0 .. 47` of `(dataSym, witnessSym, workSym)`. -/
def tapeSymOrd : TapeSym → ℕ
  | TapeSym.leftEnd => 0
  | TapeSym.bit0 => 1
  | TapeSym.bit1 => 2
  | TapeSym.rightEnd => 3

/-- Lexicographic ordinal `0 .. 2` of `WorkSym`. -/
def workSymOrd : WorkSym → ℕ
  | WorkSym.blank => 0
  | WorkSym.zero => 1
  | WorkSym.one => 2

/-- Decoded transition entry. -/
structure TransEntry where
  writeWork : WorkSym
  moveData : TapeMove
  moveWit : TapeMove
  moveWork : TapeMove
  nextState : ℕ
  deriving DecidableEq, Repr
```

</details>

| Code | Line | Meaning |
| --- | --- | --- |
| `inductive TapeSym` / `WorkSym` / `TapeMove` | [L56-L75](superlinear_lean/Superlinear/Spec.lean#L56-L75) | Finite types for the 3-tape machine: `TapeSym` (4 symbols: left marker, `0`, `1`, right marker), `WorkSym` (3 symbols: blank, `0`, `1`), and `TapeMove` (left, stay, right). |
| `decodeWorkSym` / `decodeTapeMove` | [L78-L89](superlinear_lean/Superlinear/Spec.lean#L78-L89) | Decodes 2-bit pairs into a work symbol or head move (`00, 01, 10` map to the 3 constructors; `11` returns `none`, which rejects). |
| `def readBigEndian (len : ℕ) (f : ℕ → Bool) (off : ℕ)` | [L92-L97](superlinear_lean/Superlinear/Spec.lean#L92-L97) | Reads `len` bits starting at offset `off` in standard left-to-right binary ("big-endian" means the first bit carries the largest place value `2^(len - 1)` and the last bit carries `2^0 = 1`; e.g., `1, 0, 1` decodes to `1·4 + 0·2 + 1·1 = 5`). |
| `stateBitWidth` / `transEntryWidth` | [L100-L105](superlinear_lean/Superlinear/Spec.lean#L100-L105) | `stateBitWidth v = ⌈log₂(v + 2)⌉` (`Nat.clog 2`) is the bit width for a next-state index in `{0, ..., v + 1}`. `transEntryWidth v` adds 8 bits (2 for `writeWork` + 2 each for the three moves). |
| `tapeSymOrd` / `workSymOrd` | [L108-L118](superlinear_lean/Superlinear/Spec.lean#L108-L118) | Assigns integers `0..3` to `TapeSym` and `0..2` to `WorkSym`. *(Note: the doc-comment at `L107` mentions `0 .. 47` because there are `4 × 4 × 3 = 48` triples `(dataSym, witnessSym, workSym)`, indexed `0..47`; `readTransEntry` at `L153` combines them as `12·ord(ds) + 3·ord(ws) + ord(wks)`.)* |
| `structure TransEntry` | [L121-L127](superlinear_lean/Superlinear/Spec.lean#L121-L127) | The decoded result of one table lookup: work symbol to write, three head moves, and `nextState : ℕ`. |

### Block 3c: Program header parsing ([Spec.lean#L129-L148](superlinear_lean/Superlinear/Spec.lean#L129-L148))

```lean
/-- Count leading `true` bits starting at index `0` inside `Fin r`. -/
def countLeadingOnes {r : ℕ} (prog : Fin r → Bool) (idx : ℕ) : ℕ :=
  if h : idx < r then
    if prog ⟨idx, h⟩ then 1 + countLeadingOnes prog (idx + 1) else 0
  else 0
termination_by r - idx

/-- Parsed universal verifier program header `v` from `1^v 0` + `48v` entries + trailing `0`s. -/
def parseProgHeader {r : ℕ} (prog : Fin r → Bool) : Option ℕ :=
  let v := countLeadingOnes prog 0
  if 1 ≤ v then
    let hdr := v + 1
    let tblBits := 48 * v * transEntryWidth v
    let tot := hdr + tblBits
    if tot ≤ r then
      if ∀ idx : Fin r, tot ≤ idx.val → prog idx = false then
        some v
      else none
    else none
  else none
```

| Code | Line | Meaning |
| --- | --- | --- |
| `def countLeadingOnes ...` | [L130-L134](superlinear_lean/Superlinear/Spec.lean#L130-L134) | Counts consecutive `1` (`true`) bits from index `idx`, stopping at the first `0` or end of `prog`. `termination_by r - idx` proves termination. |
| `let v := countLeadingOnes prog 0` | [L138](superlinear_lean/Superlinear/Spec.lean#L138) | Reads the number of nonhalting states `v` from the leading run of `1`s. |
| `if 1 ≤ v then ... else none` | [L139](superlinear_lean/Superlinear/Spec.lean#L139), [L148](superlinear_lean/Superlinear/Spec.lean#L148) | Rejects (`none`) if `v = 0` (must have at least one nonhalting state). |
| `let hdr := v + 1; tblBits := ...; tot := hdr + tblBits` | [L140-L142](superlinear_lean/Superlinear/Spec.lean#L140-L142) | Computes total expected bit length: `v` leading `1`s, one terminating `0`, and `48v` transition entries. |
| `if tot ≤ r then ... else none` | [L143](superlinear_lean/Superlinear/Spec.lean#L143), [L147](superlinear_lean/Superlinear/Spec.lean#L147) | Rejects if the prefix is too short (`v + 1 ≤ tot ≤ r` also guarantees bit `v` exists and is `0`, since `countLeadingOnes` stopped there). |
| `if ∀ idx : Fin r, tot ≤ idx.val → prog idx = false` | [L144-L146](superlinear_lean/Superlinear/Spec.lean#L144-L146) | Requires every trailing bit at index `≥ tot` to be `0`; if so, returns `some v`, else `none`. |

**Points to verify:** Parsing inspects each of the `r = ⌊√N⌋` prefix bits at most twice, so it runs in deterministic `O(√N)` time. (Lean accepts `if ∀ idx : Fin r, ...` directly because `Fin r` is finite and `Bool` equality is decidable.)

### Block 3d: Transition lookup and tape primitives ([Spec.lean#L150-L184](superlinear_lean/Superlinear/Spec.lean#L150-L184))

<details>
<summary>Show verbatim Lean (Spec.lean L150-L184: 35 lines of routine table-indexing and head-stepping helpers)</summary>

```lean
/-- Read one transition entry for state `q < v` and scanned symbols `(ds, ws, wks)` from `prog`. -/
def readTransEntry {r : ℕ} (prog : Fin r → Bool) (v q : ℕ)
    (ds ws : TapeSym) (wks : WorkSym) : Option TransEntry :=
  let entIdx := q * 48 + tapeSymOrd ds * 12 + tapeSymOrd ws * 3 + workSymOrd wks
  let ew := transEntryWidth v
  let off := v + 1 + entIdx * ew
  let f : ℕ → Bool := fun k => if hk : k < r then prog ⟨k, hk⟩ else false
  match decodeWorkSym (f off) (f (off + 1)),
        decodeTapeMove (f (off + 2)) (f (off + 3)),
        decodeTapeMove (f (off + 4)) (f (off + 5)),
        decodeTapeMove (f (off + 6)) (f (off + 7)) with
  | some ww, some md, some mw, some mk =>
    let ns := readBigEndian (stateBitWidth v) f (off + 8)
    if ns < v + 2 then some ⟨ww, md, mw, mk, ns⟩ else none
  | _, _, _, _ => none

/-- Step a bounded tape head on `0 .. maxPos` rejecting on boundary overrun. -/
def stepHead (pos maxPos : ℕ) : TapeMove → Option ℕ
  | TapeMove.left => if pos = 0 then none else some (pos - 1)
  | TapeMove.stay => some pos
  | TapeMove.right => if pos < maxPos then some (pos + 1) else none

/-- Read symbol on an endmarked bit tape of length `m` at position `pos ∈ [0, m + 1]`. -/
def readEndmarkedTape (bits : ℕ → Bool) (m pos : ℕ) : TapeSym :=
  if pos = 0 then TapeSym.leftEnd
  else if pos ≤ m then if bits (pos - 1) then TapeSym.bit1 else TapeSym.bit0
  else TapeSym.rightEnd

/-- Machine configuration during execution (`1`-indexed work cell `1` mapped to index `0`). -/
structure VMConfig (T : ℕ) where
  state : ℕ
  dataHead : ℕ
  witHead : ℕ
  workHead : ℕ
  workTape : Fin (T + 1) → WorkSym
```

</details>

| Code | Line | Meaning |
| --- | --- | --- |
| `let entIdx := q * 48 + tapeSymOrd ds * 12 + ...` | [L153](superlinear_lean/Superlinear/Spec.lean#L153) | Zero-based entry index. Since `0 ≤ 12·ord(ds) + 3·ord(ws) + ord(wks) ≤ 47`, entries do not overlap for distinct `(q, ds, ws, wks)` with `q < v`. |
| `let ew := ...; let off := v + 1 + entIdx * ew` | [L154-L155](superlinear_lean/Superlinear/Spec.lean#L154-L155) | Entry bit width `ew` and starting bit offset immediately after the `1^v 0` header. |
| `let f := fun k => if hk : k < r then prog ⟨k, hk⟩ else false` | [L156](superlinear_lean/Superlinear/Spec.lean#L156) | Reads bit `k` of `prog` (or `false` if out of bounds; `parseProgHeader` already guaranteed valid entries lie inside `r` for every `q < v`, which `runVM` checks at `L192`). |
| `match decodeWorkSym ..., decodeTapeMove ...` | [L157-L160](superlinear_lean/Superlinear/Spec.lean#L157-L160), [L164](superlinear_lean/Superlinear/Spec.lean#L164) | Decodes bits `off..off+7` into work symbol `ww` and three moves `md, mw, mk`. Any `11` pair returns `none`. |
| `let ns := readBigEndian ...; if ns < v + 2` | [L161-L163](superlinear_lean/Superlinear/Spec.lean#L161-L163) | Reads the next `stateBitWidth v` bits as a big-endian number `ns`. Accepts if `ns < v + 2` (`v` accepts, `v + 1` rejects, `< v` continues); else `none`. |
| `def stepHead (pos maxPos : ℕ) : TapeMove → Option ℕ` | [L167-L170](superlinear_lean/Superlinear/Spec.lean#L167-L170) | Moves left (rejecting at `0`), stays put, or moves right (rejecting at `maxPos`). |
| `def readEndmarkedTape (bits : ℕ → Bool) (m pos : ℕ)` | [L173-L176](superlinear_lean/Superlinear/Spec.lean#L173-L176) | Maps position `0` to `leftEnd`, `1 .. m` to `bits (pos - 1)`, and `> m` (in particular `m + 1`) to `rightEnd`. |
| `structure VMConfig (T : ℕ)` | [L179-L184](superlinear_lean/Superlinear/Spec.lean#L179-L184) | Current state, three head positions, and a finite work tape of `T + 1` cells (`Fin (T + 1) → WorkSym`). |

### Block 3e: Bounded deterministic execution `runVM` ([Spec.lean#L186-L213](superlinear_lean/Superlinear/Spec.lean#L186-L213))

```lean
/-- Execute at most `rem` steps of the universal verifier from `cfg`, returning `true` iff it
reaches accepting state `v` without rejecting or exceeding `rem` transitions. -/
def runVM {r T : ℕ} (prog : Fin r → Bool) (v : ℕ) (dataBits : ℕ → Bool) (M : ℕ)
    (witBits : ℕ → Bool) (wLen : ℕ) (rem : ℕ) (cfg : VMConfig T) : Bool :=
  if cfg.state = v then true
  else if cfg.state = v + 1 then false
  else if cfg.state < v then
    match rem with
    | 0 => false
    | rem' + 1 =>
      let ds := readEndmarkedTape dataBits M cfg.dataHead
      let ws := readEndmarkedTape witBits wLen cfg.witHead
      let wks :=
        if hk : cfg.workHead < T + 1 then cfg.workTape ⟨cfg.workHead, hk⟩ else WorkSym.blank
      match readTransEntry prog v cfg.state ds ws wks with
      | none => false
      | some tr =>
        match stepHead cfg.dataHead (M + 1) tr.moveData,
              stepHead cfg.witHead (wLen + 1) tr.moveWit,
              stepHead cfg.workHead T tr.moveWork with
        | some dh', some wh', some kh' =>
          let wt' :=
            if hk : cfg.workHead < T + 1 then
              Function.update cfg.workTape ⟨cfg.workHead, hk⟩ tr.writeWork
            else cfg.workTape
          runVM prog v dataBits M witBits wLen rem' ⟨tr.nextState, dh', wh', kh', wt'⟩
        | _, _, _ => false
  else false
```

| Code | Line | Meaning |
| --- | --- | --- |
| `if cfg.state = v then true` | [L190](superlinear_lean/Superlinear/Spec.lean#L190) | Halt and accept (`true`). |
| `else if cfg.state = v + 1 then false` | [L191](superlinear_lean/Superlinear/Spec.lean#L191) | Halt and reject (`false`). |
| `else if cfg.state < v` / `else false` | [L192](superlinear_lean/Superlinear/Spec.lean#L192), [L213](superlinear_lean/Superlinear/Spec.lean#L213) | Continue only for nonhalting states `< v`; reject otherwise. |
| `match rem with \| 0 => false \| rem' + 1 =>` | [L193-L195](superlinear_lean/Superlinear/Spec.lean#L193-L195) | Reject if out of steps; otherwise consume one step. |
| `let ds / ws / wks` | [L196-L199](superlinear_lean/Superlinear/Spec.lean#L196-L199) | Read the three currently scanned tape symbols (data, witness, work). |
| `match readTransEntry ...` | [L200-L202](superlinear_lean/Superlinear/Spec.lean#L200-L202) | Look up the transition entry; reject on `none`. |
| `match stepHead ...` | [L203-L206](superlinear_lean/Superlinear/Spec.lean#L203-L206), [L212](superlinear_lean/Superlinear/Spec.lean#L212) | Move all three heads within `[0, M + 1]`, `[0, wLen + 1]`, `[0, T]`; reject on overrun. |
| `let wt' := Function.update ...` | [L207-L210](superlinear_lean/Superlinear/Spec.lean#L207-L210) | Write `tr.writeWork` at the old `workHead`. |
| `runVM ... rem' ⟨tr.nextState, dh', wh', kh', wt'⟩` | [L211](superlinear_lean/Superlinear/Spec.lean#L211) | Recurse with `rem'` and updated state/heads/tape. |

**Points to verify:**
- `rem` strictly decreases by `1` on every recursive call, starting from `T(N) = (N + 2)^10000`, so at most `(N + 2)^10000` transitions run.
- Because `L190` checks `cfg.state = v` before `L193` checks `rem = 0`, reaching the accepting state on transition `T(N)` counts as accepting.
- The `else WorkSym.blank` (`L199`) and `else cfg.workTape` (`L210`) branches are unreachable dead code: `cfg0` starts at `workHead = 0` and `stepHead cfg.workHead T` strictly enforces `workHead ≤ T < T + 1` on every transition. They appear only because `VMConfig.workHead` has type `ℕ` rather than `Fin (T + 1)`.
- Each step scans at most `O(√N)` bits of `prog` and updates one cell on each bounded tape, so a standard deterministic multi-tape Turing machine simulates `runVM` in `O(T(N) · √N) = O((N + 2)^10001)` time, which is strictly in P (deterministic polynomial time).

### Block 3f: Top-level verifier and `L_NP` ([Spec.lean#L215-L251](superlinear_lean/Superlinear/Spec.lean#L215-L251))

```lean
/-- Extract a prefix-and-data split and run the deterministic verifier `V` on input `x` and
witness `w` (`proof.md ## Lang`). -/
def verifierAccepts (N : ℕ) (x : Fin N → Bool) (w : List Bool) : Bool :=
  if N < 4 then false
  else if w.length > W_bound N then false
  else
    let r := progPrefixLen N
    let M := dataLen N
    have hr : r ≤ N := Nat.sqrt_le_self N
    let prog : Fin r → Bool := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
    match parseProgHeader prog with
    | none => false
    | some v =>
      let dataBits : ℕ → Bool := fun j =>
        if hj : r + j < N then x ⟨r + j, hj⟩ else false
      let witBits : ℕ → Bool := fun j => w.getD j false
      let T := T_bound N
      let cfg0 : VMConfig T := ⟨0, 0, 0, 0, fun _ => WorkSym.blank⟩
      runVM prog v dataBits M witBits w.length T cfg0

/-- Explicit NP language `L_N : (Fin N → Bool) → Bool`: accepts iff `V` accepts some witness of
length at most `W(N) = (N + 2)^500` (`proof.md ## Lang`). -/
noncomputable def L_NP (N : ℕ) (x : Fin N → Bool) : Bool :=
  letI := Classical.propDecidable
  if N < 4 then false
  else decide (∃ w : List Bool, w.length ≤ W_bound N ∧ verifierAccepts N x w = true)

/-- Specification equivalence:
`L_NP N x = true ↔ 4 ≤ N ∧ ∃ w, w.length ≤ W_bound N ∧ verifierAccepts N x w = true`. -/
theorem L_NP_eq_true_iff (N : ℕ) (x : Fin N → Bool) :
    L_NP N x = true ↔
      4 ≤ N ∧ ∃ w : List Bool, w.length ≤ W_bound N ∧ verifierAccepts N x w = true := by
  classical
  unfold L_NP
  by_cases h : N < 4
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]
```

| Code | Line | Meaning |
| --- | --- | --- |
| `if N < 4 then false` | [L218](superlinear_lean/Superlinear/Spec.lean#L218) | Reject inputs shorter than 4 bits. |
| `else if w.length > W_bound N then false` | [L219](superlinear_lean/Superlinear/Spec.lean#L219) | Reject witnesses longer than `(N + 2)^500`. |
| `r / M / hr / prog` | [L221-L224](superlinear_lean/Superlinear/Spec.lean#L221-L224) | Split input `x` into `r = ⌊√N⌋` program bits (`prog`) and length `M = N - r`. `hr` proves `r ≤ N` so indices stay in bounds. |
| `match parseProgHeader prog` | [L225-L227](superlinear_lean/Superlinear/Spec.lean#L225-L227) | Parse `prog`; reject on `none`, otherwise extract state count `v`. |
| `dataBits / witBits / T / cfg0 / runVM` | [L228-L233](superlinear_lean/Superlinear/Spec.lean#L228-L233) | Expose the remaining `M` bits as `dataBits` and `w` as `witBits`, initialize `cfg0` (state `0`, heads at `0`, blank work tape), and run `runVM` for `T = (N + 2)^10000` steps. |
| `noncomputable def L_NP` | [L237-L240](superlinear_lean/Superlinear/Spec.lean#L237-L240) | Returns `false` for `N < 4`; otherwise returns `true` iff some witness `w` of length `≤ (N + 2)^500` makes `verifierAccepts N x w = true`. |
| `theorem L_NP_eq_true_iff` | [L244-L251](superlinear_lean/Superlinear/Spec.lean#L244-L251) | Proves `L_NP N x = true` is logically equivalent to that exact existential statement. |

**Note on `noncomputable` and `Classical.propDecidable`:**
- `L_NP` is marked `noncomputable` only because `decide (∃ w : List Bool, ...)` uses classical decidability instead of writing a brute-force Lean loop over all `2^{(N+2)^500}` candidate witnesses. As `L_NP_eq_true_iff` confirms, this does not change the mathematical set of accepted strings.
- `verifierAccepts` itself is directly computable (`#eval Superlinear.verifierAccepts 4 (fun _ => false) []` executes in Lean and returns `false`). Note that `#print axioms Superlinear.verifierAccepts` lists `Classical.choice` solely because Mathlib's erased proof term `Nat.sqrt_le_self N` references it; `runVM` uses only `[propext]` and `parseProgHeader` uses only `[propext, Quot.sound]`.
- No non-uniform advice enters `L_NP`: `x` is the entire input, and the machine format and exponents are fixed constants independent of `N`.

---

Running `./lean/verify.sh` checks exact declaration equality between `Challenge.lean` and `Superlinear.FinalTheorem` (including every transitive definition referenced by the statement), forbids `sorry`/custom axioms/unsafe features outside `Challenge.lean`, and confirms `Superlinear.np_superlinear_b2_lower_bound` depends only on `[propext, Classical.choice, Quot.sound]`.
