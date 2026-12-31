# A superlinear full-$B_2$ lower bound in Lean 4

[`Superlinear.np_superlinear_b2_lower_bound`](superlinear_lean/Superlinear/FinalTheorem.lean)
proves that **for all sufficiently large input lengths** $N$, every circuit
computing the explicit verifier language `Superlinear.L_NP` has strictly more
than

$$\frac{1}{10}\,N\sqrt{\log_2 N}$$

gates. The language is in NP (nondeterministic polynomial time) by its
bounded deterministic verifier and existential witness. The circuit is
nonuniform: each gate computes any Boolean function of two earlier wires,
and the circuit for one length need not be related to any other. The
witness is not an input wire. This is a superlinear, not a superpolynomial,
lower bound.

Read the [proof guide](PROOF_GUIDE.md) for a tour of the formal argument,
or the [companion paper](../paper/README.md) for the mathematical proof.

## Build the theorem

Install Git and [elan](https://github.com/leanprover/elan) and make sure its
`lean` and `lake` commands are on your search path. The five packages pin
Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
Keep the package directories together. From the **repository root**:

```sh
elan toolchain install leanprover/lean4:v4.33.1
cd lean/superlinear_lean
lean --version
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Superlinear.FinalTheorem
#check Superlinear.np_superlinear_b2_lower_bound
#print axioms Superlinear.np_superlinear_b2_lower_bound
LEAN
```

The first run needs network access for dependencies and the Mathlib cache.
The committed manifests fix dependency versions; no `lake update` is needed.
Use the proof import above, **not** `import Challenge`. The release run reported:

```text
'Superlinear.np_superlinear_b2_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit all five packages

[verify.sh](verify.sh) requires Bash and Python 3.11 or newer. Python runs
source and configuration checks, not a numerical certificate. To prefetch the
cache for each separate Lake project and run the audit, start again at the
**repository root**:

```sh
cd lean
for package in geometry_lean walks_lean compression_lean model_transfer_lean superlinear_lean; do
  (cd "$package" && lake exe cache get) || exit 1
done
./verify.sh
```

The script builds the five packages, compares statements with the corresponding
challenge declarations in separate Lean environments, checks transitive axiom
dependencies and instantiates the headline type explicitly. The optional checks
below are separate invocations from `lean/`:

> [!WARNING]
> `--with-lean4checker` peaked at about 68 GiB (gibibytes) of resident
> memory during the Superlinear replay. On a smaller machine, choose
> `--fresh` **without** `--with-lean4checker`. The fresh replay alone
> peaked at about 6.9 GiB, not counting the build or earlier audit steps.

```sh
./verify.sh --hygiene-only
./verify.sh --fresh
LEAN_NUM_THREADS=16 ./verify.sh --with-lean4checker
```

* `--hygiene-only` checks source headers, digests of both whole challenge
  files and their bodies without the license headers, toolchain and
  manifest pins, and warning settings. It does **not** check the proof.
* `--with-lean4checker` adds module replay for the five proof libraries.
  Lean 4.33.1 ships the successor to `lean4checker` as `leanchecker`; there
  is no separate checker installation.
* `--fresh` adds a single-threaded replay of the headline module and its
  imports, including Mathlib, into an empty environment. To run just that
  step after building: `(cd superlinear_lean && lake env leanchecker --fresh Superlinear.FinalTheorem)`.
  This reuses Lean's kernel, not an independently implemented kernel.

## Release measurements

The release contains 232 Lean files (619,581 lines including license headers).
All five packages built without warnings or errors. The audit matched all
80 challenge statements and their underlying definitions and found only the
three axioms above. These are observations from a 64-core Linux host, not
minimum requirements.

* With `LEAN_NUM_THREADS=32` and Mathlib cached, `lake build` in
  `superlinear_lean` completed 2,860 jobs in 29 minutes 34.04 seconds. The
  largest single process used about 10.2 GiB of resident memory, **not**
  the total memory of the parallel build. Initial Mathlib download and
  unpacking took about 2 to 4 minutes per package.
* With all packages built, `LEAN_NUM_THREADS=16 ./verify.sh --with-lean4checker`
  exited with status 0 in 8 minutes 43.85 seconds, peaking near 68 GiB.
  The per-library replay times were 25 seconds each for Geometry, Walks
  and Compression, 29 seconds for ModelTransfer and 5 minutes 6 seconds
  for Superlinear. `leanchecker` was silent on success. The script ended
  with `==> All requested checks passed`.
* **Before adding the license comments**, the default `./verify.sh` took
  2 minutes 46.91 seconds. The combined audit with both replay options took
  56 minutes 44.59 seconds. Its single-threaded `--fresh` stage took
  47 minutes 47 seconds and peaked near 6.9 GiB. That stage was not
  repeated after adding the comments.

## What to trust and inspect

Separate the **specification** from the **proof**. The TCB (trusted computing
base) includes Lean's kernel and the environment running it. To assess whether
the statement means the intended thing, inspect these files. For a
line-by-line guide to these files that does not require Lean fluency, see
[TCB_WALKTHROUGH.md](TCB_WALKTHROUGH.md).

| Read | Check |
| --- | --- |
| [Challenge.lean](superlinear_lean/Challenge.lean) | Exact quantifiers, strict inequality, gate count and base-two logarithm. |
| [Spec.lean](superlinear_lean/Superlinear/Spec.lean) | `L_NP`, program parser and `runVM`: three tapes, witness bound $(N+2)^{500}$, transition limit $(N+2)^{10000}$. |
| [Circuits.lean#L52-L87](model_transfer_lean/ModelTransfer/Circuits.lean#L52-L87) | `B2Gate`, `B2Circuit`, `evalWire` and `eval`. No free output negation or constant output wire. |
| [Interfaces.lean](superlinear_lean/Superlinear/Interfaces.lean) | The intermediate contracts used by the conditional assembly, not assumptions of the final theorem. |

Each package has a separate `Challenge.lean` containing proposed statements
with `sorry` bodies. These files are not imported by the proof libraries.
`warn.sorry = false` is local to each `Challenge` library. The proof sources
contain no `sorry` and introduce no custom axioms. The only logical axioms
used by the final theorem are propositional extensionality, classical
choice and quotient soundness. No Python computation is part of the logical
TCB. Neither a source scan nor `#print axioms` alone determines whether a
statement is the one the reader intended.

## Proof dependencies

Four independent packages depend on Mathlib. The fifth depends on those four
by relative paths and combines their results. The theorem counts below count
statements in each package's `Challenge.lean`, not all auxiliary lemmas.

| Package | Library | Statements | Role |
| --- | --- | ---: | --- |
| [geometry_lean](geometry_lean/) | [Geometry](geometry_lean/Geometry.lean) | 18 | Wire identities, fermions and metric geometry. |
| [walks_lean](walks_lean/) | [Walks](walks_lean/Walks.lean) | 18 | Gate tensors, expansion and barycentric walk estimates. |
| [compression_lean](compression_lean/) | [Compression](compression_lean/Compression.lean) | 18 | Metric replacements, packing, sorting and parity. |
| [model_transfer_lean](model_transfer_lean/) | [ModelTransfer](model_transfer_lean/ModelTransfer.lean) | 24 | The circuit model, field arithmetic, decoding, restrictions and multilinear stages. |
| [superlinear_lean](superlinear_lean/) | [Superlinear](superlinear_lean/Superlinear.lean) | 2 | Concrete verifier programs, five bridge proofs and the final contradiction. |

The [conditional theorem](superlinear_lean/Superlinear/MainTheorem.lean) takes
one record of languages and five proof arguments. The
[unconditional theorem](superlinear_lean/Superlinear/FinalTheorem.lean)
supplies all six arguments. It takes no hypotheses about geometry, expanders,
compression, transfer or program compilation.

## Why $1/10$ rather than $14911/42381$?

The [Yukon CircuitBreaker submission](../superlinear/README.md) optimizes the
coefficient using additional numerical certificates. The Lean proof uses the
symmetric degree-four walk itself. At circuit coefficient $11/100$ for the
data length, [the walks proof](superlinear_lean/Superlinear/WalksBridge/S3Barycenter.lean)
gets a logarithmic comparison with coefficient $3/25$.
[Amplification](superlinear_lean/Superlinear/WalksBridge/WalksAssembly.lean)
requires $8(3/25)=24/25<1$. The difference between $11/100$ and $1/10$
absorbs the $\lfloor\sqrt N\rfloor$ program bits and one possible extra
restriction gate. The optimized coefficient is not claimed as a Lean result.

The model follows the Li–Yang full-$B_2$ convention. The proof architecture
comes from the Yukon submissions, including the direct base credited to
`yukonautominer` and preceding contributions listed in the
[technical note and attribution](../superlinear/circuitbreaker-note.md).
The [earlier norm-one proof](../submission/proof.md) concerns a different
function and is not a dependency of this theorem.
