# Explicit lower bounds for full-$B_2$ circuits

For one fixed language in NP (nondeterministic polynomial time), the Lean 4
formalization proves that **at every sufficiently large input length** $N$,
any circuit computing the language has strictly more than

$$\frac{1}{10}\,N\sqrt{\log_2 N}$$

gates. Each gate can compute any Boolean function of two earlier wires. The
circuit receives only the input, not the verifier's witness.

## Reading guide

| Level | Document | Contents |
| --- | --- | --- |
| **Summary** | [Proof summary below](#proof-summary) | Four-point outline of the contradiction |
| **Overview** | [OVERVIEW.md](OVERVIEW.md) | Conceptual walkthrough, quantifier order, TCB (trusted computing base) summary, and common questions |
| **Specification audit** | [TCB walkthrough](lean/TCB_WALKTHROUGH.md) and [verification guide](lean/README.md#what-to-trust-and-inspect) | Line-by-line guide to the ~300-line specification (`FinalTheorem.lean`, `Circuits.lean`, `Spec.lean`) and `./lean/verify.sh` |
| **Full proof** | [paper/main.pdf](paper/main.pdf) and [lean/PROOF_GUIDE.md](lean/PROOF_GUIDE.md) | 72-page mathematical manuscript with declaration index, and Lean dependency guide |

| Directory | Result | Where to start |
| --- | --- | --- |
| [lean/](lean/) | Formal proof of the strict superlinear bound with coefficient $1/10$ | [Audit the TCB](lean/TCB_WALKTHROUGH.md), [build and check](lean/README.md), or [follow the proof](lean/PROOF_GUIDE.md) |
| [paper/](paper/) | Companion proof of the same theorem, with a theorem-to-Lean index | [Read the PDF](paper/main.pdf), [LaTeX source](paper/main.tex), or [build instructions](paper/README.md) |
| [superlinear/](superlinear/) | Yukon CircuitBreaker follow-up, asymptotic coefficient $14911/42381$ | [Submission record and link to the full bundle](superlinear/README.md) |
| [submission/](submission/) | Earlier $5.143470\,n$ bound for a different, norm-one predicate | [Mathematical proof](submission/proof.md) and [earlier Yukon submissions](#earlier-yukon-circuitbreaker-submissions) |

The formal theorem is
[`Superlinear.np_superlinear_b2_lower_bound`](lean/superlinear_lean/Superlinear/FinalTheorem.lean).
There are no `sorry` placeholders outside the separate `Challenge.lean`
statement files. The proof uses a degree-four walk directly, without the
numerical certificates for the larger Yukon coefficient. **The Lean theorem
proves the rate, not the optimized coefficient.**

For how this verified $\mathrm{NP}$ bound ($\frac{1}{10}\,N\sqrt{\log_2 N}$ at
every large $N$) compares to contemporaneous late-2026 superlinear circuit
lower bounds (OpenAI's November 2026 Element Distinctness corollary in
$\mathrm{P}$ (deterministic polynomial time) and uniform $\mathrm{AC}^0$
(constant-depth, polynomial-size unbounded fan-in circuits) with existential
$\Omega(n(\log n)^\sigma)$, and the December 2026 paper *A Simpler
Superlinear Circuit Lower Bound for Linear Space* giving a shorter direct
diagonalization in linear space ($\mathrm{SPACE}[O(n)]$) and alternating
linear time ($\mathrm{ATIME}[O(n)]$) up to exponent
$\log_2(20/19) \approx 0.074$), see
[OVERVIEW.md](OVERVIEW.md#5-common-questions) and Section 1 of
[paper/main.pdf](paper/main.pdf).

> This is not an officially supported Google product.

## Proof summary

The formal proof proves a lower bound of `(1/10) N sqrt(log_2 N)` gates for a
single fixed language `Superlinear.L_NP` in NP (nondeterministic polynomial time),
without needing to read the full 72-page [companion PDF](paper/main.pdf).

1. **One universal NP language (`Superlinear.L_NP`).** Each input of length
   $N$ splits into a $\lfloor\sqrt{N}\rfloor$-bit program prefix and an
   $M = N - \lfloor\sqrt{N}\rfloor$-bit data string. `L_NP` accepts when there
   is a witness of length at most $(N+2)^{500}$ accepted by the prefix program
   within $(N+2)^{10000}$ steps. Fixing the prefix embeds different hard
   problems inside the same language.
2. **Prefix 1: geometry and walks force rigidity.** Under `ShiftTableTest`, the
   `Geometry` and `Walks` packages build a bounded-degree `ComparisonFamily` of
   graphs obeying a nonlinear Poincaré inequality in every non-positively curved
   (`CAT(0)`) metric space.
3. **Prefix 2: diagonalization via exact tensor compression.** Under
   `Prog2Compiler` and the `T1` through `T5` model-transfer lemmas in
   `ModelTransfer`, any circuit of size $O(N\sqrt{\log_2 N})$ for `L_NP`
   transfers to an $n^{1+\nu}$-gate circuit for a diagonal language `diagH`.
   The `Compression` package and a verified 16-register RAM (random access
   machine) diagonalizer compress the resulting computation graph and force
   $Z = 1 + Z \pmod 2$, a contradiction.
4. **Small TCB (trusted computing base).** Only `Challenge.lean`, `Spec.lean`,
   and `ModelTransfer/Circuits.lean` define the theorem statement. All 232
   `.lean` files check with zero `sorry` placeholders outside `Challenge.lean`
   and depend only on Lean's three standard axioms (`propext`,
   `Classical.choice`, `Quot.sound`).

For a fuller conceptual overview (including why `L_NP` avoids SAT (Boolean
satisfiability) reduction overhead, why the quantifier order is valid, and
common questions about the 619k-line Lean formalization), see
[OVERVIEW.md](OVERVIEW.md).

## Earlier Yukon CircuitBreaker submissions

Prior to the Lean 4 formalization above, this repository documented two
[Yukon CircuitBreaker](https://www.yukon.org/circuitbreaker) submissions:

A superlinear CircuitBreaker follow-up achieving
$\liminf_{N\to\infty} C_{B_2}(L_N)/(N\sqrt{\log_2 N}) \ge 14911/42381 \approx 0.351832188953$
(Yukon submission `1eb44dc9-bed9-4ae8-8c1d-d2278322224d`, PR `#1539`, artificial intelligence verdict `AI validity: valid`,
verified at
[Layr-Labs/circuitbreaker-llm-verifier@061529152f38d312d5a837afef8ddfd6f336b374](https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/061529152f38d312d5a837afef8ddfd6f336b374),
superseding the earlier `28795/81843` submission `99909593-552a-493d-9d6a-7614bb1ef588`)
is documented in [superlinear/README.md](superlinear/README.md) and
[superlinear/circuitbreaker-note.md](superlinear/circuitbreaker-note.md).

<details>
<summary><strong>Earlier linear bound: 5.143470n</strong> (archived 8-file Yukon submission, offline Python verifier, and attribution)</summary>

### Original full-$B_2$ circuit lower bound: $5.143470\,n$

A self-contained mathematical proof and deterministic, exact-rational Python 3
verification suite proving an unconditional asymptotic lower bound on the worst-case
full-$B_2$ circuit size of an explicit family of Boolean functions $f_n : \{0,1\}^n \to \{0,1\}$
in $\mathrm{P}$ (deterministic polynomial time), hence also in $\mathrm{NP}$ with empty witnesses:

$$\liminf_{n\to\infty}\frac{C_{B_2}(f_n)}{n}\;\ge\;\frac{3137547901035118687588809151}{610006060311392674100000000}\;\approx\;5.143470049188.$$

This repository was created to publish the self-contained proof and checker files
submitted to the [Yukon CircuitBreaker](https://www.yukon.org/circuitbreaker) benchmark.

#### Repository Contents

The original proof documents, structured claim metadata, and verification scripts reside under
`submission/` (8 files, `246,171` bytes total):

- `submission/bound.json`: Formal `circuitbreaker-expression-v2` bound declaration.
- `submission/submission.json`: Structured theorem metadata and checker experiment definitions.
- `submission/proof.md`: Complete proof: explicit norm-one family construction (§A), matching/cover transfer (§1), bounded-bag decomposition, and two-consumer entropy accounting (§§2–7).
- `submission/graph.md`: Bounded-local fair cut derivation, two-line Gaussian source, energy/repair bounds, and cubic-Bernstein continuation argument (§§1–6).
- `submission/energy.py`: Exact rational cut-energy and eight-site discount certificate.
- `submission/gain.py`: Exact rational local motif, adjacent-pair, and semantic entropy partition verification (`210,658` checks split `172,608 + 38,050`).
- `submission/moments.py`: Directed sign moments and three compressed sequential continuation endpoint tables (`k0`, `k1`, `k2`; `50,756` bytes compressed).
- `submission/replay.py`: Deterministic exact integer/rational transfer and continuation replay (`prefix` and `terminal` phases).

#### Reproducing the Verification Offline

Only Python 3 (standard library; optional `libgmp.so.10` acceleration via `ctypes`
with bit-exact pure-Python fallback) is required. Run both verification phases from inside `submission/`:

```bash
cd submission
python3 replay.py <<< '{"phase": "prefix"}'
python3 replay.py <<< '{"phase": "terminal"}'
```

Expected key outputs include:
- Cut-energy ceiling: $c = 12200121206227853482 / 10^{20}$ and shift $d_0 = 13545033 / 300000000$.
- Combined coefficient: $(1 + 1/(2c) + d_0) = 3137547901035118687588809151 / 610006060311392674100000000 \approx 5.143470049188$.
- Terminal root bound: `8090 / 16384 < 1 / 2`.

#### Attribution

The norm-one predicate construction follows Kollár, Rónyai, and Szabó (*Combinatorica*
16, 1996, pp. 399–406, DOI (digital object identifier) `10.1007/bf01261323`). The bounded-bag / two-consumer
entropy and contracted-tree fair-cut architecture builds on prior Yukon CircuitBreaker
work (including GordoAR V78 at `5.133618n`, `galarnon42`, `arthur`, and the Li–Yang
full-$B_2$ framework cited therein), refined with $T = -373/1000$, carry-safe transfer
scaling (`WSCALE = 5632`, `Q = 16384`, `DIVISOR = 121 * 2^72`), an asymmetric
`711 x 759 x 322` continuation grid, and three-knot sequential endpoint tables.

</details>

## Security & Vulnerability Reporting

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) for details.
