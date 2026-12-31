# How the superlinear circuit lower bound works

This is a short conceptual overview of the Lean 4 proof in this repository. It
sits between the brief summary in [README.md](README.md#proof-summary) and the
72-page mathematical proof in [paper/main.pdf](paper/main.pdf). For a
declaration-by-declaration map of the formal proof, see
[lean/PROOF_GUIDE.md](lean/PROOF_GUIDE.md); for build and replay commands, see
[lean/README.md](lean/README.md).

---

## 1. What is proved (and what is not)

For one fixed explicit language `Superlinear.L_NP` in NP (nondeterministic
polynomial time), there exists an integer $N_0 \in \mathbb{N}$ such that for
**every** input length $N \ge N_0$, every full-$B_2$ Boolean circuit computing
`L_NP` on $\{0,1\}^N$ has strictly more than

$$\frac{1}{10}\,N\sqrt{\log_2 N}$$

gates.

The circuit model is standard:
- Every gate computes an arbitrary one of the 16 Boolean functions of two
  earlier wires.
- Fan-out is unrestricted, and inputs to a gate may coincide.
- Every gate counts. Neither output negation nor a constant wire is free.
- Circuits are nonuniform: the circuit at one input length need not bear any
  relation to the circuit at another.
- The circuit receives only the $N$-bit input, not the verifier's witness.

What this theorem does **not** claim:
- It is a **superlinear** lower bound, not a superpolynomial one. It does not
  prove $\mathrm{P} \neq \mathrm{NP}$.
- The Lean theorem establishes the asymptotic rate with coefficient $1/10$
  directly from the degree-four walk, without numerical certificates. The
  larger asymptotic coefficient $14911/42381$ from the Yukon CircuitBreaker
  follow-up uses exact rational Python certificates and is documented
  separately in [superlinear/README.md](superlinear/README.md).

---

## 2. What to trust first: the 3-file TCB (trusted computing base)

A natural first reaction to a 232-file, 619,581-line Lean repository is to
ask whether an unintended assumption or rigged definition could hide inside a
large proof file. In formal verification, you do not need to read the proof to
check what was proved; you only need to inspect the TCB (trusted computing
base): the kernel that checks the proof plus the small specification files
that state the theorem.

Here, the specification consists of three files. For a line-by-line guide to
these ~300 lines that translates the Lean syntax into plain math (no Lean
fluency needed), see [lean/TCB_WALKTHROUGH.md](lean/TCB_WALKTHROUGH.md).

| File | What to check |
| --- | --- |
| [lean/superlinear_lean/Superlinear/FinalTheorem.lean#L39-L50](lean/superlinear_lean/Superlinear/FinalTheorem.lean#L39-L50) | Headline theorem statement (also matched against the frozen lockfile [lean/superlinear_lean/Challenge.lean#L50-L55](lean/superlinear_lean/Challenge.lean#L50-L55)): quantifiers, strict inequality, gate count, and $\log_2$. |
| [lean/model_transfer_lean/ModelTransfer/Circuits.lean#L52-L87](lean/model_transfer_lean/ModelTransfer/Circuits.lean#L52-L87) | Standard full-$B_2$ circuit definition (`B2Gate`, `B2Circuit`, `evalWire`, `eval`; only lines 52-87 enter the TCB). Every gate counts; no free output negation or constant wire. |
| [lean/superlinear_lean/Superlinear/Spec.lean](lean/superlinear_lean/Superlinear/Spec.lean) | Explicit deterministic three-tape verifier defining `L_NP`: witness length $\le (N+2)^{500}$, transition budget $\le (N+2)^{10000}$. |

The remaining 229 `.lean` files contain zero `sorry` placeholders (each
package's separate `Challenge.lean` file is a frozen lockfile checked by
`./lean/verify.sh` and never imported by the proof), introduce
no custom axioms, and are checked mechanically by Lean 4's kernel (see
[lean/README.md#what-to-trust-and-inspect](lean/README.md#what-to-trust-and-inspect)
for `./lean/verify.sh` and `leanchecker`). The headline theorem depends only
on Lean's three standard axioms: `propext`, `Classical.choice`, and
`Quot.sound`.

---

## 3. Why a universal bounded verifier `L_NP` instead of SAT (Boolean satisfiability)?

For $N \ge 4$, `L_NP` splits its $N$-bit input into two parts:
- the first $r = \lfloor\sqrt{N}\rfloor$ bits encode a deterministic verifier
  program, and
- the remaining $M = N - r$ bits are the data input to that program.

`L_NP` accepts when there exists a witness string of length at most
$(N+2)^{500}$ that the prefix program accepts on the data within
$(N+2)^{10000}$ transitions. The large exponents simply provide generous
polynomial headroom so the formalization does not need to minimize
Turing-machine constants.

There are two mathematical reasons the proof targets this universal verifier
rather than SAT (Boolean satisfiability):

1. **Avoiding reduction blowup.** Standard Cook-Levin or quasilinear
   reductions to SAT expand input length by at least a $\log N$ factor (or
   more). A blowup of that size would erase a $\sqrt{\log_2 N}$ separation.
2. **Two restrictions inside one fixed language.** Hardcoding two fixed
   programs into the $\lfloor\sqrt{N}\rfloor$-bit prefix exposes two distinct
   languages inside `L_NP`, namely `ShiftTableTest` (Prefix 1) and `transferB`
   (Prefix 2). Any circuit of size $s$ for `L_NP` yields circuits of size at
   most $s + 1$ for both restricted languages simultaneously.

---

## 4. Architecture of the proof by contradiction

Suppose for contradiction that circuits of size
$s \le \frac{1}{10} N \sqrt{\log_2 N}$ compute `L_NP` at infinitely many input
lengths $N$. The same hypothetical family feeds two branches that collide at a
single large length $M$.

```mermaid
flowchart TD
    A["Assume circuits of size s <= (1/10) N sqrt(log2 N)<br/>compute L_NP at infinitely many N"]
    A --> P1["Prefix 1: ShiftTableTest<br/>size <= s + 1 <= (11/100) M sqrt(log2 M)"]
    P1 --> GW["Geometry + Walks<br/>CAT(0) tensor pricing and degree-4 walk"]
    GW --> CF["Extract one ComparisonFamily<br/>(fixed, non-uniformly)"]
    CF --> CD["Compression + 16-register RAM diagonalizer<br/>Z = 1 + Z (mod 2) if C_B2(diagH_M) <= floor((M/2)^(1+nu))"]
    CD --> LB["For ALL M >= M_0:<br/>C_B2(diagH_M) > floor((M/2)^(1+nu))"]

    A --> P2["Prefix 2: transferB<br/>size <= s + 1 <= floor(M^(3/2))"]
    P2 --> MT["ModelTransfer (T1-T5, +1 gate)<br/>size <= s + 2 for diagH_M"]
    MT --> X["Contradiction at large M >= M_0:<br/>s + 2 <= floor((M/2)^(1+nu))"]
    LB --> X
```

### Prefix 1: `ShiftTableTest`, `CAT(0)` geometry, and `ComparisonFamily` ([paper/main.pdf](paper/main.pdf), §§3-4)

- **`ShiftTableTest`.** The first prefix restricts `L_NP` to a family of
  shifted lookup-table problems: one fixed circuit must evaluate lookup tables
  across banks of bit-blocks under every choice of shift and table entries.
- **`Geometry`.** Exact $\mathbb{F}_2$ wire implementations induce a class of
  admissible pseudometrics. Via duality, these metrics extend to complete
  CAT(0) (Cartan, Alexandrov, and Toponogov non-positive curvature) spaces,
  which carry a nonnegative tensor price that is additive on products,
  monotone under local linear maps, and log-sum bounded on sums.
- **`Walks`.** For any placement of the circuit's wires in such a space, the
  wiring gives an upper bound on the tensor price, while choosing tables and
  averaging over shifts gives a lower bound in terms of wire dispersion. Using
  the symmetric degree-four barycentric walk, unbounded sequences of circuits
  of size at most $\frac{11}{100} M \sqrt{\log_2 M}$ force the existence of a
  bounded-degree `ComparisonFamily` of graphs obeying a uniform nonlinear
  Poincaré inequality across every CAT(0) space.

We never need to construct these graphs explicitly: the proof extracts them
non-uniformly from the assumed small circuits, and they never enter the
definition of `L_NP` or `diagH`.

### Quantifier order ([paper/main.pdf](paper/main.pdf), §9)

To verify there is no circularity, track the order in which objects are fixed:

1. The languages `L_NP`, `ShiftTableTest`, `transferB`, and `diagH` are fixed
   once and for all, before any hypothetical circuit is mentioned.
2. Assume for contradiction that `L_NP` has circuits of size at most
   $\frac{1}{10} N \sqrt{\log_2 N}$ for infinitely many $N$.
3. Because Prefix 1 supplies small circuits for `ShiftTableTest` at unbounded
   lengths $M$, `Walks` fixes one `ComparisonFamily` (whose parameters may
   depend on the assumed circuit sequence).
4. With that `ComparisonFamily` fixed, `Compression` and diagonalization fix
   $\nu > 0$ and a threshold $M_0$ such that **every** $M \ge M_0$ satisfies
   $C_{B_2}(\text{diagH}_M) > \lfloor (M/2)^{1+\nu} \rfloor$.
5. Choose one counterexample length $N$ from the assumed sequence large enough
   that $M = N - \lfloor\sqrt{N}\rfloor \ge M_0$ and
   $s + 2 \le \lfloor (M/2)^{1+\nu} \rfloor$. Prefix 2 and `ModelTransfer`
   produce a circuit for `diagH_M` of size at most $s + 2$, contradicting
   step 4.

### Exact tensor compression and RAM diagonalization ([paper/main.pdf](paper/main.pdf), §§5-6)

Reading the geometric duality in the reverse direction converts the
`ComparisonFamily` inequality into a finite menu of exact $\mathbb{F}_2$
tensor replacements. Applying those replacements repeatedly lets a concrete
16-register RAM (random access machine) compress its own parity trace check
on $n = \lfloor M/2 \rfloor$ bits.

If a circuit $C$ of size at most $\lfloor n^{1+\nu} \rfloor$ computed
`diagH_M`, the compressed closed value $Z \in \mathbb{F}_2$ would satisfy
both $Z =$ (sum of the compressed jobs) and $Z = 1 + Z \pmod 2$. The final
contradiction is proved in 15 lines in `false_of_compMemStmtData`
([CompressionDiagBridgePure.lean](lean/superlinear_lean/Superlinear/CompressionBridge/CompressionDiagBridgePure.lean#L268-L283)).

### Prefix 2 and `ModelTransfer` (`T1`-`T5`) ([paper/main.pdf](paper/main.pdf), §§7-8)

`diagH` is a parity computation rather than an existential NP check, so it
cannot sit directly inside `L_NP`. `ModelTransfer` constructs an existential
NP verifier `transferB` (Program 2) using finite fields, multilinear
structure, and local decoding so that any circuit of size at most
$\lfloor M^{3/2} \rfloor$ computing `transferB` yields a circuit with at most
one extra gate (`s + 2` total) computing `diagH`. Since
$\frac{1}{10} N \sqrt{\log_2 N} + 2 \le \lfloor (M/2)^{1+\nu} \rfloor$ for
sufficiently large $N$, this contradicts the diagonalization lower bound.

---

## 5. Common questions

**Why is the Lean proof 619,581 lines long, and why is `CompressionBridge` 342,835 lines?**  
In prose, the diagonalization step says that a RAM executes graph contraction
and packs terminal jobs in memory. With zero `sorry` allowed,
`CompressionBridge` (129 files, 342,835 lines, of which `CompressionDiag*` is
66 files and 231,511 lines) formalizes every pass of that concrete 16-register
RAM compiler: graph initialization, packing, raising, terminal emission,
bit-serial arithmetic, non-aliasing, and self-referential layout in memory.
Large proofs are split across part files, with four section-local
`attribute [local irreducible]` hints to bound elaborator memory (no axioms
are added). Zero lines of `CompressionBridge` belong to the TCB, and the
final contradiction itself (`false_of_compMemStmtData`) is 15 lines.

**Does the Lean theorem depend on Python scripts or numerical certificates?**  
No. Only the separate Yukon CircuitBreaker coefficient optimization
($14911/42381$, documented in [superlinear/README.md](superlinear/README.md))
uses exact rational Python certificates. The Lean $1/10$ theorem is proved
purely from the degree-four walk.

**Why doesn't this conflict with Natural Proofs or prove $\mathrm{P} \neq \mathrm{NP}$?**  
Because the bound is superlinear ($\Omega(N\sqrt{\log_2 N})$), not
superpolynomial, and the proof argues by non-uniform two-restriction
contradiction and diagonalization rather than a large constructive property of
truth tables.

**How does this compare to OpenAI's November 2026 preprint and the December 2026 linear-space paper?**  
Three late-2026 results occupy different points on a trade-off between complexity class, asymptotic rate, proof simplicity, and formal verification:
- **OpenAI's November 2026 `openai/math` preprints** (*The matrix multiplication exponent is nine fourths* and *Euclidean geometry in the asymptotic spectrum of tensors*) prove a list-distinctness tensor-network volume bound (Theorem 2.2) using related CAT(0) geometric machinery. External researchers noted that embedding fan-in-two Boolean circuits yields an $\Omega(n(\log n)^\sigma)$ lower bound (for some existential $\sigma > 0$) for Element Distinctness, a natural problem in $\mathrm{P}$ (deterministic polynomial time) and uniform $\mathrm{AC}^0$ (constant-depth, polynomial-size unbounded fan-in circuits), though OpenAI's original Lean formalization covered only the division-free algebraic core rather than the full Boolean corollary.
- **The December 2026 paper *A Simpler Superlinear Circuit Lower Bound for Linear Space*** drops asymptotic spectra for a much shorter, human-readable direct diagonalization proof, achieving $\Omega(n(\log n)^\gamma)$ ($\gamma = 1/88$, sharpened to $\gamma < \log_2(20/19) \approx 0.074$) in linear space ($\mathrm{SPACE}[O(n)]$) and alternating linear time ($\mathrm{ATIME}[O(n)]$) as an informal draft.
- **This repository** proves a stronger asymptotic rate ($\frac{1}{10} N \sqrt{\log_2 N}$, exponent $1/2$) for one fixed explicit language in $\mathrm{NP}$ at every sufficiently large integer input length $N$, with an end-to-end, zero-`sorry` Lean 4 formalization of the Boolean circuit lower bound itself against a ~300-line TCB.

### Where to go next

| If you want to | Start at |
| --- | --- |
| Verify the statement and run the Lean checker | [lean/README.md](lean/README.md) |
| Read the full mathematical proof in order | [paper/main.pdf](paper/main.pdf) (§2 model, §3 geometry, §4 walks, §5 compression, §6 diagonalization, §7 transfer, §8 programs, §9 assembly, §§10-11 Lean index) |
| Trace the 5 bridge propositions in Lean | [lean/PROOF_GUIDE.md](lean/PROOF_GUIDE.md) |
| Inspect the Yukon $14911/42381$ follow-up | [superlinear/README.md](superlinear/README.md) |
