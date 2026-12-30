# Reading the Lean proof of the superlinear bound

For a single language in NP (nondeterministic polynomial time),
[`Superlinear.np_superlinear_b2_lower_bound`](superlinear_lean/Superlinear/FinalTheorem.lean)
proves

$$\exists N_0\;\forall N\ge N_0,\qquad C_{B_2}(L_N)>\tfrac1{10}N\sqrt{\log_2 N}.$$

This guide follows the dependencies of that theorem. For a 5-minute conceptual
walkthrough before reading Lean declarations, start with
[OVERVIEW.md](../OVERVIEW.md). The companion paper
([PDF](../paper/main.pdf), [LaTeX](../paper/main.tex)) gives the mathematics
in reading order and an index of results. The numbered
references such as “walks (12)” below are local to the corresponding part of
the [Yukon proof](../superlinear/README.md), not global equation numbers in
the companion paper. The proof of the $1/10$ bound does not require the
numerical tables for the optimized Yukon coefficient.

## 1. Start with the contradiction

Read [Spec.lean](superlinear_lean/Superlinear/Spec.lean), then the five
propositions at the end of [Interfaces.lean](superlinear_lean/Superlinear/Interfaces.lean).
[MainTheorem.lean](superlinear_lean/Superlinear/MainTheorem.lean) proves
`main_contradiction_from_bridges` from those five propositions for an abstract
`ComputationLangs`. [FinalTheorem.lean](superlinear_lean/Superlinear/FinalTheorem.lean)
supplies `ComputationBridge.computationLangs` and these proofs:

| Proposition | Implementation | Why it matters |
| --- | --- | --- |
| `GeometryBridgeProp` | [`geometryBridgeProp_proved`](superlinear_lean/Superlinear/GeometryBridge/GeometryAssembly.lean) | Wire metrics embed in test spaces; one rank threshold works uniformly. |
| `WalksBridgeProp` | [`walksBridgeProp_proved`](superlinear_lean/Superlinear/WalksBridge/WalksAssembly.lean) | Small shift tests at unbounded lengths force a comparison family. |
| `CompressionDiagBridgeProp` | [`compressionDiagBridgeProp_proved`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiring.lean) | A comparison family rules out small circuits for `diagH`. |
| `TransferBridgeProp` | [`transferBridgeProp_proved`](superlinear_lean/Superlinear/ComputationBridge/TransferT4Bridge.lean) | Small circuits for `transferB` yield small circuits for `diagH`. |
| `ProgramsFitInLProp` | [`programsFitInL_proved`](superlinear_lean/Superlinear/ComputationBridge/Prog2Compiler.lean) | Two prefix restrictions expose the shift test and `transferB`. |

**Lengths.** For $N\ge4$ the input consists of a program of length
$r=\lfloor\sqrt N\rfloor$ and $M=N-r$ data bits. The transfer verifier
$B_M$ uses all $M$ bits. The diagonal predicate $H_M$ uses only
$n=\lfloor M/2\rfloor$ bits. The smaller private jobs have length
$k=\lfloor M^{1/200}\rfloor$; this $k$ is unrelated to the number of banks
in the shift test.

Suppose circuits of size $s\le N\sqrt{\log_2 N}/10$ existed for arbitrarily
large $N$.

1. Geometry and walks fix the test parameters once. Program 1 yields circuits
   of size $s+1$ for that shift test. For $N\ge2^{21}$,
   `logb2_sqrt_transfer_bound` bounds this by
   $(11/100)M\sqrt{\log_2 M}$. Since $M$ is unbounded, `WalksBridgeProp`
   gives `ComparisonFamily`.
2. The comparison constant is now fixed. Compression and diagonalization
   give a fixed $\nu>0$ and **all** sufficiently large $M$ satisfy
   $C_{B_2}(H_M)>\lfloor n^{1+\nu}\rfloor$.
3. Choose a counterexample beyond the preceding thresholds. Program 2 gives
   a circuit for $B_M$ of size at most $s+1\le\lfloor M^{3/2}\rfloor$.
   Transfer gives a circuit for $H_M$ of size at most $s+2$. But
   $s+2\le\lfloor n^{1+\nu}\rfloor$ eventually
   (`eventual_n_log_le_half_pow`), a contradiction.

The comparison graphs need not be generated uniformly. One sufficiently
large graph can be chosen *after* the small-circuit sequence is assumed.
Nothing about this choice is encoded into the original language.

## 2. What is being bounded?

In [Circuits.lean](model_transfer_lean/ModelTransfer/Circuits.lean) a
`B2Circuit N` is a topologically ordered list of binary gates plus one output
wire. Gate $g$ selects two wires below $N+g$ and an arbitrary Boolean truth
table. Inputs may coincide, fan-out is unrestricted and the output may be
an input. Every gate counts. Neither output negation nor a constant wire
is free. `B2SizeLe` is existence of a circuit within an integer gate budget.

`L_NP_eq_true_iff` spells out the witness quantifier. The deterministic
verifier rejects $N<4$ and witnesses longer than $(N+2)^{500}$. It reads
$1^v0$ for $v\ge1$, checks space for $48v$ entries of width
$8+\lceil\log_2(v+2)\rceil$, and requires zero padding. The data and
witness tapes have end markers. The work tape has $(N+2)^{10000}+1$ cells.
`runVM` checks the current entry **on lookup**, rejects boundary overruns
and permits an accepting halt on the last of $(N+2)^{10000}$ transitions.
This gives a polynomial-time witness check by direct simulation. The Lean
statement bounds this specific function; the complexity-class interpretation
comes from the explicit verifier, not from an abstract class-membership axiom.
The witness is not an additional circuit input.

## 3. Geometry: which metrics test wires?

In `Interfaces.lean`, `wireTensor` is the equality matrix on two binary
strings. `PlacedTensor` allows several legs at one site. `LocalImageEntry`
groups these legs before applying a local linear map over $\mathbb F_2$.
`IsWireImpl` expresses a demand array $D$ as a sum of local images of supply
arrays $S_j$. An `AdmissibleWireMetric` is a pseudometric satisfying

$$d\cdot D\le \log_2\sum_j 2^{d\cdot S_j}$$

for every such exact implementation. A `TestSpace` is complete and satisfies
the CAT(0) (Cartan, Alexandrov and Toponogov nonpositive curvature)
inequality. Its nonnegative tensor price is additive on products, monotone
under local maps, satisfies the log-sum upper bound on sums and assigns a
one-bit wire its distance.

### From costs to midpoints (geometry §§1–2)

[The midpoint construction](superlinear_lean/Superlinear/GeometryBridge/S1S2AdmissibleMidpoints.lean)
uses the finite results in [G1](geometry_lean/Geometry/G1FermionAndMatrix.lean).

* `dual_claim` passes from subadditive integer costs to the Fekete limit
  $g(x)=\lim_m G(\lceil mx\rceil)/m$. A supporting linear functional for
  this sublinear cost produces admissible distances. This is also how an
  inequality about **all** admissible metrics becomes useful for actual
  wire substitution in compression.
* `midpoint_extension` factors the relevant matrices to adjoin a new site.
  `homogeneous_form_eq3` groups tensor copies and routes a common index
  along a spanning tree of length $L$, giving
  $d\cdot D\le\max_j d\cdot S_j+L\log_2 k$ for $k$ summands.
* `midpoint_ineq_eq4` uses the fermion operators and the clipping recurrence
  to control mixed differences. Corresponding midpoints satisfy
  $2d(U,V)\le d(A_0,B_0)+d(A_1,B_1)$. Repeated bisection, completion and
  `bisectSeg_convex` extend this to segments (4)–(5).

### Curvature and prices (geometry §§3–5)

1. [The fermion and curvature argument](superlinear_lean/Superlinear/GeometryBridge/S3S5FermionCat0Tensor.lean)
   proves `fermion_eq6_laurent_identity`, `pascalH_det`,
   `fermion_partition_asymptotics` and `rank_ineq_7_of_eq3`.
   The Laurent identity provides a finite matrix construction; counting
   admissible states converts its rank bounds to the geometric inequality.
2. `normed_plane_eq3_implies_inner_product` turns this inequality into the
   parallelogram law on a normed plane. `blowup_cat0_midpoint` and
   `completionMidpointEq3ToCat0` pass from the limiting plane comparison
   to squared-distance convexity (8)–(9); see also
   [G2](geometry_lean/Geometry/G2NormedPlaneAndCat0.lean).
3. [Tensor prices](superlinear_lean/Superlinear/GeometryBridge/S5TensorPrices.lean)
   prove `scale_change_on_spanning_tree`, `one_site_extension_exists`,
   `wireAdmissible_embeds_in_testSpace` and `compactness_rank_rate_lower_bound`.
   For fixed $k$ and $0<\varepsilon<1$, a single $t_0$ suffices for every
   space and every placement $x$ of $k$ legs. For each $t\ge t_0$ one can
   choose a nonzero table tensor of leg dimension $2^t$ with price at least
   $t(1-\varepsilon)J_Y(x)$, where $J_Y(x)=\inf_z\sum_i d(z,x_i)$.
   The uniformity, including coincident positions, lets the walk test choose
   its chunk width *before* seeing any circuit.
4. [Geometry assembly](superlinear_lean/Superlinear/GeometryBridge/GeometryAssembly.lean)
   supplies `s1s2Hypotheses_proved`, then `geometryBridgeProp_proved` for
   walks and `wireGeometryAssumptions_proved` for compression. The separate
   [G3 operator lemmas](geometry_lean/Geometry/G3OperatorAlgebraAndProof.lean)
   do not represent an additional certificate obligation for this bound.

## 4. Walks: one graph must serve every shift

Fix $k,t,b$ with $t\mid b$. Write $h=\lceil\log_2 M\rceil$, $D=2^{kt}$ and
$m=\lfloor(M-kh)/(kb+D)\rfloor$ for large $M$. `ShiftTableTest` parses
$k$ banks of $m$ blocks of $b$ bits, $m$ tables of $D$ bits, and $k$ shifts
of width $h$. It rejects $m<2$ and out-of-range shifts. At each row $i$
and chunk, concatenate the $t$-bit chunks from blocks $(i+s_j)\bmod m$
in bank order and require a one at that address of table $i$. Unused
trailing bits do not enter the test.

### From gates to edge sites (walks §§1–2)

[W1](walks_lean/Walks/W1GateAndBehrend.lean) and
[the graph construction](superlinear_lean/Superlinear/WalksBridge/S1S5ComparisonFamily.lean)
cover the following steps.

* `shiftTableTest_essential`, `trimB2Circuit` and `circuitFactorGraph`
  remove irrelevant structure and express a gate computation as a connected
  factor graph with leaves and trivalent internal vertices. Copy factors
  account for fan-out. Trimming takes place before choosing specific shifts.
* `wTensor_price_le_half_perim` and `three_valent_gate_price_le_half_perim`
  charge a gate at most half the perimeter of its three leg sites. The hard
  normal form uses tensor powers, splitting by Hamming weights and a
  progression-free Behrend sphere to realize the diagonal layers. The
  polynomial cost of the layer count vanishes after division by the power.
* `chain_circuitTensor_price_le`, `cubicLeafGraph_tree_partition` and
  `balancing_expander_exists` group bank leaves, cut the tree into pieces
  of sizes in $[A,3A]$ and balance the pieces using 16 permutations.
  `walks_s2_subdivided_poincare` and `walks_s2_edge_count` control the
  resulting degree-four edge-site walk $H$. For $R$ edge sites and a circuit
  of size $s$, $kmb\le R$ and $2AR\le(3A+96)(2s+4)$.

### From sites to a uniform comparison (walks §§3–4)

[Transport](superlinear_lean/Superlinear/WalksBridge/S3aCircuitTransport.lean)
proves `s3a_circuit_price_upper` by routing to block sites. For each shift
choice, pinning tables chosen by geometry gives `s3a_circuit_price_lower`.
With independent uniform bank indices $p_j$ and block sites $\sigma_j$,
`s3a_shift_averaged_bound` yields

$$mb(1-\varepsilon)\,\mathbb E_p J_Y((x_{\sigma_j(p_j)})_j)
\le (R+15b\sqrt{kmbR})\sqrt{E_H(x)}.$$

[W2](walks_lean/Walks/W2Cat0BarycenterAndWalks.lean) and
[the barycenter estimates](superlinear_lean/Superlinear/WalksBridge/S3Barycenter.lean)
convert the left side to control of squared dispersion. Write
$v(x)=\inf_z R^{-1}\sum_i d(z,x_i)^2$ and
$E_H(x)=R^{-1}\sum_{i,j}H_{ij}d(x_i,x_j)^2$. At $k=10000$,
$\varepsilon=1/100$, $A=65536$ and sufficiently large fixed $b\ge D$,
`s3_final_ineq` and `walks_s3_deg4_log_poincare` give

$$v(x)\le (3/25)(\log_2 R)E_H(x).$$

[Amplification](superlinear_lean/Superlinear/WalksBridge/S4Amplification.lean)
proves `comparison_family_of_deg4_log_poincare`. It uses
`barycentric_telescope` and `ustar_comparison` to compare walk powers;
`kBall_card` bounds the support directly. `exists_rounding`, `stage_step`
and `pairVar_lift` lift integer approximations to regular walks. The
quadratic fixed point exists because $8(3/25)=24/25<1$. Cycle replacement
and padding in `final_conversion` give connected degree-four graphs of
unbounded power-of-two orders with one $\Gamma>0$ satisfying

$$\mathbb E_{i,j\ \mathrm{independent}}d(x_i,x_j)^2\le\Gamma E_G(x)$$

for every placement in every test space. Notice the **pair** variance here,
not the earlier infimum over centers. [Walks assembly](superlinear_lean/Superlinear/WalksBridge/WalksAssembly.lean)
uses the $3/25$ inequality directly. The more general
[W3 word estimates](walks_lean/Walks/W3EntropyAndWordReduction.lean) and the
optimized entropy calculation are not needed for this specialization.

## 5. Compression: the reverse use of geometry

[The tensor compression argument](superlinear_lean/Superlinear/CompressionBridge/S1S7TensorCompression.lean)
connects [C1](compression_lean/Compression/C1MetricAndSixSite.lean) and
[C2](compression_lean/Compression/C2PackingAndIteration.lean) to the proof.

* For a fixed connected supply graph, assume every admissible distance
  satisfies $\sum_i p_i d_i^2\le H\sum_e q_e d_e^2$. The dual construction
  above, a finite grid of normalized costs and adaptive prefix trees turn
  this into `compression_s1_adaptive_realization_eq16`. Every integral
  demand $a$ has an exact sum of implementations whose branches obey
  $\sum_e b_e^2/q_e\le H'\sum_i a_i^2/p_i+C_0$, for any fixed $H'>H$.
  The additive constant is independent of $a$.
* `six_site_realization_eq16` uses $31/16$ with slack to $63/32$.
  `deg4_matrix_realization_eq17` turns one comparison graph of order $D$
  into a matrix replacement with coefficient $\Gamma D/2$.
  `deg4_two_copies_padded_63` accounts for the degree budget.
* `six_site_packing_step` uses a coloring, thick/thin splitting and tag
  choices to get a $126/127$ factor on the leading energy term.
  `degD_restoration_step` restores degree. Choose the fixed number $s_0$
  of packing steps to make the leading factor per block at most $1/4$.
  `t_block_iteration` controls the accumulated error. The contraction is
  **exact** as a sum over histories; the inequalities bound the number of
  wires, not a probability of computational error.

### Turning a mathematical sum into an executable contradiction

[UniversalNPAndDiag.lean](superlinear_lean/Superlinear/ComputationBridge/UniversalNPAndDiag.lean)
defines `qLang`, `diagHWithOracle`, `diagH` and `transferB`. The diagonal
function checks the trace of a 16-register RAM (random access machine).
[C3](compression_lean/Compression/C3BitonicAndDiag.lean) supplies bitonic
sorting and XOR (exclusive or) masks. For $2^L$ slots the sorting network
uses $L(L+1)/2$ layers; the communication check uses $2L-1$ nonzero masks.
`diag_bitonic_and_xor_trace_sound` relates these checks to trace semantics.

1. [Flatten the symbolic steps](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagFlat.lean)
   (`canonWChain_compression`).
   [Choose the parameters](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagBridgeSched.lean)
   (`bridge_exists_explicitParams`) and [bound the executable schedule](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiringBudget.lean)
   (`wiring_schedule_budget`). This fixes the exponent $\nu$ independently
   of the candidate circuit at the next length.
2. [The loop](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiringLoop.lean)
   builds `wiringMkMs`, a `MemStmt` program. Its passes are
   [`hBuildInit`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagInitGraph.lean),
   [`hRunCanonPack`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagPack.lean),
   [`hRunCanonRaise`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagRaise.lean),
   [`hRunCanonRest`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagRest.lean)
   and [`hTermEmit`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagTermEmit.lean).
3. [`wiring_dcPack_spec`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiringAux.lean)
   fixes the memory layout of code, tables and circuit words. Valid choice
   bits correspond bijectively to a history and terminal labels. Invalid
   choices do not contribute. [`wiring_hJobs_gen`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiringSched.lean)
   identifies the resulting job sum with the original contraction $Z$.
4. [`closedVal_pairedCircuitBaseNet_eq_one_add_memStmt`](superlinear_lean/Superlinear/CompressionBridge/CircuitToRAMDiag.lean)
   gives the complementary value if the candidate circuit computes `diagH`.
   Thus $Z=1+Z$ in $\mathbb F_2$, impossible. Follow
   [`false_of_compMemStmtData`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagBridgePure.lean)
   to [`compMemStmtSpec_proved`](superlinear_lean/Superlinear/CompressionBridge/CompressionDiagWiring.lean)
   and the final compression bridge.

## 6. Transfer: why guessing an answer is not enough

The argument does not assume that the parity query is itself an existential
language. It constructs a two-mode verifier whose **circuit complexity**
transfers to the diagonal function. Read [the five core layers](model_transfer_lean/ModelTransfer.lean)
with [TransferT4Base.lean](superlinear_lean/Superlinear/ComputationBridge/TransferT4Base.lean):

* T1: `findIrredF2_spec` validates the actual binary field representation.
  Character orthogonality and Plancherel control correlations.
* T5: `t5Schedule_valid`, `t5Poly_isMultilinear` and `t5Poly_final_eval_nat`
  identify the folded reachability schedule with the job predicate on the
  final Boolean inputs. Folding coordinates after gate composition keeps
  individual degrees bounded.
* T2: the hybrid argument turns a circuit covering earlier stages into a
  correlated existential test. `deg30Poly_inj` and
  `findCommonRows_length_le_30` bound the shared address rows.
  `checkBStarWitness_iff_BStar` identifies the actual witness checker.
* T3: curve sampling, a list bound and simultaneous majority amplification
  yield one choice of parameters working for all requests. See
  `checkT3MajorityCert_sound` and `checkT3MajorityCert_complete`.
* T4: mode zero requests a bit of an intermediate field value; mode one
  uses certified job answers in the diagonal computation. The key invariant
  is `StageCovered`. Each induction step pins the **original** verifier
  circuit anew, not a succession of increasingly large circuits. In
  [TransferT4Bridge.lean](superlinear_lean/Superlinear/ComputationBridge/TransferT4Bridge.lean),
  `t4_isT4Verifier` and `transferT4BridgeHyp_proved` let
  [the abstract transfer theorem](model_transfer_lean/ModelTransfer/T4CircuitTransfer.lean)
  apply. Nonconstancy saves a gate when removing the spare suffix. The net
  cost is at most one additional gate, for $s\le\lfloor M^{3/2}\rfloor$.

## 7. Both predicates really fit the prefix

Program 1 is the register program in
[UniversalNPAndDiag.lean](superlinear_lean/Superlinear/ComputationBridge/UniversalNPAndDiag.lean).
`shiftTableRegProg_run` bounds its instruction count by a fixed multiple of
$(M+2)^3$. The unary-counter simulation adds a linear factor.
`shiftTable_clock_le_T_bound` and `programsFitInL_part1` show that the
fixed program fits the prefix and clock eventually.

For Program 2, follow the chain in reverse from
[Prog2Compiler.lean](superlinear_lean/Superlinear/ComputationBridge/Prog2Compiler.lean):

1. [`t5Specs_t5Lib`](superlinear_lean/Superlinear/ComputationBridge/T5ScheduleLib.lean)
   supplies the schedule subroutines. [TransferLink.lean](superlinear_lean/Superlinear/ComputationBridge/TransferLink.lean)
   links the record audit and lookup routine. [TransferDiagLink.lean](superlinear_lean/Superlinear/ComputationBridge/TransferDiagLink.lean)
   supplies the diagonal checker with that routine. The so-called oracle is
   implemented by looking up checked replies, not an external assumption.
2. [Prog2Glue.lean](superlinear_lean/Superlinear/ComputationBridge/Prog2Glue.lean)
   and [MiniEntry.lean](superlinear_lean/Superlinear/ComputationBridge/MiniEntry.lean)
   turn the subroutine contract into a whole-program one.
   [MiniCEK.lean](superlinear_lean/Superlinear/ComputationBridge/MiniCEK.lean)
   compiles the stack interpreter to the word machine;
   [`wordRAM_init_to_runVM`](superlinear_lean/Superlinear/ComputationBridge/WordRAMRunProof.lean)
   supplies tape simulation.
3. [`prog2_side_bounds_core`](superlinear_lean/Superlinear/ComputationBridge/Prog2Reduction.lean)
   bounds the tape and time. The internal witness limit is
   $(1+(M+2)^{100})(M+2)^{300}\le W(N)$; longer witnesses reject.
   `transferProg2SimHyp_of_miniSpec` obtains a prefix by encoding the
   compiled program. The `prog2Prefix` skeleton field in `computationLangs`
   is **not** the proof: `TransferProg2SimHyp` existentially supplies the
   actual prefix. The final `programsFitInL_proved` combines the two results.

## 8. Reproduce and inspect

See the [build and audit instructions](README.md) for the toolchain and
checker setup. From the repository root, with the tools installed:

```sh
cd lean
for package in geometry_lean walks_lean compression_lean model_transfer_lean superlinear_lean; do
  (cd "$package" && lake exe cache get && lake build) || exit 1
done
./verify.sh --fresh
```

To inspect the proof, not the parallel challenge statement, use a separate
Lean invocation in `lean/superlinear_lean`:

```sh
lake env lean --stdin <<'LEAN'
import Superlinear.FinalTheorem
#check Superlinear.np_superlinear_b2_lower_bound
#print axioms Superlinear.np_superlinear_b2_lower_bound
LEAN
```

The release contains 232 Lean files (619,581 lines including license headers).
With Lean 4.33.1, 32 Lean threads and cached Mathlib, `superlinear_lean`
built in 29 minutes 34.04 seconds. Its largest process used about 10.2 GiB
(gibibytes), not the total memory of the parallel build. The declaration comparison produced the
following counts; the sets overlap across packages, so the last two columns
should not be added.

| Library | Theorems matched | Constants reached from statements | Constants reached including proofs |
| --- | ---: | ---: | ---: |
| Geometry | 18 | 2,906 | 19,189 |
| Walks | 18 | 2,463 | 27,714 |
| Compression | 18 | 2,481 | 18,494 |
| ModelTransfer | 24 | 2,362 | 26,659 |
| Superlinear | 2 | 2,649 | 129,002 |

```text
'Superlinear.np_superlinear_b2_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The axiom check measures logical dependencies. It does not replace reading
the circuit and verifier definitions or checking the statement against
[Challenge.lean](superlinear_lean/Challenge.lean). The optional replay uses
`leanchecker`, the successor to `lean4checker` bundled with this toolchain.

The following command passed in 8 minutes 43.85 seconds, including the
default checks. **Peak resident memory was about 68 GiB.** Replaying
Superlinear alone took about 5 minutes 6 seconds. `leanchecker` produced
no output on success. The script printed `==> All requested checks passed`
and exited with status 0.

```sh
# In lean/, after building, with enough memory for all-module replay:
LEAN_NUM_THREADS=16 ./verify.sh --with-lean4checker
```

Before the license comments were added, the combined run with both replay
options passed in 56 minutes 44.59 seconds. Its single-threaded `--fresh`
replay of the final module and imports took 47 minutes 47 seconds and peaked
near 6.9 GiB. This stage was not repeated after adding the comments. Use
`--fresh` alone if memory is limited; the build and other audit steps have
separate memory requirements.
