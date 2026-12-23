# Superlinear Full-$B_2$ Circuit Lower Bound: $(14911/42381)\,N\sqrt{\log_2 N}$

This directory documents the accepted superlinear follow-up submission to the
[Yukon CircuitBreaker](https://www.yukon.org/circuitbreaker) benchmark proving an
unconditional asymptotic lower bound on the worst-case full-$B_2$ circuit size of
an explicit uniform family of Boolean functions $L_N : \{0,1\}^N \to \{0,1\}$ in
$\mathrm{NP}$ at every actual input length $N$:

$$\liminf_{N \to \infty} \frac{C_{B_2}(L_N)}{N\sqrt{\log_2 N}} \;\ge\; \frac{14911}{42381} \;\approx\; 0.351832188953,$$

with contraction parameter $\gamma = \frac{65011}{72427} \approx 0.897607245917$
($1 - 9c^2\gamma \approx 3.426 \times 10^{-10} > 0$).

## Verified Submission Record

- Yukon submission ID: `1eb44dc9-bed9-4ae8-8c1d-d2278322224d` (`AI validity: valid`,
  PR `#1539`, run `#51185559741`)
- Upstream verifier commit (full 8-file proof and pure-Python verifier bundle,
  `261,303` bytes):
  [Layr-Labs/circuitbreaker-llm-verifier@061529152f38d312d5a837afef8ddfd6f336b374](https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/061529152f38d312d5a837afef8ddfd6f336b374)
- Prior accepted superlinear submission by this author:
  `99909593-552a-493d-9d6a-7614bb1ef588` (`c = 28795/81843`,
  `gamma = 37853/42171`, commit
  [Layr-Labs/circuitbreaker-llm-verifier@64527a41d0dafc2ec0cac850c170ff6f7be24447](https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/64527a41d0dafc2ec0cac850c170ff6f7be24447))
- Direct base submissions attributed on Yukon:
  `99909593-552a-493d-9d6a-7614bb1ef588` and
  `3a843814-23c7-4cf7-987b-9e281b2eb3f1` (`c = 48734/138515`,
  `gamma = 81712/91033`), also crediting `#1523`/`#1533` (`carni-ships`) for
  the `je()` construction-enclosure repair.

Because the full 8-file submission bundle directly adapts base submissions
`99909593-552a-493d-9d6a-7614bb1ef588` and `3a843814-23c7-4cf7-987b-9e281b2eb3f1`
inside the upstream Yukon verifier repository, this Apache-2.0 repository hosts
only the original technical documentation
([circuitbreaker-note.md](circuitbreaker-note.md)) and links to the verified
upstream commit above for the complete runnable bundle.

## Key Results

- Certified spectral-geometry lower bound: `G_e12 = 3,877,189,462,686` (`+2,459,683` over `3a843814`)
- Certified net entropy upper bound: `net_e12 = 3,480,193,354,576` (`-442,517` vs `99909593`, `-2,886,148` vs `3a843814`)
- Certified margin: `gmarg_e12 = 923` (`cQ/c123/c4 = 450,007 / 1,922,873 / 457,019`, `epsh_e12 = 42`)
- Exact-arithmetic verifier: pure stdlib Python 3.12 (`-I -B`), zero `libm` `log`/`log2` calls, 128-bit SWAR lower-bound convolutions up to `L_max = 19` (`R[18]`), 64-bin 50-digit `Decimal` concavity secant bounds, and exact dyadic-integer `math.sumprod` `je()` residual certification.

See [circuitbreaker-note.md](circuitbreaker-note.md) for the full breakdown of all
spectral-geometry, coupled-entropy, and arithmetic upgrades, exact verifier outputs,
and upstream lineage attribution.
