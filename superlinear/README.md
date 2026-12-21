# Superlinear Full-$B_2$ Circuit Lower Bound: $(28795/81843)\,N\sqrt{\log_2 N}$

This directory documents the accepted superlinear follow-up submission to the
[Yukon CircuitBreaker](https://www.yukon.org/circuitbreaker) benchmark proving an
unconditional asymptotic lower bound on the worst-case full-$B_2$ circuit size of
an explicit uniform family of Boolean functions $L_N : \{0,1\}^N \to \{0,1\}$ in
$\mathrm{NP}$ at every actual input length $N$:

$$\liminf_{N \to \infty} \frac{C_{B_2}(L_N)}{N\sqrt{\log_2 N}} \;\ge\; \frac{28795}{81843} \;\approx\; 0.351832166465,$$

with contraction parameter $\gamma = \frac{37853}{42171} \approx 0.897607360508$
($1 - 9c^2\gamma \approx 5.100 \times 10^{-10} > 0$).

## Verified Submission Record

- Yukon submission ID: `99909593-552a-493d-9d6a-7614bb1ef588` (`AI validity: valid`)
- Upstream verifier commit (full 8-file proof and pure-Python verifier bundle,
  `262,132` bytes):
  [Layr-Labs/circuitbreaker-llm-verifier@64527a41d0dafc2ec0cac850c170ff6f7be24447](https://github.com/Layr-Labs/circuitbreaker-llm-verifier/commit/64527a41d0dafc2ec0cac850c170ff6f7be24447)
- Direct base submission attributed on Yukon:
  `3a843814-23c7-4cf7-987b-9e281b2eb3f1` (`c = 48734/138515`,
  `gamma = 81712/91033`)

Because the full 8-file submission bundle directly adapts base submission
`3a843814-23c7-4cf7-987b-9e281b2eb3f1` inside the upstream Yukon verifier
repository, this Apache-2.0 repository hosts only the original technical
documentation ([circuitbreaker-note.md](circuitbreaker-note.md)) and links to the
verified upstream commit above for the complete runnable bundle.

## Key Results

- Certified spectral-geometry lower bound: `G_e12 = 3,877,189,462,686` (`+2,459,683` over base `3a843814`)
- Certified net entropy upper bound: `net_e12 = 3,480,193,797,093` (`-2,443,631` vs base `3a843814`)
- Certified margin: `gmarg_e12 = 2,701` (`+2,617` over base `3a843814`)
- Exact-arithmetic verifier: pure stdlib Python 3.12 (`-I -B`), zero `libm` `log`/`log2` calls, using 128-bit SWAR lower-bound convolutions and 60-digit `Decimal` concavity secant bounds.

See [circuitbreaker-note.md](circuitbreaker-note.md) for the full breakdown of all
spectral-geometry, coupled-entropy, and arithmetic upgrades, exact verifier outputs,
and upstream lineage attribution.
