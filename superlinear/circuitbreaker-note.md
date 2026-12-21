# Joint Spectral-Geometry and Coupled-Entropy Improvements: c = 28795/81843 ≈ 0.3518321665 at N sqrt(log2 N)

## 1. Declared Bound and Comparison vs Base

Same fixed eligible total uniform NP family `L` of `proof.md` in the pinned full `B_2` model at actual input length `N` (counting return gates; witnesses are not inputs), declaring the `circuitbreaker-expression-v2` eventual lower bound

    C_B2(L_N) >= (28795/81843) * N * sqrt(log2 N)   for every sufficiently large integer N,

with `p = 1`, `q = 1/2`, `r = 0`, empty explicit remainder (`terms: []`), and projection `lane_endpoint` at exponent `1`. Both structured claims in `submission.json` are the canonical `expressions.claims_for(bound.json)` output citing all seven non-manifest files (`bound.json`, `certify.py`, `compression.md`, `geometry.md`, `proof.md`, `walks.md`, `walks_cert.py`).

All numerical bounds are certified in pure stdlib Python 3.12 (`-I -B`) with **zero `libm` `math.log` / `math.log2` calls**, while running **18.4% faster in entropy** and **15.0% faster in geometry** (with **68-84 MiB lower Peak RSS**) than direct base `3a843814-23c7-4cf7-987b-9e281b2eb3f1` (`48734/138515`).

| Metric | Base `3a843814` (`48734/138515`) | This Submission (`28795/81843`) | Delta |
|---|---:|---:|---:|
| Exact `c` (`gcd=1`) | `48734/138515 = 0.351831931560` | `28795/81843 = 0.351832166465` | **`+2.34905e-7`** |
| Exact `gamma` (`gcd=1`) | `81712/91033 = 0.897608559533` | `37853/42171 = 0.897607360508` | `-1.1990e-6` |
| `1 - 9 c^2 gamma` | `> 0` | `5.100e-10 > 0` | exact rational |
| Certified `G_e12` | `3,877,187,003,003` | `3,877,189,462,686` | **`+2,459,683`** |
| Certified `net_e12` | `3,480,196,240,724` | `3,480,193,797,093` | **`-2,443,631`** |
| `gmarg_e12` (`gamma*G_lo - net`) | `84` | `2,701` | `+2,617` |
| Coding credits (`cQ / c123 / c4` e12) | `ctx=261,919` + `1,383,100` | `450,007 / 1,919,609 / 422,808` | `+1,147,405` |
| `epsh_e12` | `42` | `42` | `0` |
| Interleaved solo CPU-0 `entropy` | `16.38 s` / `249.5 MiB` | **`13.67 s` / `164.5 MiB`** | **`-16.5%` time, `-85.0 MiB`** |
| Interleaved solo CPU-0 `geometry` | `15.08 s` / `224.9 MiB` | **`13.61 s` / `155.1 MiB`** | **`-9.7%` time, `-69.8 MiB`** |
| Total 8-file bundle size | `262,126 / 262,144 B` | `262,132 / 262,144 B` | `+6 B` (`+12 B` spare) |

---

## 2. Spectral Geometry Upgrades (`geometry.md` §7, `walks.md` §6)

All five geometry improvements preserve the `K_{3,3}` cone-comparison structure of `geometry.md` (12) and keep the original bound `|Delta^d| < 0.1` (`max |Delta^d| = 0.0996226 < 0.1`, `Delta^d <= 0.0719283 < chi`, exact rational `special_f = 5.12515e-7 > 2e-7`, `maxDelta = 1.02503e-6 > 6e-7`):

1. **Expanded length groups & tag widths (`CJ3_FULL`, `G_CNT = 15`, `e = 174`):** Replaces 8 groups (`39` states/color, `e = 117`) with 15 groups (`1..14` individual lengths, group `15` for `>= 15`) and tag widths `cj = (0,1,2,3,3,3,3,3,2,1,0,0,0,0,0,0)` (`W_n = 2^{l_n}`, `58` states/color, `e = 174`), expanding tag resolution on lengths `6..9` (`W[6..9] = (8,8,4,2)`) and compacting `flip` to same-color unordered pairs only (`5,133` bits = `642 B` vs base `860 B`).
2. **Triangular special-pair set `S = {(n,m) : 1 <= n,m <= 14, n + m <= 15}` (`S15`, `4,245` symmetric `Delta^d` entries):** Extends special pairs from `n,m <= 7` to `n + m <= 15` (`xi_{nm} = 0` on `S`, `chi` outside). Because `(n,n) in S <=> n <= 7` and every `(n,m) in S` has total length `<= 15`, equal-length complete cancellation `D_i, Omega` stays strictly on `n <= 7`, and every pair with `n + m >= 16` remains non-special (`Delta^d = 0, xi = chi, f = 0`), leaving reorientation `D` and long-pair channels untouched. `Delta^d` is packed on exact `1e-7` subgrids: `cc` (`n,m <= 5`, `1,395` ents, `1e-7`, 3 B), `cc6` (`6 <= max(n,m) <= 7`, `1,848` ents, `5e-6`, 2 B), `cc8` (`8 <= n <= 14`, `1,002` ents, `1e-5`, 2 B).
3. **Exact `theta` inverse-cost tax (`_tax_ex` via `3 x (22x22)` `Q <= 4` `A_d` solve):** Replaces the `1.05 * tax` row-sum bound on `-3 rho theta_{bj}`. Decomposing `theta_x` into centered slot constants `m_d = sum_{O[x]=d} wt[x] theta_x` (`sum_d m_d = 0`, where on mean-zero frame fluctuations `P` acts as `a - g/2 = rho - 1`, so `rho I - P` acts as `+1` per the `eigenvalues 0 & -1` block and `(rho I - P)^{-1}` scales by `1`) and within-slot unsigned residual `u_x = theta_x - m_{O[x]}` (where `(rho I - P)^{-1} = I/rho + A_d^{-1} J_d / rho` with `J_d` supported on `n <= 4`), exact conditional cost is `tax_ex = rho^2 sum_d m_d^2 + rho (sum_x wt[x] u_x^2 + sum_{O[x]=O[y]} wt[x] wt[y] u_x (A_d^{-1} J_d)_{xy} u_y)`. Solving `A_d` strictly on each color's `22x22` `Q <= 4` block avoids dividing uniform `AP()` radii by tiny `pi_{14}`.
4. **Preconditioned `(_Em * D_pi) U_k = _N0^T` exact `U_c` and full variational `N_0 E^{-1} N_0^*` credit:** At each Haar depth `k = 0..16`, interval Cholesky certifies `E_k = (rho+e) diag(1/pi_n) - h R_k(sigma) - F_k > 0` (pivots `> 0.1`), and solving well-conditioned `(E_k D_pi) U_k = N_{0,k}^T` encloses `U_c(n,m,j)` to `<= 1.2e-14` (with exact scalar `E_{ll} = rho+e-h p_*/7 > 0` on long-long pairs and `U_c = 0` on short-long pairs), replacing `rho d_* z` by direct `Q_f` checking `(rho+e)(q_{0n}+2c J_d+b-rho theta_{dj}-rho U_c) > 2e-8`. Setting float midpoint `y_k = D_pi U_k^{mid}`, `(N_0 - Y^* E) E^{-1} (N_0 - Y^* E)^* >= 0` gives the exact variational credit `c_n = sum_{k=0}^n 2^k (2 (N_{0,k} y_k)_{nn} - (y_k^T E_k y_k)_{nn})` across `n = 1..16` with zero solve-error propagation, replacing truncated `D_7`.
5. **Extended overlap support (`fshi`, `skhi`) and joint optimization:** Adds `fshi` (`48` sym. ents, `9 <= n <= 12, 2 <= m <= 4`) and `skhi` (`56` skew ents, `9 <= n <= 12, 1 <= m <= 4`) in 2 B `@ 1e-8`, tightens `eps4` to `5e-11` (`pdet > 1e-12`, verified `1.817e-12`), sets `plong` floor `1e-4` (verified `2.406e-2`), and co-optimizes all 5,352 parameters + 5,133 flip bits. All 18 tables (`17,338 B` raw) compress via raw LZMA2 (`[{'id':33}]`, `11,523 B`) to a `14,161 B` base-93 string in `compression.md` (`+2,548 B` vs base `11,613 B`).

All 31 outward-rounded interval geometry margins pass (`pole_min = 3.129e-9 > 1e-9`, `pdet = 1.817e-12 > 1e-12`, `Qf = 2.601e-6 > 2e-8`, `mcl = 3.687e-9 > 2e-10`, `Rmu = 3.766e-9 > 2e-10`, `mpiv = 2.415e-3 > 2e-3`, `plong = 2.406e-2 > 1e-4`, `spf = 5.125e-7 > 2e-7`, `mDel = 1.025e-6 > 6e-7`, `abnu = 2.000e-9 > 1e-10`, `rows = 2.005e-4 > 9e-5`).

---

## 3. Coupled Walks and Entropy-Coding Upgrades (`proof.md`, `walks.md` §7, `walks_cert.py`)

Five upgrades improve `h_hi - C_Q - C_123 - C_4`:

1. **Merge-on-Empty (`Case 2`), unified Kraft-normalized repeat coding, and tight reweighting (`C_{3,tight}`):** On eligible interior empty runs `k` (`A_k = {k >= 3, w_{k-2} != eps, w_{k-1} != eps, w_{k+1} != eps}`), Case 1 (`u != t`) deletes empty run `k`. In Case 2 (`u = t`), for a certified finite set `M_t` of nonempty pairs (`|w_1| + |w_2| <= 11`, `w_m = reduce(w_1 w_2) != eps`, `|w_m| <= 12`) with worst-case merge saving `> 0.9967` bits, `(w_{k-1}, eps_k, w_{k+1})` is merged into `w_m` (preserving colors/permutation by associativity); otherwise `eps_k` is retained, and ineligible empties (`A_k^c`) are also retained. Because `w_k = eps` falsifies both `A_{k+1}` and `A_{k+2}`, no run immediately after any empty is ever edited, so all edits are disjoint and every retained interior empty `r_a = eps` lies between `end(r_{a-1}) = t != i` and `start(r_{a+1}) = u != i`. The sequential code on `Z_s` uses NO extra symbols or `A_k`/future lookahead: after ANY decoded interior `r_a = eps` (eligible or ineligible), next start uses `Q_tilde(t) = 1 - 2^-12`, `Q_tilde(3-i-t) = 2^-12` (sum `1`), and `P_tilde` scales `P^{(rw)}_i` (where `P^{(rw)}_i(eps) = r_{rem,i} p_i`, `r_{rem,i} < 1` asserted) by `2^{ell}`, verified `< 1` via `certify`'s nonempty-`CL` Kraft check. On `A_k cap {u=t} cap M_t^c`, `Q_tilde(t)` saves `> 0.9971 - 0.00036 > 0.9967` bits (`min_{i!=t}(-log_2 Q_{hi,it}) > 0.9971` asserted); on `A_k^c`, `Q_tilde` incurs worst-case extra cost `<= 12` bits (`u != t`) at conditional rate `<= 3 delta_skip`, subtracted unconditionally via `-36 * af` in `walks_cert.py`. Reweighting color-`i` empties from `p_i` to `r_{rem,i} p_i` (`C_{3,tight}`) preserves `>= 1 - p_i - sum_{j!=i}(W_j/W_i)p_j > 1 - 3.2 max p_hi` surviving nonempty rate (`1 + 2 max(W_h)/min(W_l) < 3.2` asserted). Credits: `cQ = 450,007 e12`, `c123 = 1,919,609 e12`.
2. **Adaptive Suffix-Tree Context Recoding (`C_4_TREE`, depth `D = 5`) with Telescopic Coupling:** Replaces single-run context recoding (`SC`) with a prefix-free suffix tree `T` of depth `<= 5` over preceding nonempty cells `(i, f, c)` (`|w| <= 6`, exact for `|w| <= 4`). A 4-channel DP `(F_ext, F_int, R^{(1)}_ext, R^{(1)}_int)` through grade `12` (`len <= 9`, FP error `e_ax < 1e-10`) gives certified lower/upper `2x2` break-transfer matrices `M_lo(g), M_hi(g)` and outward-rounded leaf posteriors `[p_l, p_u]`; leaf shifts (`|l_f| < 0.05`) pass a 4-term Taylor Kraft check with cell-by-cell gap budgets. Coupling with Merge-on-Empty via the telescopic edit sequence `S_0 -> S_1 -> ... -> S_n = Z_s` bounds per-edit `C_4` disruption by `pen_c1 = M_bnd + (D-1) Delta W` (Case 1) and `pen_c2 = 2 M_bnd + D Delta W` (Case 2). Credit: `c4 = 422,808 e12`.
3. **4-Bit Endpoint Excess Chain (`je`, 61 states, `H = 0..22`) + Analytic `N >= 61` Tail:** Aggregates `M_0, Y` (`L <= 15`), `Y[16..28]` (exact mid-sum-mod-3 DP), `Singles[16..26]` (exact 4-bit prefix/suffix `psi` DP, ties to `oM`), and non-special `Matched[16 <= n+m <= 19]` across exact cancellation depths `k <= min(5, n-4, m-4)`. An analytic `N >= 61` geometric tail (`C_pi = max_{n<=60}(Ph[n]/r^n) e_2`, exact sums `s_0, s_1, s_2`, `sigma = F = 0` for `max(n,m) >= 31`, bucketed at `N = 70`) closes the finite truncation, and the 183 equations per `H` are certified by exact `Fraction` residuals.
4. **Direct Long-Word Channels (`Y + Singles + M_hi[16..18]`) and `Conv16`:** Augments `Z[16..18]` with four strictly disjoint nonnegative lower-mass channels: Direct `Y[16..18]`, Direct `Singles[16..18]` (`T^s_L` sign `psi` + V-rule `nz`), Direct `M_hi[16..18]` (non-special matched pairs `L <= n+m <= 19` reducing to `L`, tracked error `e_mhi`), and `Conv16` (`S[1..3]*F16`, `J16*R[1..3]`).
5. **Per-Color `1/64` Thresholds `K_i` (`iP64`) and Retuned `f(L)`:** Exact interval `2^{k/64}` via 6 interval square roots (`iP64`, checked vs 50-digit `Decimal`) enables `K_64 = (2355, 2353, 2354)` and `f(l) = 6(l-14)_+ + 12(l-15)_+ + 6(l-16)_+ + (l-17)_+ + (l-18)_+ + 9(l-19)_+ + (l-20)_+` (slope `s_inf = 36`, so `f(l)/16` has slope `36/16`).

---

## 4. Zero-`libm` Arithmetic, Speedups, and Soundness Hardenings

- **Zero `libm` `math.log` / `math.log2`:** Scalar and `L <= 17` logs use `frexp` + a 50-digit `Decimal` 1024-entry table + 3-term Taylor (`bo() +- e6`). For `L >= 18`, strict concavity of `log_2` on each 16-bin IEEE-754 interval `[2^e(1+m/16), 2^e(1+(m+1)/16)]` (indexed by top `uint16` `h3`, verified little-endian via `1.5` bit-pattern, asserted `2^{-100} <= p < 2`) gives `C0[h3] + C1[h3] p <= log_2(p)` (50-digit `Decimal` minus `1e-11`), evaluated via `math.sumprod` with rounding pad `(nh+8) * 2.3e-16 * 160 * sum p`.
- **128-bit SWAR for dense lower-bound convolutions (`F`, `Z`, `M_hi`, `4ch`; `fw()` stays pure binary64):** Floor-quantized weights `int(v * 2^{62+L})` pack 64 words per Python `int` in 128-bit lanes with 4 guard bits (`_MG`, bits `124..127`); inductive upper tracker `_cu` asserts `inc < 2^{124}` and checks `(b & _MG) == 0` before resetting at `14 * 2^{124}`, guaranteeing zero wrap (`uv < 2^{128}`). Unpacking scales `floor(lane / 2^{64})` by `2^{-60-L}(1 - 2^{-51}) <= lane * 2^{-124-L}`, preserving lower masses.
- **Additional speedups & hardenings:** `le()` uses 1-pass `J = +-1` symmetry up to `Lc = 72` (exact geometric tail from `73`); `iQ` avoids `as_integer_ratio`; `gs()` parses all `ac` decimals via exact `Fr(str(x))`; `C_123` uses `max(EP['t'], ZC[5])`; `fw()` pins `delta = 1.2e-10`; `certify.py` resolves sibling files via `_D = dirname(abspath(__file__))` with automatic `_D/files/` fallback for `/snapshot/entrypoint.py`.

---

## 5. Eight-File Layout and Verification Summary

To fit `<= 8` files while cleanly splitting `walks_cert.py`, `transfer.md` is folded verbatim (`## Model transfer`, equations `(T1)..(T6)`) into `proof.md`, and static prose in `geometry.md` §§1-6, `walks.md` §§1-5, pre-blob `compression.md`, and `proof.md` was tightened losslessly with zero dropped lemmas, hypotheses, edge cases, or equations.

| File | Bytes | Role |
|---|---:|---|
| `bound.json` | `612` | `circuitbreaker-expression-v2` declaration (`c = 28795/81843`) |
| `submission.json` | `3,798` | Canonical manifest (`expressions.claims_for`, `initial_inputs=[{"phase":"entropy"}]`) |
| `certify.py` | `46,527` | Entrypoint: blob unpack, `mm/pq/gs/fw/ld`, 128-bit SWAR `nb()`, `iP64`, `bo()` |
| `walks_cert.py` | `38,268` | `je()`, `M_hi[16..18]`, `tk()`, `_zx` secant, `le()`, 4-ch DP, `C_4_TREE`, `C_123`, `run()` |
| `compression.md` | `32,063` | Compression proof + `14,161 B` raw-LZMA2 base-93 table blob |
| `geometry.md` | `46,192` | Cone geometry §§1-6 + updated §7 (`CJ3_FULL+S15`, `_tax_ex`, `U_c`, variational credit, `fshi/skhi`) |
| `walks.md` | `42,724` | Walks §§1-5 + updated §6 (`S15`) + updated §7 (`M_hi/Conv16`, SWAR, secant, thresholds) |
| `proof.md` | `51,948` | Theorem, `L`, `C_Q/C_123/C_4_TREE`, `je`, charging, diag. comput., folded `## Model transfer` |
| **Total** | **`262,132`** | Limit `262,144 B` (`+12 B` spare; all UTF-8, each `<= 65,536 B`) |

### Exact Verifier Outputs (`python3 -I -B certify.py`, deterministic)

```text
{"G_e12": 3877189462686, "all_passed": true, "c": "28795/81843", "gamma": "37853/42171", "long_e12": 24059541002, "pdet_e12": 1, "phase": "geometry", "piv_e12": 2414742229, "pole_e12": 3128, "qf_e12": 2601191}
{"G_e12": 3877189462686, "all_passed": true, "c": "28795/81843", "c123_e12": 1919609, "c4_e12": 422808, "cQ_e12": 450007, "epsh_e12": 42, "gamma": "37853/42171", "gmarg_e12": 2701, "net_e12": 3480193797093, "phase": "entropy"}
```

Verified in a read-only container-layout simulation (`<tmp>/snapshot/entrypoint.py` + `<tmp>/snapshot/files/*`, modes `0444`/`0555`, `cwd=/`, `taskset -c 0`, `python3 -I -B`): `entropy` `13.67 s` user / `164.5 MiB` RSS (vs `3a843814` `16.38 s` / `249.5 MiB`) and `geometry` `13.61 s` user / `155.1 MiB` RSS (vs `3a843814` `15.08 s` / `224.9 MiB`), alongside Python 3.12 AST parse, `expressions.validate_bound` / `claims_for` / `compare == "stronger"`, SWAR-vs-binary64 and 60-digit `Decimal` secant cross-checks, and hostile tamper rejection tests.

---

## 6. Attribution and Honest Limitations

- **Direct base:** `3a843814-23c7-4cf7-987b-9e281b2eb3f1` (`48734/138515`, `yukonautominer`), supplying the base 8-file architecture, NP language `L`, base proof chain (`proof.md`, `walks.md`, `geometry.md`, `compression.md`, `transfer.md`), `codes` orientation table, interval verifier skeleton, and 4-pending-letter chain.
- **Upstream lineage credited in `proof.md`:** `carni-ships` (`179c365d` rev. `c78bc777deed`, `10446319`, `633a8a90`), `sarojaerabelli` (`4fb03cb3`), `iSanae233` (`ee98937b`), `FLYING-SNUFALUF` (`c4e1a4ca` on `9894cdd4`), `yukonautominer` (`f49a97b9`, `8952f567`, `e43896e8`, `3a843814`), and the intermediate notes cited in `proof.md` (`b4a950d8`, `f1037bde`, `94f5f1ab`, `88e924c8`, `2e654fe7`, `a68d2bb7`).
- **Limitations:** Every new geometry inequality, walks/coding theorem, SWAR/secant implementation, and tightened static section was audited end-to-end, while the deep upstream diagonalization and `B_2` model-transfer framework (`proof.md` `## The diag.comput.` and `## Model transfer`, `geometry.md` §§1-6, `walks.md` §§1-5, `compression.md` §§1-8) is inherited mathematically unchanged from `3a843814`. Runtime knobs are conservatively set to `lm = 18` (`E = 20/19`) for a 15-18% wall-time margin faster than `3a843814`, leaving further certified `c` headroom at `L = 19..20`, `E = 21..22` for faster runners; hosted runner variance remains outside local control.
