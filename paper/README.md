# A superlinear gate lower bound for an explicit verifier language

Read the pre-rendered [main.pdf](main.pdf) or inspect [the LaTeX source](main.tex),
which explains the $1/10$ theorem proved in [Lean 4](../lean/README.md). Its
appendix pairs the numbered mathematical statements with source files and
declarations. The paths in the appendix are relative to [lean/](../lean/), not
to this directory. If you want a 5-minute conceptual walkthrough before reading
the 71-page manuscript, start with [OVERVIEW.md](../OVERVIEW.md).

## Build

Use Make and a TeX distribution with pdfLaTeX, Latin Modern, the American
Mathematical Society packages, `mathtools`, `geometry`, `microtype`, `xcolor`, `xurl`, and `hyperref`.
From the repository root:

```sh
make -C paper
```

The [Makefile](Makefile) runs pdfLaTeX three times to settle the contents and cross-references and writes
`paper/build/main.pdf` and all supporting files under `paper/build/`, without
overwriting the committed [main.pdf](main.pdf).
Set `OUT` to an absolute directory to build elsewhere. Use `make -C paper clean`
with the same `OUT` setting to remove the generated files.

The paper does not use the [Yukon numerical certificates](../superlinear/README.md).
Typesetting it does not check the proof. For that, follow the
[verification instructions](../lean/README.md); for the dependency structure,
see the [proof guide](../lean/PROOF_GUIDE.md).
