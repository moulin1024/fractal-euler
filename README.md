# Fractal blowup in three-dimensional Euler flows

This repository contains the paper and a Lean 4 formalization of its main theorems. The paper is an independent research draft.

| Folder | Contents |
|---|---|
| [latex](latex) | LaTeX sources of the paper and the compiled [PDF](latex/main.pdf) (52 pages). The [main theorems](latex/main_results.tex) are Theorems 2.1 and 2.2. |
| [lean](lean) | The formalization, with [build instructions](lean/README.md#running-the-checks) and a [table of all named results](lean/README.md#named-results). |

## Building the paper

You need a TeX Live installation with pdfLaTeX and latexmk.

```sh
cd latex
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=build main.tex
```

This writes `latex/build/main.pdf`.

## Checking the Lean proofs

You need Git, Python 3, a working elan and about 14 GB of disk space.

```sh
cd lean
lake exe cache get
./scripts/check.sh
```

Theorems 2.1 and 2.2 have end-to-end proofs, collected in [main_theorems](lean/FractalPaper/AssembleMain.lean). They depend only on Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The project also proves companion results on maximal deviations in moving frames, continuation criteria and frozen models, which are not part of the paper. Some steps are proved differently in Lean and in the paper. The [Lean README](lean/README.md#differences-from-the-paper) lists these differences.

## License

The paper and the Lean code in this repository are released under the [MIT license](LICENSE). It does not cover the libraries that Lake downloads, such as mathlib and EulerBlowupPublic.
