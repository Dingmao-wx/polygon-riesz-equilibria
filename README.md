# Critical points of the Riesz potential of a regular polygon

[Anonymous manuscript (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Main Lean theorem](Polygon/Manuscript.lean) · [Paper-to-code map](paper/FORMALIZATION.md) · [Verification report](audit/verification.txt)

Place equal positive charges at the vertices $v_0,\ldots,v_{n-1}$ of a regular polygon in three dimensions. For $n\ge 3$ and $0<\beta\le 1$, consider the potential away from the vertices

$$
V_\beta(p) = \sum_{j=0}^{n-1} |p-v_j|^{-2\beta}.
$$

**There are exactly $n+1$ critical points.** One is the center. Each open segment from the center to an edge midpoint contains exactly one more. All are nondegenerate. In three dimensions the center has Morse index one and the other critical points have index two. The case $\beta=1/2$ gives the electric field zeros for the Coulomb kernel.

[Baker (1984)](https://doi.org/10.1119/1.13703) stated the Coulomb count and used a change of sign to show existence. [Bilogliadov (2015)](https://doi.org/10.1007/s40315-015-0115-1) proved localization and obtained the exact count in a neighborhood of $\beta=1$ for fixed $n$, as well as several special cases. The manuscript treats the whole range $0<\beta\le1$ for every $n\ge3$.

## Reading the proofs

The Poisson kernel reduces the problem to a single apothem. In logarithmic radius the proof controls the derivative of a weighted radial derivative. For $0<\beta<1$ an Abel integral transfers a sign inequality from a rational function. The endpoint $\beta=1$ uses the rational function directly.

| Statement | Lean source |
| --- | --- |
| Coulomb field of the unit polygon, `Polygon.coulomb_polygon` | [Polygon.lean](Polygon.lean) |
| Coulomb field after a similarity, `Polygon.placed_polygon` | [Polygon/Similarity.lean](Polygon/Similarity.lean) |
| Full Theorem 1.1, `Polygon.Riesz.manuscript_theorem` | [Manuscript](Polygon/Manuscript.lean) |
| Riesz potential, `Polygon.Riesz.riesz_polygon` | [Riesz.lean](Riesz.lean) |
| Geometric definitions and powers of squared distance | [Space](Polygon/Space.lean), [General](Polygon/General.lean) |
| Lemma 3.1 for any positive nonincreasing kernel | [GAbel](Polygon/GAbel.lean) |
| Lemma 4.1 and the sign implication (4.3) | [Ratio](Polygon/Ratio.lean), [GSign](Polygon/GSign.lean) |
| Derivatives and nondegeneracy | [Gradient](Polygon/Gradient.lean), [Riesz](Riesz.lean) |

The Riesz theorem excludes the sources and uses the Fréchet derivative of the actual potential on triples of reals. It proves that the derivative is differentiable and that the Hessian, viewed as a linear map to the dual space, is injective at each critical point. The [Morse index definition](Polygon/Inertia.lean) requires a negative definite subspace of the stated dimension and an upper bound for every such subspace. [Hessian.lean](Polygon/Hessian.lean) proves both bounds at every critical point. The [correspondence table](paper/FORMALIZATION.md) covers the numbered statements, equations and auxiliary estimates.

## Reproducing the verification

Use Git and [elan](https://github.com/leanprover/elan) with the toolchain in [lean-toolchain](lean-toolchain). The project pins Lean 4.19.0 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) through [lake-manifest.json](lake-manifest.json). From the repository root, fetch the dependency cache and build the audit target.

```sh
lake exe cache get
lake build Audit
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints key definitions, checks 49 declarations and runs `#print axioms` on each. The expected axiom list for each theorem is `[propext, Classical.choice, Quot.sound]`.

For a separate fresh build of the project modules, run the following after fetching the dependency cache. The script requires Python 3.10 or later and uses only the standard library.

```sh
python verify.py --jobs 3
```

[verify.py](verify.py) checks the Git revisions of the dependency checkouts, reuses their compiled libraries and builds all 55 project modules in a new directory under `tmp/`. It disables automatic implicit parameters, treats warnings as errors, checks the reported axioms and regenerates [the report](audit/verification.txt) and [SHA-256 checksums](audit/sources.sha256). The archived run used the script with `--lean` and `--packages` pointing to an existing installation and dependency tree. The dependency libraries themselves were not rebuilt. The report includes the platform string of the Lean executable.

## Building the manuscript

Run pdfLaTeX twice from `paper/` with a current TeX Live installation. The bibliography is embedded in the source.

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Research disclosure

This is an anonymous research manuscript. OpenAI Codex assisted with proof development, literature searches, writing and formalization. Lean checks the stated formal results. Literature coverage and claims of priority require separate assessment.
