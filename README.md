# Weak monotonicity on weighted graphs

This Lean 4 library formalizes the paper
[*Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs*](https://arxiv.org/abs/2611.34017v1)
by Patricia Alonso Ruiz, Fabrice Baudoin and Li Chen.

Let $p_n$ be the heat kernel of a reversible random walk on a weighted graph with vertex
measure $m$, let $\alpha\geq 0$ and $1\leq p<\infty$, and set

$$
\mathcal N_{p,n}(f)=\Bigl(\sum_{x,y}|f(x)-f(y)|^p\,p_n(x,y)\,m(x)\,m(y)\Bigr)^{1/p}.
$$

The functionals are weakly monotone with exponent $\alpha$ when, for some constant $C$ and
all $f\in\ell^p(V,m)$,

$$
n^{-\alpha}\,\mathcal N_{p,n}(f)\leq C\,k^{-\alpha}\,\mathcal N_{p,k}(f),\qquad n\geq k\geq 1.
$$

The property $\mathrm P(p,\alpha)$ is the case $k=1$. For which exponents do these estimates
hold, and which functional inequalities follow?

[Statement index](docs/MANUSCRIPT.md) ·
[Main theorems](WeakMono/MainTheorems.lean) ·
[Changelog](CHANGELOG.md) ·
[TeX source of the paper](manuscript/2611.34017v1/arXiv.tex)

## Main theorems

The declarations belong to `WeakMono.Main` and are in
[MainTheorems.lean](WeakMono/MainTheorems.lean). In each inequality the constant is chosen
**before** the graph, so it depends only on the exponents and on the constants in the
hypotheses.

| Paper | Mathematical content | Lean declarations |
| --- | --- | --- |
| A | On every weighted graph, $\mathrm P(p,\alpha)$ for $1\leq p<\infty$ and $\alpha\geq 1/\min(p,2)$. If the holding probabilities are bounded below, condition (LB), weak monotonicity with exponent $1/\min(p,2)$. The identity $\Vert f\Vert_{p,\alpha}=\Vert\nabla_pf\Vert_p$ for $1\leq p\leq 2$ and $\alpha\geq 1/p$ | `A_propP`, `A_weakMonotone`, `A_identity` |
| B | For $1\leq p\leq 2$, the weak Bakry–Émery estimate of order $\kappa$ implies $\mathrm P(p,\beta)$ with $\beta=\frac1p+\left(1-\frac2p\right)\frac{\kappa}{d_w}$. With (LB) and sub-Gaussian heat kernel estimates it implies weak monotonicity with exponent $\beta$ | `B_propP`, `B_weakMonotone` |
| C | Under (LB) and the sub-Gaussian estimates with $d_f<d_w$, the weak Bakry–Émery estimate holds with $\kappa=d_w-d_f$, and so does the weak monotonicity in B | `C_weakBakryEmery`, `C_weakMonotone` |
| D | Weak monotonicity of the ball averages with exponent $1+\frac{d_f-1}{p}$ under $(\mathrm V_{d_f})$ and a lower bound on the vertex masses | `D_ball` |

The library also contains the Gagliardo–Nirenberg, Nash, exponential and isoperimetric
inequalities of Section 2, the critical exponents of Section 7 with their stability under
products and rough isometries, and the examples of Section 8:

* groups of polynomial growth, with $\mathbb Z^d$ and the discrete Heisenberg group
  ([CayleyInequalities.lean](WeakMono/CayleyInequalities.lean),
  [CayleyExamples.lean](WeakMono/CayleyExamples.lean));
* the graphs of the planar Vicsek set, the Sierpiński gasket and the Sierpiński carpet
  ([VicsekHeat.lean](WeakMono/VicsekHeat.lean), [GasketHeat.lean](WeakMono/GasketHeat.lean),
  [CarpetHeat.lean](WeakMono/CarpetHeat.lean)).

The heat kernel estimates on these graphs are proved in the library and are not assumed. The
[statement index](docs/MANUSCRIPT.md) lists the Lean form of each numbered statement, the
conventions, the graph used for the Vicsek set and the remarks that are not formalized.

## Build

Install [Elan](https://github.com/leanprover/elan) and run these commands.

```sh
git clone https://github.com/fbaudoin/WeakMono.git
cd WeakMono
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Statements.lean
```

The versions of Lean and Mathlib are fixed in [lean-toolchain](lean-toolchain) and
[lake-manifest.json](lake-manifest.json).

* [Audit.lean](Audit.lean) checks that no declaration of the library, private ones included,
  depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. In
  particular no proof uses `sorry`.
* [Statements.lean](Statements.lean) prints every statement of the index.

GitHub Actions runs the build and both checks.

## Use the library

```lean
import WeakMono

open WeakMono

#check @Main.A_weakMonotone
#check @Main.C_weakMonotone
#check @Cayley.isoperimetric
#check @Carpet.graph_subGaussian
```

Weighted graphs and the main hypotheses are defined in
[WeightedGraph.lean](WeakMono/Basic/WeightedGraph.lean). The kernels, the functionals and the
two properties $\mathrm P(p,\alpha)$ and $(\mathrm{WM}_{p,\alpha})$ are defined in
[Averaging.lean](WeakMono/Basic/Averaging.lean).

## Citation

For the mathematical results, cite the
[paper](https://arxiv.org/abs/2611.34017). For the formalization, use the
[software citation](CITATION.cff) and include the tag or commit you used.

## AI disclosure

The AI model Opus 5.5 carried out the Lean formalization, Sol 6.2 checked it, and Opus 5.6
polished it. The last step also added the statements and proofs listed in the
[changelog](CHANGELOG.md#added). The [manuscript](manuscript/2611.34017v1/arXiv.tex) has a
separate disclosure about its own preparation.

## Funding

![Funded by the European Union — European Research Council](docs/assets/eu-erc.svg)

This work is supported by the European Research Council (ERC) through the
[RanGe project](https://cordis.europa.eu/project/id/101199772)
(*Random dynamics and Geometric analysis*, grant agreement No. 101199772)
under the European Union’s Horizon Europe programme.

Funded by the European Union. Views and opinions expressed are however those
of the author(s) only and do not necessarily reflect those of the European
Union or the European Research Council Executive Agency. Neither the European
Union nor the granting authority can be held responsible for them.

## License

The Lean formalization is licensed under the [Apache License, Version 2.0](LICENSE). The
[manuscript](manuscript/2611.34017v1/arXiv.tex) is excluded from this software license.
