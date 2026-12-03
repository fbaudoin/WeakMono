# WeakMono

Lean 4 formalization accompanying *Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs* by Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen ([arXiv:2611.34017v1](https://arxiv.org/abs/2611.34017v1)).

The repository includes the [original TeX source for arXiv v1](manuscript/2611.34017v1/arXiv.tex), submitted on 25 November 2026. The [certificate audit](WeakMono_certificate_audit.md) links the results in that version to the Lean declarations and records their scope and mathematical inputs.

## Build and check

Install [Lean with elan](https://lean-lang.org/install/). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean WeakMono/Basic.lean
lake env lean WeakMono/Certificates.lean
```

`lake build` checks both [the main formalization](WeakMono/Basic.lean) and [the supplementary certificates](WeakMono/Certificates.lean). The last two commands print their axiom dependencies. The Lean toolchain and the Mathlib revision are recorded in `lean-toolchain` and `lake-manifest.json`.

## Use the library

```lean
import WeakMono
```

This import exposes both modules. `WeightedGraph.critB` is the manuscript's extended-real ball exponent and takes the value `⊤` when no exponent is admissible. `WeightedGraph.critBReal` is the real infimum, and `critB_eq_coe_critBReal` gives agreement whenever an admissible exponent exists.

`thmA_weakMonotone_uniform` and `thmA_propP_uniform` state Theorem A with constants chosen before the graph. The [certificate audit](WeakMono_certificate_audit.md) records the mathematical inputs used by each statement.
