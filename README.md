# WeakMono

Lean 4 formalization of *Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs* by Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen. The repository bundles the [arXiv v1 manuscript](manuscript/2611.34017v1/arXiv.tex) and a [statement-by-statement Lean audit](WeakMono_certificate_audit.md). [arXiv:2611.34017v1](https://arxiv.org/abs/2611.34017v1)

## Build

Install Lean through [elan](https://lean-lang.org/install/) and run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The build uses Lean `v4.36.0-rc2` and Mathlib at commit `6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b`. The axiom audit checks the transitive dependencies of the library declarations against `propext`, `Classical.choice`, and `Quot.sound`. GitHub Actions runs the build and audit.

## Use the library

```lean
import WeakMono

#check WeakMono.WeightedGraph.thmA_weakMonotone_all
#check WeakMono.WeightedGraph.thmB_weakMonotone
#check WeakMono.WeightedGraph.thmC_weakMonotone_of_subGaussian
#check WeakMono.WeightedGraph.ball_weakMonotone_uniform
#check WeakMono.Carpet.crossingResistance_mul_div_le
#check WeakMono.Carpet.crossingResistance_le_mul
```

The concrete example namespaces are `WeakMono.Cayley`, `WeakMono.Vicsek`, `WeakMono.Gasket`, and `WeakMono.Carpet`. Each includes a two-sided heat-kernel theorem and the critical-exponent conclusions in the manuscript. The carpet walk dimension uses the resistance scale defined by the limit of roots of the finite crossing resistances. [Statement audit](WeakMono_certificate_audit.md)
