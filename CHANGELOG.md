# Changelog

## 2.0.0

The library now covers the uniform constants of the paper, the group inequalities displayed
after Theorem 8.1 and the examples `ℤ^d` and `H₃(ℤ)`. Some declarations are renamed or
removed, so code that uses version 1.1.0 may need changes.

### Added

* [MainTheorems.lean](WeakMono/MainTheorems.lean) states Theorems A–D. In each inequality the
  constant is chosen before the graph.
* Versions with the constant chosen before the graph or the measure space:
  * Theorem 2.6, the supported inequality of Corollary 2.7 and Corollary 2.8, in
    [UniformInequalities.lean](WeakMono/UniformInequalities.lean).
    A sequence of counterexamples with constants tending to infinity would give a counterexample
    on the disjoint union of the spaces;
  * Theorem B: `thmB_propP_uniform`, `thmB_weakMonotone_uniform`;
  * Proposition 5.1: `exists_wBE_uniform`;
  * Theorem C, Proposition 5.5 and Lemma 5.6: `thmC_wBE_uniform`, `thmC_weakMonotone_uniform`,
    `temporalReg_uniform`, `localPoissonEst_uniform`;
  * Theorem 6.3: `ball_heat_comparison_uniform`, `heat_weakMonotone_sigma_uniform`;
  * Corollary 8.2, in [GraphInequalities.lean](WeakMono/GraphInequalities.lean).
* [CayleyInequalities.lean](WeakMono/CayleyInequalities.lean): the Gagliardo–Nirenberg, Sobolev,
  Nash and isoperimetric inequalities on groups that satisfy `(V_D)`. The endpoint `D = 1` is
  included.
* [CayleyExamples.lean](WeakMono/CayleyExamples.lean): `ℤ^d` satisfies `(V_d)` and the discrete
  Heisenberg group satisfies `(V_4)`. Theorem 8.1 and the isoperimetric inequality follow for
  both.
* `critical_one_of_bounded_perimeter`: the last assertion of Proposition 7.8 with the
  hypotheses of the paper.
* Definitions with displayed constants: `PropPWith`, `WeakMonotoneWith`, `SubGaussianWith`,
  `WeakBEWith`, `EdgeSmoothingWith`, `LocalPoissonEstWith`, `TemporalRegWith`.
* [docs/MANUSCRIPT.md](docs/MANUSCRIPT.md), an index of the numbered statements, and
  [Statements.lean](Statements.lean), which checks every declaration of the index in CI.
  They replace `WeakMono_certificate_audit.md`.
* The Apache 2.0 license, a citation file, an AI disclosure and the acknowledgement of ERC
  funding.

### Changed

* `WeakMono/Basic.lean` (19,628 lines) is split into 30 modules in `WeakMono/Basic/`. The file
  `WeakMono/Basic.lean` imports them, so `import WeakMono.Basic` still works.
* `RieszThorinHyp` and `NPSSBound` are no longer hypotheses. The finite Riesz–Thorin theorem and
  the moment inequality of Naor, Peres, Schramm and Sheffield are now proved before the
  theorems that use them.
* `critH_p_comparison` no longer assumes that the set of admissible exponents is nonempty.
* In `thmB_key`, `thmB_key_s`, `thmB_fin` and `heatWM_fin` the constant is chosen before the
  graph, and `NH_rpow_le_annuli` displays its constants.
* Docstrings use the statement numbers of arXiv version 1.
* Theorems no longer carry unused instance arguments, deprecated Mathlib names are replaced,
  and `autoImplicit` is off.

### Renamed

| Version 1.1.0 | Now |
| --- | --- |
| `WeakMono/Certificates.lean` | `WeakMono/CutoffBounds.lean` |
| `WeakMono/Interpolation.lean` | `WeakMono/RieszThorin.lean` |
| `draft_critical_cutoffs` | `critB_ge_of_cutoffs` |
| `draft_walk_dimension_le` | `walkDimension_le_add_one` |
| `draft_product_sobolev_range` | `product_sobolev_range` |
| `draft_product_sobolev` | `product_sobolev_of_wBE` |
| `draft_heat_propP_one` | `heat_propP_one` |
| `critical_gasket_type_one` | `critical_one_of_bounded_gradient` |
| `heat_cutoff_uniform` | `heat_cutoff_all_centers` |
| `WeightedGraph.jensen_avg` | `jensen_avg` |

### Removed

* Declarations whose statement is contained in another one:

  | Version 1.1.0 | Use instead |
  | --- | --- |
  | `thmA_weakMonotone_all`, `thmA_propP_all` | `thmA_weakMonotone_uniform`, `thmA_propP_uniform` |
  | `thmB_propP_of_edgeSmoothing`, `thmB_propP_one` | `thmB_propP` |
  | `bridgeT_one_le`, `bridge_Lq` | `bridgeT_one_le_uniform`, `bridge_Lq_uniform` |
  | `tail_of_SG` | `tail_uniform` |
  | `ball_heat_comparison'`, `heat_weakMonotone_sigma'` | `ball_heat_comparison`, `heat_weakMonotone_sigma` |
  | `point_resistance_upper_of_subGaussian` | `point_resistance_upper_general_of_subGaussian` |

* `RieszThorinHyp` and `NPSSBound`, see above.
* The conditional results that assumed a parabolic Harnack inequality: `HarnackProp`,
  `HarnackHyp`, `wBE_of_harnack`, `heat_weakMonotone_of_harnack` and the auxiliary declarations
  `Nr`, `inCyl`, `OscB`, `osc_step`, `osc_iter`, `one_le_Nr`, `Nr_mono` and `four_Nr_le`.
  Proposition 5.1 is proved by a coupling and does not use them.

## 1.1.0

See the [release](https://github.com/fbaudoin/WeakMono/releases/tag/v1.1.0).

## 1.0.0

See the [release](https://github.com/fbaudoin/WeakMono/releases/tag/v1.0.0).
