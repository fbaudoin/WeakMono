# WeakMono manuscript audit

This table follows the numbering of *Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs* by Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen. The Lean names are given without the `WeakMono` prefix. Names for graph results are under `WeightedGraph` unless the table specifies a different namespace. [arXiv v1 TeX source](manuscript/2611.34017v1/arXiv.tex)

The manuscript-level theorems retain their mathematical hypotheses. The library proves the reversible-chain moment bound, finite weighted interpolation, temporal regularity, and the local Poisson estimate used to discharge auxiliary hypotheses in the proofs of Theorems A–C. Some earlier declarations expose those estimates as arguments and remain available for use with other proofs.

## Averaging kernels and discrete semigroups

| Manuscript | Lean statements |
| --- | --- |
| §2.1, normalization, averaging functionals and pseudo-Poincaré | `IsAveraging`, `Kop`, `Nfun`, `besov`, `Kop_summable`, `ellpNorm_sub_Kop_le`, and `Nfun_comp_le`. [Basic.lean](WeakMono/Basic.lean) |
| Theorem 2.6, abstract Gagliardo–Nirenberg | `abstract_gagliardoNirenberg` includes all finite and infinite exponent cases and the critical restriction. `abstract_gagliardoNirenberg_infTimeEnergy` takes the infimum over positive reference times. [AbstractGN.lean](WeakMono/AbstractGN.lean) |
| Corollary 2.7, Sobolev, Nash, critical and supported estimates | `sobolev_of_P`, `nash_of_P`, `gn_critical`, `linfty_of_P_critical`, and the corresponding reference-time versions. The single theorem with the infimum covers the first four exponent choices. `abstract_supported` and `abstract_supported_infTimeEnergy` use every finite-mass support. [Basic.lean](WeakMono/Basic.lean), [AbstractGN.lean](WeakMono/AbstractGN.lean), [SupportedGN.lean](WeakMono/SupportedGN.lean) |
| Corollary 2.8, exponential and logarithmic estimates | `critical_exponential_on_sets` and `critical_exponential_on_sets_infTimeEnergy`. The logarithm uses the infimum of all atom masses. [SupportedGN.lean](WeakMono/SupportedGN.lean) |
| Definition 2.9 and Corollary 2.10, kernel perimeter | `kernelSetPerimeter`, `Nfun_one_indicator_eq_cut`, `kernelSetPerimeter_comparison`, and `kernelSetPerimeter_coarea` formalize the perimeter and its basic properties. `kernel_isoperimetry_all_sets` derives the inequalities under the ultracontractivity and uniform positive mass hypotheses. `sobolev_one_iff_set_perimeter` and `supNorm_one_iff_set_perimeter` prove the equivalence on all finite-mass sets using kernel normalization and P(1, α). [KernelPerimeter.lean](WeakMono/KernelPerimeter.lean) |
| §3, weighted graphs, heat kernel and volume growth | `WeightedGraph`, `DiagLB`, `EdgeLB`, `VolGrowth`, `SubGaussian`, `volGrowth_of_SG`, `mass_lower_of_SG`, `vol_upper_of_SG`, and `doubling_of_subGaussian` at every nonnegative radius. `controlled_weights_iff` and `conductance_comparable_of_edgeLB` record the controlled-weight comparisons. The lower heat-kernel estimate uses consecutive times. [Basic.lean](WeakMono/Basic.lean), [Consequences.lean](WeakMono/Consequences.lean) |
| Proposition 4.1 and the comparison of times | `NH_one`, `besov_eq_gradNorm`, `NH_two_mul_le`, `NH_le_of_le`, and `infTimeEnergy_heat_gradient`. The electrical energy includes the factor ½ in the directed conductance sum. [Basic.lean](WeakMono/Basic.lean), [Consequences.lean](WeakMono/Consequences.lean), [EffectiveResistance.lean](WeakMono/EffectiveResistance.lean) |
| Theorem A / Theorem 4.4 | `npssBound_real`, `thmA_weakMonotone_all`, and `thmA_propP_all`. For p > 2, the reversible-chain estimate uses the factor 16√(pt) on the Lᵖ norm of the one-step increment. Each constant is chosen before the graph. [ReversibleMoment.lean](WeakMono/ReversibleMoment.lean) |
| Lemma 4.7 and the bridge estimates in §4.2 | `heatKernel_dilation`, `bridge_identity_full`, `bridge_L2_full`, `bridge_Linfty_full`, and `bridge_Lq_full`. The pairing identity includes absolute convergence at p = 1 and for 1 < p < ∞. `bridgeTerm_pairNorm_le`, `bridgeTerm_Linfty_le`, `bridge_pairNorm_le`, `bridge_Linfty_contraction`, and `bridge_swap` give contraction, the full operator bound and symmetry. [Basic.lean](WeakMono/Basic.lean), [Bridge.lean](WeakMono/Bridge.lean) |
| Theorem B / Theorems 4.6 and 4.13 | `rieszThorin_finite`, `thmB_weakMonotone`, and `thmB_propP_of_edgeSmoothing`. The second statement has the manuscript's edge-smoothing hypothesis. [Interpolation.lean](WeakMono/Interpolation.lean) |
| Proposition 5.1, sub-Gaussian bounds imply a positive regularity exponent | `exists_wBE_le_one_of_subGaussian` uses a reversible-chain coupling on connected graphs under (LB) and (SG). `PeriodicLine.graph_subGaussian` and `PeriodicLine.not_weakBE` verify the non-lazy integer-line example. [Coupling.lean](WeakMono/Coupling.lean), [PeriodicLine.lean](WeakMono/PeriodicLine.lean) |
| Theorem C / Theorem 5.3 | `wBE_strong_recurrence` and `thmC_weakMonotone_of_subGaussian` use connectedness, (LB), (SG), and d_f < d_w. [Poisson.lean](WeakMono/Poisson.lean) |
| Definition of resistance and Proposition 5.4 | `effectiveResistance`, `electricalEnergy_eq`, `effectiveResistance_point_dual`, and `resistance_growth_of_subGaussian`, including point and annular growth. [EffectiveResistance.lean](WeakMono/EffectiveResistance.lean) |
| Proposition 5.5 and Lemma 5.6 | `heatKernel_time_difference_all`, `heatKernel_time_difference_polynomial`, `temporalReg_of_subGaussian`, and `localPoissonEst_of_subGaussian`. [Temporal.lean](WeakMono/Temporal.lean), [Poisson.lean](WeakMono/Poisson.lean) |

## Ball averages and critical exponents

| Manuscript | Lean statements |
| --- | --- |
| Theorem D / Theorem 6.2 | `ball_weakMonotone_uniform` has the manuscript's dependence on p, d_f, m_*, c_V, and C_V. `ballAveraging_weakMonotone` gives the integer-time consequence. [Basic.lean](WeakMono/Basic.lean), [BallPerimeter.lean](WeakMono/BallPerimeter.lean) |
| Theorem 6.3 and the comparisons after it | `ball_heat_comparison`, `heat_weakMonotone_sigma`, `sigma_div_sub_beta`, `beta_lt_sigma_div`, `ballKernel_perimeter_of_subGaussian`, and `ballKernel_perimeter_of_edgeLB`. [Basic.lean](WeakMono/Basic.lean), [Consequences.lean](WeakMono/Consequences.lean), [BallPerimeter.lean](WeakMono/BallPerimeter.lean) |
| Definition 7.1 and Propositions 7.2–7.3 | `critH`, `critB`, `critB_eq_dw_mul_critH`, `propP_p_comparison`, `weakMonotone_p_comparison`, `critH_p_comparison`, and `critB_p_comparison`. The empty ball admissibility set has critical exponent ∞. [Basic.lean](WeakMono/Basic.lean) |
| Proposition 7.4 and the local Poincaré remark | `draft_critical_cutoffs`, `ballAdmissible_of_meanPoincare`, and `critB_eq_of_poincare_cutoffs`. The cutoff bound uses lower volume growth. [Certificates.lean](WeakMono/Certificates.lean), [Poincare.lean](WeakMono/Poincare.lean), [Basic.lean](WeakMono/Basic.lean) |
| Theorem 7.5 and Corollary 7.6 | `critB_bounds_of_edgeLB`, `critical_heat_bounds`, `critical_heat_upper_wBE`, `critical_heat_lower_wBE`, `critical_two_and_limit`, and `critical_of_walkDimension_eq_volume_add_one`. Includes both attained exponents and both weak-monotonicity estimates in Corollary 7.6. [Basic.lean](WeakMono/Basic.lean), [Consequences.lean](WeakMono/Consequences.lean) |
| Proposition 7.8, perimeter tests | `propP_one_iff_finite_perimeter`, `ballAdmissible_one_iff_finite_perimeter`, and `alpha_one_of_bounded_perimeter`. The first two results cover graphs with arbitrary positive vertex masses. [PerimeterTests.lean](WeakMono/PerimeterTests.lean), [Basic.lean](WeakMono/Basic.lean) |
| Propositions 7.9 and 7.10 | `propP_tpow_iff`, `ballAdmissible_tpow_iff`, `critH_tpow`, `critB_tpow`, `crit_roughIsometry`, and `critB_roughIsometry_edge`. The tensor kernel updates all coordinates simultaneously. [Basic.lean](WeakMono/Basic.lean) |

## Applications and concrete graphs

| Manuscript | Lean statements |
| --- | --- |
| Theorem 8.1, polynomial-growth Cayley graphs | `Cayley.subGaussian`, `Cayley.gaussian_gradient`, `Cayley.weakBE_one`, and `Cayley.weakMonotone`. Polynomial volume growth supplies both Gaussian estimates and the weak Bakry–Émery exponent. The edge conductances give the lazy walk with counting measure. [Cayley.lean](WeakMono/Cayley.lean), [CayleyUpper.lean](WeakMono/CayleyUpper.lean), [CayleyLower.lean](WeakMono/CayleyLower.lean), [CayleyRegularity.lean](WeakMono/CayleyRegularity.lean) |
| Corollary 8.2, strongly recurrent inequalities | `linfty_sobolev_strongly_recurrent`, `linfty_gn_strongly_recurrent`, `nash_strongly_recurrent`, `supported_strongly_recurrent`, `nash_two_strongly_recurrent`, and `faberKrahn_strongly_recurrent`. [Consequences.lean](WeakMono/Consequences.lean) |
| Example 8.3, planar Vicsek graph | `Vicsek.graph_subGaussian` and `Vicsek.graph_critical` use an explicit cell cutoff and prove the exact two exponents and both weak-monotonicity estimates for every 1 ≤ p < ∞. `Vicsek.supported_exponent_lower` proves sharpness of the supported inequality. [Vicsek.lean](WeakMono/Vicsek.lean), [VicsekEnergy.lean](WeakMono/VicsekEnergy.lean), [VicsekHeat.lean](WeakMono/VicsekHeat.lean) |
| Example 8.4, Sierpiński gasket | `Gasket.exists_harmonic`, `Gasket.cell_mass_lower`, `Gasket.cell_mass_upper`, `Gasket.cell_perimeter_le`, `Gasket.graph_subGaussian`, and `Gasket.graph_critical_one`. The same module contains the p = 2, other p, and limiting conclusions. [GasketInterpolation.lean](WeakMono/GasketInterpolation.lean), [GasketHeat.lean](WeakMono/GasketHeat.lean) |
| Example 8.5, Sierpiński carpet | `Carpet.unitSquare_subset_preCarpet` and `Carpet.graph_adj_iff_share_side` identify the square-centre model. `Carpet.exists_face_routes` and `Carpet.crossingResistance_le_mul` give the upper crossing bound. `Carpet.crossingResistance_mul_div_le` and `Carpet.exists_block_cutoff` give the lower crossing bound and cutoff construction. `Carpet.tendsto_crossingResistance_root` identifies the resistance scale used by `Carpet.graph_subGaussian`. The critical-exponent conclusions are in the same heat module. [CarpetRealization.lean](WeakMono/CarpetRealization.lean), [CarpetRouting.lean](WeakMono/CarpetRouting.lean), [CarpetInterpolation.lean](WeakMono/CarpetInterpolation.lean), [CarpetScaling.lean](WeakMono/CarpetScaling.lean), [CarpetHeat.lean](WeakMono/CarpetHeat.lean) |
| Proposition 8.6 and Corollary 8.7, products | `tpow_product`, `product_sobolev_strongly_recurrent`, `critical_product_gn`, `critical_product_log_all_sets`, `product_isoperimetry_strongly_recurrent`, and `product_nash_strongly_recurrent`. A value of `n` in the tensor-power interface corresponds to n + 1 factors. [Basic.lean](WeakMono/Basic.lean), [Consequences.lean](WeakMono/Consequences.lean) |

The estimated decimal for the carpet walk dimension in Example 8.5 is a numerical value reported in the manuscript's references. The Lean statement identifies the dimension as log₃(8ρ), with ρ characterized by finite network resistances. The audit covers the mathematical assertions of the weighted-graph manuscript. Its bibliography also discusses independent results for continuum fractals and fractional operators.

## Reproduce the checks

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` checks the transitive axiom dependencies of the declarations exposed by the root library, including the project’s private declarations. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. Individual declarations can also be inspected with Lean's `#print axioms` command.
