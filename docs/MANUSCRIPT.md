# Comparison with the paper

This page follows the numbering of arXiv version 1 of
[*Weak monotonicity, critical exponents, and Gagliardo–Nirenberg inequalities on weighted graphs*](https://arxiv.org/abs/2611.34017v1)
by Patricia Alonso Ruiz, Fabrice Baudoin and Li Chen. The
[TeX source](../manuscript/2611.34017v1/arXiv.tex) is in the repository.

Theorems A–D are collected in [MainTheorems.lean](../WeakMono/MainTheorems.lean).
[Statements.lean](../Statements.lean) contains a `#check` for every declaration in the
tables below.

## Conventions

* **Names.** The prefixes `WeakMono.` and `WeakMono.WeightedGraph.` are omitted.
* **Constants.** A star marks a statement in which the constant is chosen before the graph
  or the measure space. The constant then depends only on the exponents and on the constants
  in the hypotheses, which is the convention of the paper. In the other inequalities an
  unspecified constant is chosen after the graph. This concerns mainly Corollary 2.10, the
  perimeter estimates, Theorem 8.1 and Corollary 8.7.
* **Graphs.** The paper assumes that graphs are connected. In Lean, `G.Connected` is a
  hypothesis of the statements that need it.
* **Values.** The functionals and norms take values in `[0,∞]`. Statements about
  `f ∈ ℓ^p(V,m)` have the hypothesis `MemEllp G.m p f`.
* **Bounded functions.** In (wBE(κ)) and in the smoothing estimates, `‖f‖_∞` is replaced by
  any `M` with `|f| ≤ M`.
* **Energy.** `𝓔(f,f)` is `electricalEnergy f = ½ Σ_{x,y} c_{xy} |f(x) - f(y)|²`, and
  `gradNorm p f` is `(Σ_{x,y} c_{xy} |f(x) - f(y)|^p)^{1/p}`.

## Statement index

### Section 2: averaging kernels

| Paper | Lean | Remarks |
| --- | --- | --- |
| Definition 2.1 | [`IsAveraging`](../WeakMono/Basic/Averaging.lean), [`Kop`](../WeakMono/Basic/Averaging.lean), [`Nfun`](../WeakMono/Basic/Averaging.lean), [`besov`](../WeakMono/Basic/Averaging.lean) | The kernels, the operators `K_n`, the functionals `𝒩_{p,n}` and the seminorm. |
| Lemma 2.3 | [`Kop_summable`](../WeakMono/Basic/Averaging.lean), [`ellpNorm_sub_Kop_le`](../WeakMono/Basic/Averaging.lean), [`Nfun_comp_le`](../WeakMono/Basic/Averaging.lean) | Convergence of `K_n f`, the pseudo-Poincaré inequality and normal contractions. |
| Definitions 2.4 and 2.5 | [`PropP`](../WeakMono/Basic/Averaging.lean), [`PropPWith`](../WeakMono/Basic/Averaging.lean), [`WeakMonotone`](../WeakMono/Basic/Averaging.lean), [`WeakMonotoneWith`](../WeakMono/Basic/Averaging.lean) | `P(p,α)` and `(WM_{p,α})`. The versions `With` display the constant. |
| Theorem 2.6 | [`abstract_gagliardoNirenberg_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`abstract_gagliardoNirenberg_infTimeEnergy_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`abstract_gagliardoNirenberg`](../WeakMono/AbstractGN.lean), [`abstract_gagliardoNirenberg_infTimeEnergy`](../WeakMono/AbstractGN.lean) | All finite and infinite exponents `a`, `b`, with the restriction at the critical exponent. The second statement has the infimum over reference times. |
| Corollary 2.7 | [`abstract_supported_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`abstract_supported_infTimeEnergy_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`sobolev_of_P`](../WeakMono/Basic/SobolevInequality.lean), [`nash_of_P`](../WeakMono/Basic/KernelPerimeterAndNash.lean), [`gn_critical`](../WeakMono/Basic/GagliardoNirenberg.lean), [`linfty_of_P_critical`](../WeakMono/Basic/SobolevInequality.lean), [`linfty_of_P_super`](../WeakMono/Basic/GagliardoNirenberg.lean), [`abstract_supported`](../WeakMono/SupportedGN.lean), [`abstract_supported_infTimeEnergy`](../WeakMono/SupportedGN.lean) | The inequality for functions supported in a set of finite mass, and the special cases of Theorem 2.6. The uniform form of these cases is contained in the uniform form of Theorem 2.6. |
| Corollary 2.8 | [`critical_exponential_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`critical_exponential_infTimeEnergy_uniform_space`](../WeakMono/UniformInequalities.lean)\*, [`critical_exponential_on_sets`](../WeakMono/SupportedGN.lean), [`critical_exponential_on_sets_infTimeEnergy`](../WeakMono/SupportedGN.lean) | The exponential and logarithmic estimates. The logarithm contains the infimum of the atom masses. |
| Definition 2.9 | [`kernelSetPerimeter`](../WeakMono/KernelPerimeter.lean), [`Nfun_one_indicator_eq_cut`](../WeakMono/KernelPerimeter.lean), [`kernelSetPerimeter_comparison`](../WeakMono/KernelPerimeter.lean) | The kernel perimeter and its comparison with `P(1,α)`. |
| Corollary 2.10 | [`kernel_isoperimetry_all_sets`](../WeakMono/KernelPerimeter.lean), [`sobolev_one_iff_set_perimeter`](../WeakMono/KernelPerimeter.lean), [`supNorm_one_iff_set_perimeter`](../WeakMono/KernelPerimeter.lean), [`kernelSetPerimeter_coarea`](../WeakMono/KernelPerimeter.lean) | The inequalities on all sets of finite mass, their equivalence and the coarea formula. |

### Section 3: weighted graphs

| Paper | Lean | Remarks |
| --- | --- | --- |
| Section 3.1 | [`WeightedGraph`](../WeakMono/Basic/WeightedGraph.lean), [`heatKernel`](../WeakMono/Basic/WeightedGraph.lean), [`gradNorm`](../WeakMono/Basic/WeightedGraph.lean), [`Per`](../WeakMono/Basic/WeightedGraph.lean) | Loops are allowed, conductances are symmetric and every vertex has finitely many neighbours and positive mass. |
| Definitions 3.1, 3.5 and 3.6 | [`EdgeLB`](../WeakMono/Basic/WeightedGraph.lean), [`DiagLB`](../WeakMono/Basic/WeightedGraph.lean), [`VolGrowth`](../WeakMono/Basic/WeightedGraph.lean), [`SubGaussian`](../WeakMono/Basic/WeightedGraph.lean), [`SubGaussianWith`](../WeakMono/Basic/WeightedGraph.lean) | The conditions `(p₀)`, (LB), `(V_{d_f})` and `(SG_{d_f,d_w})`. The lower bound in (SG) is for the sum of two consecutive times. |
| Remarks 3.2 and 3.4 | [`controlled_weights_iff`](../WeakMono/Consequences.lean), [`conductance_comparable_of_edgeLB`](../WeakMono/Consequences.lean) |  |
| Proposition 3.7 | [`mass_lower_uniform`](../WeakMono/Basic/BallHeatComparison.lean)\*, [`vol_upper_uniform`](../WeakMono/Basic/BallHeatComparison.lean)\*, [`vol_lower_uniform`](../WeakMono/Basic/BallHeatComparison.lean)\*, [`volGrowth_of_SG`](../WeakMono/Basic/BallHeatComparison.lean), [`doubling_of_subGaussian`](../WeakMono/Consequences.lean) |  |

### Section 4: heat kernel weak monotonicity

| Paper | Lean | Remarks |
| --- | --- | --- |
| Proposition 4.1 | [`NH_one`](../WeakMono/Basic/WeightedGraph.lean), [`NH_two_mul`](../WeakMono/Basic/HeatMonotonicity.lean), [`NH_mul_rpow_le`](../WeakMono/Basic/HeatMonotonicity.lean), [`besov_eq_gradNorm`](../WeakMono/Basic/HeatMonotonicity.lean) |  |
| Lemma 4.2 | [`NH_add_le`](../WeakMono/Basic/WeightedGraph.lean), [`NH_two_mul_le`](../WeakMono/Basic/WeightedGraph.lean), [`NH_le_of_le`](../WeakMono/Basic/WeightedGraph.lean) |  |
| Lemma 4.3 | [`npssBound_real`](../WeakMono/ReversibleMoment.lean), [`NH_mul_le_sqrt`](../WeakMono/Basic/HeatMonotonicity.lean) | The moment inequality of Naor, Peres, Schramm and Sheffield is proved on finite reversible chains, with the factor `16√(pn)`. |
| Theorem 4.4 (Theorem A) | [`Main.A_weakMonotone`](../WeakMono/MainTheorems.lean)\*, [`Main.A_propP`](../WeakMono/MainTheorems.lean)\*, [`Main.A_identity`](../WeakMono/MainTheorems.lean) |  |
| Definition 4.5 | [`WeakBE`](../WeakMono/Basic/WeightedGraph.lean), [`WeakBEWith`](../WeakMono/Basic/WeightedGraph.lean) |  |
| Theorem 4.6 (Theorem B, second part) | [`Main.B_weakMonotone`](../WeakMono/MainTheorems.lean)\*, [`thmB_weakMonotone`](../WeakMono/Basic/BakryEmeryMonotonicity.lean) |  |
| Lemma 4.7 | [`heatKernel_dilation_uniform`](../WeakMono/Basic/HeatKernelDilation.lean)\*, [`heatKernel_dilation`](../WeakMono/Basic/HeatKernelDilation.lean) |  |
| Remark 4.8 | [`bridgeTerm_pairNorm_le`](../WeakMono/Bridge.lean), [`bridgeTerm_Linfty_le`](../WeakMono/Bridge.lean), [`bridge_pairNorm_le`](../WeakMono/Bridge.lean), [`bridge_swap`](../WeakMono/Bridge.lean) |  |
| Lemmas 4.9–4.12 | [`bridge_identity_full`](../WeakMono/Bridge.lean), [`bridge_L2_full`](../WeakMono/Bridge.lean), [`bridge_Linfty_full`](../WeakMono/Bridge.lean), [`bridge_Lq_full`](../WeakMono/Bridge.lean) | The bridge operator on the full pair spaces. The pairing identity includes absolute convergence. |
| Theorem 4.13 (Theorem B, first part) | [`Main.B_propP`](../WeakMono/MainTheorems.lean)\*, [`thmB_propP_uniform`](../WeakMono/Basic/BridgeOperator.lean)\*, [`thmB_propP`](../WeakMono/Basic/BridgeOperator.lean) | `thmB_propP` assumes edge smoothing as in Theorem 4.13, and `Main.B_propP` assumes (wBE(κ)) as in Theorem B. The finite-dimensional Riesz–Thorin theorem is `rieszThorin_finite`. |

### Section 5: weak Bakry–Émery estimates

| Paper | Lean | Remarks |
| --- | --- | --- |
| Proposition 5.1 | [`exists_wBE_uniform`](../WeakMono/Coupling.lean)\*, [`exists_wBE_le_one_of_subGaussian`](../WeakMono/Coupling.lean) |  |
| Remark 5.2 | [`PeriodicLine.graph_subGaussian`](../WeakMono/PeriodicLine.lean), [`PeriodicLine.not_weakBE`](../WeakMono/PeriodicLine.lean) | The simple random walk on `ℤ`. |
| Theorem 5.3 (Theorem C) | [`Main.C_weakBakryEmery`](../WeakMono/MainTheorems.lean)\*, [`Main.C_weakMonotone`](../WeakMono/MainTheorems.lean)\*, [`wBE_strong_recurrence`](../WeakMono/Poisson.lean), [`thmC_weakMonotone_of_subGaussian`](../WeakMono/Poisson.lean) | The hypothesis `1 ≤ d_f` of the paper is not needed. |
| Proposition 5.4 | [`electricalEnergy_eq`](../WeakMono/EffectiveResistance.lean), [`effectiveResistance_point_dual`](../WeakMono/EffectiveResistance.lean), [`resistance_growth_of_subGaussian`](../WeakMono/EffectiveResistance.lean) | Point-to-point and annular resistances. |
| Proposition 5.5 | [`temporalReg_uniform`](../WeakMono/Temporal.lean)\*, [`heatKernel_time_difference_all`](../WeakMono/Temporal.lean), [`heatKernel_time_difference_polynomial`](../WeakMono/Temporal.lean), [`temporalReg_of_subGaussian`](../WeakMono/Temporal.lean) |  |
| Lemma 5.6 | [`localPoissonEst_uniform`](../WeakMono/Poisson.lean)\*, [`localPoissonEst_of_subGaussian`](../WeakMono/Poisson.lean) |  |

### Section 6: ball averages

| Paper | Lean | Remarks |
| --- | --- | --- |
| Definition 6.1 | [`Bfun`](../WeakMono/Basic/BallAverages.lean) |  |
| Theorem 6.2 (Theorem D) | [`Main.D_ball`](../WeakMono/MainTheorems.lean)\*, [`ball_weakMonotone`](../WeakMono/Basic/BallAverages.lean), [`ballAveraging_weakMonotone`](../WeakMono/BallPerimeter.lean) | The last statement is for integer radii. |
| Theorem 6.3 | [`ball_heat_comparison_uniform`](../WeakMono/Basic/BallHeatComparison.lean)\*, [`heat_weakMonotone_sigma_uniform`](../WeakMono/Basic/BallHeatComparison.lean)\*, [`ball_heat_comparison`](../WeakMono/Basic/BallHeatComparison.lean), [`heat_weakMonotone_sigma`](../WeakMono/Basic/BallHeatComparison.lean) |  |
| Remark 6.4 | [`sigma_div_sub_beta`](../WeakMono/Consequences.lean), [`beta_lt_sigma_div`](../WeakMono/Consequences.lean) |  |
| Perimeters after Theorem 6.3 | [`ballKernel_perimeter_of_subGaussian`](../WeakMono/BallPerimeter.lean), [`ballKernel_perimeter_of_edgeLB`](../WeakMono/BallPerimeter.lean) |  |

### Section 7: critical exponents

| Paper | Lean | Remarks |
| --- | --- | --- |
| Definition 7.1 | [`critH`](../WeakMono/Basic/CriticalExponents.lean), [`critB`](../WeakMono/Basic/CriticalExponents.lean), [`BallAdmissible`](../WeakMono/Basic/BallHeatComparison.lean) | The infimum over the empty set is `∞`. |
| Proposition 7.2 | [`critical_comparison`](../WeakMono/Basic/BallHeatComparison.lean), [`critB_eq_dw_mul_critH`](../WeakMono/Basic/StronglyRecurrent.lean) |  |
| Proposition 7.3 | [`propP_p_comparison`](../WeakMono/Basic/ExponentComparison.lean), [`weakMonotone_p_comparison`](../WeakMono/Basic/ExponentComparison.lean), [`critH_p_comparison`](../WeakMono/Basic/BallKernels.lean), [`ballAdmissible_p_comparison`](../WeakMono/Basic/BallKernels.lean), [`critB_p_comparison`](../WeakMono/Basic/BallKernels.lean) |  |
| Proposition 7.4 | [`critB_ge_of_cutoffs`](../WeakMono/CutoffBounds.lean) |  |
| Theorem 7.5 | [`critB_bounds_of_edgeLB`](../WeakMono/Basic/RoughIsometry.lean), [`critical_heat_bounds`](../WeakMono/Consequences.lean), [`critical_heat_upper_wBE`](../WeakMono/Consequences.lean), [`critical_heat_lower_wBE`](../WeakMono/Consequences.lean), [`critical_two_and_limit`](../WeakMono/Basic/CriticalExponents.lean) |  |
| Corollary 7.6 | [`critical_of_walkDimension_eq_volume_add_one`](../WeakMono/Consequences.lean) | Both exponents, their attainment and both weak monotonicity estimates. |
| Remark 7.7 | [`ballAdmissible_of_meanPoincare`](../WeakMono/Poincare.lean), [`critB_eq_of_poincare_cutoffs`](../WeakMono/Basic/LocalPoincare.lean) |  |
| Proposition 7.8 | [`propP_one_iff_finite_perimeter`](../WeakMono/PerimeterTests.lean), [`ballAdmissible_one_iff_finite_perimeter`](../WeakMono/PerimeterTests.lean), [`critical_one_of_bounded_perimeter`](../WeakMono/PerimeterTests.lean) | The first two hold for arbitrary positive vertex masses. |
| Proposition 7.9 | [`propP_tpow_iff`](../WeakMono/Basic/TensorPowers.lean), [`ballAdmissible_tpow_iff`](../WeakMono/Basic/TensorPowers.lean), [`critH_tpow`](../WeakMono/Basic/TensorPowers.lean), [`critB_tpow`](../WeakMono/Basic/TensorPowers.lean) | `tpow n` is the tensor power with `n + 1` factors. |
| Proposition 7.10 | [`crit_roughIsometry`](../WeakMono/Basic/StronglyRecurrent.lean), [`critB_roughIsometry_edge`](../WeakMono/Basic/StronglyRecurrent.lean) |  |

### Section 8: applications and examples

| Paper | Lean | Remarks |
| --- | --- | --- |
| Theorem 8.1 | [`Cayley.subGaussian`](../WeakMono/CayleyLower.lean), [`Cayley.gaussian_gradient`](../WeakMono/CayleyUpper.lean), [`Cayley.weakBE_one`](../WeakMono/CayleyRegularity.lean), [`Cayley.weakMonotone`](../WeakMono/CayleyRegularity.lean) | The Gaussian estimates are proved from `(V_D)`. |
| Inequalities after Theorem 8.1 | [`Cayley.gagliardoNirenberg`](../WeakMono/CayleyInequalities.lean), [`Cayley.sobolev`](../WeakMono/CayleyInequalities.lean), [`Cayley.sobolev_endpoint`](../WeakMono/CayleyInequalities.lean), [`Cayley.nash`](../WeakMono/CayleyInequalities.lean), [`Cayley.isoperimetric`](../WeakMono/CayleyInequalities.lean) |  |
| `ℤ^d` and the discrete Heisenberg group | [`Cayley.Lattice.volGrowth`](../WeakMono/CayleyExamples.lean), [`Cayley.Heisenberg.volGrowth`](../WeakMono/CayleyExamples.lean), [`Cayley.lattice_weakMonotone`](../WeakMono/CayleyExamples.lean), [`Cayley.heisenberg_weakMonotone`](../WeakMono/CayleyExamples.lean), [`Cayley.lattice_isoperimetric`](../WeakMono/CayleyExamples.lean), [`Cayley.heisenberg_isoperimetric`](../WeakMono/CayleyExamples.lean) | The volume growth, with `D = d` and `D = 4`, is proved by counting. The Bass–Guivarc’h formula is not used. |
| Theorem 2.6 on graphs | [`gagliardoNirenberg_uniform`](../WeakMono/GraphInequalities.lean)\* | Under (LB), (SG) and `P(p,α)`. |
| Corollary 8.2 | [`linfty_strongly_recurrent_uniform`](../WeakMono/GraphInequalities.lean)\*, [`nash_strongly_recurrent_uniform`](../WeakMono/GraphInequalities.lean)\*, [`supported_strongly_recurrent_uniform`](../WeakMono/GraphInequalities.lean)\*, [`linfty_gn_strongly_recurrent`](../WeakMono/Consequences.lean), [`linfty_sobolev_strongly_recurrent`](../WeakMono/Consequences.lean), [`nash_strongly_recurrent`](../WeakMono/Consequences.lean), [`supported_strongly_recurrent`](../WeakMono/Consequences.lean) |  |
| Inequalities after Corollary 8.2 | [`nash_two_strongly_recurrent`](../WeakMono/Consequences.lean), [`faberKrahn_strongly_recurrent`](../WeakMono/Consequences.lean) | The case `p = 2`. |
| Example 8.3 | [`Vicsek.graph_subGaussian`](../WeakMono/VicsekHeat.lean), [`Vicsek.graph_critical`](../WeakMono/VicsekHeat.lean), [`Vicsek.supported_exponent_lower`](../WeakMono/VicsekHeat.lean) | See [the note on the Vicsek graph](#the-vicsek-graph). |
| Example 8.4 | [`Gasket.graph_subGaussian`](../WeakMono/GasketHeat.lean), [`Gasket.graph_weakBE`](../WeakMono/GasketHeat.lean), [`Gasket.graph_critical_one`](../WeakMono/GasketHeat.lean), [`Gasket.graph_critical_two_and_limit`](../WeakMono/GasketHeat.lean), [`Gasket.graph_critical_le_two`](../WeakMono/GasketHeat.lean), [`Gasket.graph_critical_ge_two`](../WeakMono/GasketHeat.lean) |  |
| Example 8.5 | [`Carpet.graph_adj_iff_share_side`](../WeakMono/CarpetRealization.lean), [`Carpet.crossingResistance_mul_div_le`](../WeakMono/CarpetInterpolation.lean), [`Carpet.crossingResistance_le_mul`](../WeakMono/CarpetRouting.lean), [`Carpet.tendsto_crossingResistance_root`](../WeakMono/CarpetScaling.lean), [`Carpet.crossingExponent_pos_lt_one`](../WeakMono/CarpetScaling.lean), [`Carpet.graph_subGaussian`](../WeakMono/CarpetHeat.lean), [`Carpet.graph_weakBE`](../WeakMono/CarpetHeat.lean), [`Carpet.graph_weakMonotone`](../WeakMono/CarpetHeat.lean), [`Carpet.graph_critical_two_and_limit`](../WeakMono/CarpetHeat.lean), [`Carpet.graph_critical_le_two`](../WeakMono/CarpetHeat.lean), [`Carpet.graph_critical_ge_two`](../WeakMono/CarpetHeat.lean) | The walk dimension is `log₃(8ρ)`, where `ρ` is the limit of the `n`-th roots of the crossing resistances, and `0 < d_w - d_f < 1`. |
| Proposition 8.6 | [`tpow_product`](../WeakMono/Basic/TensorPowers.lean) |  |
| Corollary 8.7 | [`product_sobolev_strongly_recurrent`](../WeakMono/Consequences.lean), [`critical_product_gn`](../WeakMono/Basic/TensorProduct.lean), [`critical_product_log_all_sets`](../WeakMono/Consequences.lean), [`product_isoperimetry_strongly_recurrent`](../WeakMono/Consequences.lean), [`product_nash_strongly_recurrent`](../WeakMono/Consequences.lean) |  |

## The Vicsek graph

For the planar Vicsek graph the paper refers to the literature. In
[Vicsek.lean](../WeakMono/Vicsek.lean) the vertices are the retained unit squares, and two
squares are adjacent when they meet at a corner. In another common model the vertices are
the centres and the corners of these squares, and each centre is joined to its four corners.

The map from a square to its centre doubles the graph distance, and every corner is adjacent
to a centre, so it is a rough isometry. Proposition 7.10 therefore gives the same critical
exponents on both graphs once the hypotheses of that proposition are known for the second
one. This comparison is not formalized. The theorems of Example 8.3 are proved on the graph
of squares.

## What is not formalized

* Remark 2.2, which compares the definition with that of Kaimanovich, and Remark 3.3 on the
  spectrum and the analyticity of the semigroup. No proof in the library uses them.
* The transfer of heat kernel estimates from the simple random walk to the lazy walk at the
  beginning of Section 8.3. The library proves the estimates for the lazy walk directly.
* The numerical value of the walk dimension of the Sierpiński carpet in Example 8.5, which the
  paper quotes from the literature.
* The comparisons with exponents and inequalities in other papers, and the statements on
  manifolds and continuous fractals in the introduction.
