import WeakMono

/-! The statements listed in `docs/MANUSCRIPT.md`, in the same order. CI elaborates this file, so
a renamed or removed declaration is reported. Run it with `lake env lean Statements.lean`. -/

/-! ### Section 2: averaging kernels -/

#check @WeakMono.IsAveraging
#check @WeakMono.Kop
#check @WeakMono.Nfun
#check @WeakMono.besov
#check @WeakMono.Kop_summable
#check @WeakMono.ellpNorm_sub_Kop_le
#check @WeakMono.Nfun_comp_le
#check @WeakMono.PropP
#check @WeakMono.PropPWith
#check @WeakMono.WeakMonotone
#check @WeakMono.WeakMonotoneWith
#check @WeakMono.abstract_gagliardoNirenberg_uniform_space
#check @WeakMono.abstract_gagliardoNirenberg_infTimeEnergy_uniform_space
#check @WeakMono.abstract_gagliardoNirenberg
#check @WeakMono.abstract_gagliardoNirenberg_infTimeEnergy
#check @WeakMono.abstract_supported_uniform_space
#check @WeakMono.abstract_supported_infTimeEnergy_uniform_space
#check @WeakMono.sobolev_of_P
#check @WeakMono.nash_of_P
#check @WeakMono.gn_critical
#check @WeakMono.linfty_of_P_critical
#check @WeakMono.linfty_of_P_super
#check @WeakMono.abstract_supported
#check @WeakMono.abstract_supported_infTimeEnergy
#check @WeakMono.critical_exponential_uniform_space
#check @WeakMono.critical_exponential_infTimeEnergy_uniform_space
#check @WeakMono.critical_exponential_on_sets
#check @WeakMono.critical_exponential_on_sets_infTimeEnergy
#check @WeakMono.kernelSetPerimeter
#check @WeakMono.Nfun_one_indicator_eq_cut
#check @WeakMono.kernelSetPerimeter_comparison
#check @WeakMono.kernel_isoperimetry_all_sets
#check @WeakMono.sobolev_one_iff_set_perimeter
#check @WeakMono.supNorm_one_iff_set_perimeter
#check @WeakMono.kernelSetPerimeter_coarea

/-! ### Section 3: weighted graphs -/

#check @WeakMono.WeightedGraph
#check @WeakMono.WeightedGraph.heatKernel
#check @WeakMono.WeightedGraph.gradNorm
#check @WeakMono.WeightedGraph.Per
#check @WeakMono.WeightedGraph.EdgeLB
#check @WeakMono.WeightedGraph.DiagLB
#check @WeakMono.WeightedGraph.VolGrowth
#check @WeakMono.WeightedGraph.SubGaussian
#check @WeakMono.WeightedGraph.SubGaussianWith
#check @WeakMono.WeightedGraph.controlled_weights_iff
#check @WeakMono.WeightedGraph.conductance_comparable_of_edgeLB
#check @WeakMono.WeightedGraph.mass_lower_uniform
#check @WeakMono.WeightedGraph.vol_upper_uniform
#check @WeakMono.WeightedGraph.vol_lower_uniform
#check @WeakMono.WeightedGraph.volGrowth_of_SG
#check @WeakMono.WeightedGraph.doubling_of_subGaussian

/-! ### Section 4: heat kernel weak monotonicity -/

#check @WeakMono.WeightedGraph.NH_one
#check @WeakMono.WeightedGraph.NH_two_mul
#check @WeakMono.WeightedGraph.NH_mul_rpow_le
#check @WeakMono.WeightedGraph.besov_eq_gradNorm
#check @WeakMono.WeightedGraph.NH_add_le
#check @WeakMono.WeightedGraph.NH_two_mul_le
#check @WeakMono.WeightedGraph.NH_le_of_le
#check @WeakMono.WeightedGraph.npssBound_real
#check @WeakMono.WeightedGraph.NH_mul_le_sqrt
#check @WeakMono.Main.A_weakMonotone
#check @WeakMono.Main.A_propP
#check @WeakMono.Main.A_identity
#check @WeakMono.WeightedGraph.WeakBE
#check @WeakMono.WeightedGraph.WeakBEWith
#check @WeakMono.Main.B_weakMonotone
#check @WeakMono.WeightedGraph.thmB_weakMonotone
#check @WeakMono.WeightedGraph.heatKernel_dilation_uniform
#check @WeakMono.WeightedGraph.heatKernel_dilation
#check @WeakMono.WeightedGraph.bridgeTerm_pairNorm_le
#check @WeakMono.WeightedGraph.bridgeTerm_Linfty_le
#check @WeakMono.WeightedGraph.bridge_pairNorm_le
#check @WeakMono.WeightedGraph.bridge_swap
#check @WeakMono.WeightedGraph.bridge_identity_full
#check @WeakMono.WeightedGraph.bridge_L2_full
#check @WeakMono.WeightedGraph.bridge_Linfty_full
#check @WeakMono.WeightedGraph.bridge_Lq_full
#check @WeakMono.Main.B_propP
#check @WeakMono.WeightedGraph.thmB_propP_uniform
#check @WeakMono.WeightedGraph.thmB_propP

/-! ### Section 5: weak Bakry–Émery estimates -/

#check @WeakMono.WeightedGraph.exists_wBE_uniform
#check @WeakMono.WeightedGraph.exists_wBE_le_one_of_subGaussian
#check @WeakMono.PeriodicLine.graph_subGaussian
#check @WeakMono.PeriodicLine.not_weakBE
#check @WeakMono.Main.C_weakBakryEmery
#check @WeakMono.Main.C_weakMonotone
#check @WeakMono.WeightedGraph.wBE_strong_recurrence
#check @WeakMono.WeightedGraph.thmC_weakMonotone_of_subGaussian
#check @WeakMono.WeightedGraph.electricalEnergy_eq
#check @WeakMono.WeightedGraph.effectiveResistance_point_dual
#check @WeakMono.WeightedGraph.resistance_growth_of_subGaussian
#check @WeakMono.WeightedGraph.temporalReg_uniform
#check @WeakMono.WeightedGraph.heatKernel_time_difference_all
#check @WeakMono.WeightedGraph.heatKernel_time_difference_polynomial
#check @WeakMono.WeightedGraph.temporalReg_of_subGaussian
#check @WeakMono.WeightedGraph.localPoissonEst_uniform
#check @WeakMono.WeightedGraph.localPoissonEst_of_subGaussian

/-! ### Section 6: ball averages -/

#check @WeakMono.WeightedGraph.Bfun
#check @WeakMono.Main.D_ball
#check @WeakMono.WeightedGraph.ball_weakMonotone
#check @WeakMono.WeightedGraph.ballAveraging_weakMonotone
#check @WeakMono.WeightedGraph.ball_heat_comparison_uniform
#check @WeakMono.WeightedGraph.heat_weakMonotone_sigma_uniform
#check @WeakMono.WeightedGraph.ball_heat_comparison
#check @WeakMono.WeightedGraph.heat_weakMonotone_sigma
#check @WeakMono.WeightedGraph.sigma_div_sub_beta
#check @WeakMono.WeightedGraph.beta_lt_sigma_div
#check @WeakMono.WeightedGraph.ballKernel_perimeter_of_subGaussian
#check @WeakMono.WeightedGraph.ballKernel_perimeter_of_edgeLB

/-! ### Section 7: critical exponents -/

#check @WeakMono.WeightedGraph.critH
#check @WeakMono.WeightedGraph.critB
#check @WeakMono.WeightedGraph.BallAdmissible
#check @WeakMono.WeightedGraph.critical_comparison
#check @WeakMono.WeightedGraph.critB_eq_dw_mul_critH
#check @WeakMono.propP_p_comparison
#check @WeakMono.weakMonotone_p_comparison
#check @WeakMono.WeightedGraph.critH_p_comparison
#check @WeakMono.WeightedGraph.ballAdmissible_p_comparison
#check @WeakMono.WeightedGraph.critB_p_comparison
#check @WeakMono.WeightedGraph.critB_ge_of_cutoffs
#check @WeakMono.WeightedGraph.critB_bounds_of_edgeLB
#check @WeakMono.WeightedGraph.critical_heat_bounds
#check @WeakMono.WeightedGraph.critical_heat_upper_wBE
#check @WeakMono.WeightedGraph.critical_heat_lower_wBE
#check @WeakMono.WeightedGraph.critical_two_and_limit
#check @WeakMono.WeightedGraph.critical_of_walkDimension_eq_volume_add_one
#check @WeakMono.WeightedGraph.ballAdmissible_of_meanPoincare
#check @WeakMono.WeightedGraph.critB_eq_of_poincare_cutoffs
#check @WeakMono.WeightedGraph.propP_one_iff_finite_perimeter
#check @WeakMono.WeightedGraph.ballAdmissible_one_iff_finite_perimeter
#check @WeakMono.WeightedGraph.critical_one_of_bounded_perimeter
#check @WeakMono.WeightedGraph.propP_tpow_iff
#check @WeakMono.WeightedGraph.ballAdmissible_tpow_iff
#check @WeakMono.WeightedGraph.critH_tpow
#check @WeakMono.WeightedGraph.critB_tpow
#check @WeakMono.WeightedGraph.crit_roughIsometry
#check @WeakMono.WeightedGraph.critB_roughIsometry_edge

/-! ### Section 8: applications and examples -/

#check @WeakMono.Cayley.subGaussian
#check @WeakMono.Cayley.gaussian_gradient
#check @WeakMono.Cayley.weakBE_one
#check @WeakMono.Cayley.weakMonotone
#check @WeakMono.Cayley.gagliardoNirenberg
#check @WeakMono.Cayley.sobolev
#check @WeakMono.Cayley.sobolev_endpoint
#check @WeakMono.Cayley.nash
#check @WeakMono.Cayley.isoperimetric
#check @WeakMono.Cayley.Lattice.volGrowth
#check @WeakMono.Cayley.Heisenberg.volGrowth
#check @WeakMono.Cayley.lattice_weakMonotone
#check @WeakMono.Cayley.heisenberg_weakMonotone
#check @WeakMono.Cayley.lattice_isoperimetric
#check @WeakMono.Cayley.heisenberg_isoperimetric
#check @WeakMono.WeightedGraph.gagliardoNirenberg_uniform
#check @WeakMono.WeightedGraph.linfty_strongly_recurrent_uniform
#check @WeakMono.WeightedGraph.nash_strongly_recurrent_uniform
#check @WeakMono.WeightedGraph.supported_strongly_recurrent_uniform
#check @WeakMono.WeightedGraph.linfty_gn_strongly_recurrent
#check @WeakMono.WeightedGraph.linfty_sobolev_strongly_recurrent
#check @WeakMono.WeightedGraph.nash_strongly_recurrent
#check @WeakMono.WeightedGraph.supported_strongly_recurrent
#check @WeakMono.WeightedGraph.nash_two_strongly_recurrent
#check @WeakMono.WeightedGraph.faberKrahn_strongly_recurrent
#check @WeakMono.Vicsek.graph_subGaussian
#check @WeakMono.Vicsek.graph_critical
#check @WeakMono.Vicsek.supported_exponent_lower
#check @WeakMono.Gasket.graph_subGaussian
#check @WeakMono.Gasket.graph_weakBE
#check @WeakMono.Gasket.graph_critical_one
#check @WeakMono.Gasket.graph_critical_two_and_limit
#check @WeakMono.Gasket.graph_critical_le_two
#check @WeakMono.Gasket.graph_critical_ge_two
#check @WeakMono.Carpet.graph_adj_iff_share_side
#check @WeakMono.Carpet.crossingResistance_mul_div_le
#check @WeakMono.Carpet.crossingResistance_le_mul
#check @WeakMono.Carpet.tendsto_crossingResistance_root
#check @WeakMono.Carpet.crossingExponent_pos_lt_one
#check @WeakMono.Carpet.graph_subGaussian
#check @WeakMono.Carpet.graph_weakBE
#check @WeakMono.Carpet.graph_weakMonotone
#check @WeakMono.Carpet.graph_critical_two_and_limit
#check @WeakMono.Carpet.graph_critical_le_two
#check @WeakMono.Carpet.graph_critical_ge_two
#check @WeakMono.WeightedGraph.tpow_product
#check @WeakMono.WeightedGraph.product_sobolev_strongly_recurrent
#check @WeakMono.WeightedGraph.critical_product_gn
#check @WeakMono.WeightedGraph.critical_product_log_all_sets
#check @WeakMono.WeightedGraph.product_isoperimetry_strongly_recurrent
#check @WeakMono.WeightedGraph.product_nash_strongly_recurrent
