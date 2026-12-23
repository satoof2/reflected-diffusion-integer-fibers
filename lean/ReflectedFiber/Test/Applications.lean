import ReflectedFiber.Applications
import ReflectedFiber.Consequences
import ReflectedFiber.Main

/-!
# Audit of the applications

Types and axioms of the principal statements listed in `lean/THEOREMS.md`. Importing `Main`,
`Consequences` and `Applications` together shows that their declarations are compatible. The examples
state some results in unfolded form and without hypotheses beyond those of the paper.
-/

open Filter Set Topology
open ReflectedFiber

/-! ### Chapters 7-10 and 24-27: one fiber -/

#check @SingleFiber.gap_slice
#print axioms SingleFiber.gap_slice
#check @SingleFiber.hit_slice_P
#print axioms SingleFiber.hit_slice_P
#check @Clocks.hasSum_poisson
#print axioms Clocks.hasSum_poisson
#check @UniformOrder.uniform_order
#print axioms UniformOrder.uniform_order
#check @Geometry.uniformGeometry
#print axioms Geometry.uniformGeometry
#check @Gaussian.gaussianBounds
#print axioms Gaussian.gaussianBounds
#check @RawWeights.raw
#print axioms RawWeights.raw
#check @RawWeights.weighted
#print axioms RawWeights.weighted
#check @RawWeights.fixed
#print axioms RawWeights.fixed
#check @OrderCorollaries.basis
#print axioms OrderCorollaries.basis
#check @OrderCorollaries.basis_fixed
#print axioms OrderCorollaries.basis_fixed
#check @OrderCorollaries.size
#print axioms OrderCorollaries.size
#check @OrderCorollaries.sharp
#print axioms OrderCorollaries.sharp
#check @OrderCorollaries.slow_mode
#print axioms OrderCorollaries.slow_mode
#check @OrderCorollaries.noCutoff
#print axioms OrderCorollaries.noCutoff
#check @OrderCorollaries.absGap_le
#print axioms OrderCorollaries.absGap_le
#check @OrderCorollaries.not_rapid
#print axioms OrderCorollaries.not_rapid
#check @OrderCorollaries.not_expander
#print axioms OrderCorollaries.not_expander

/-! ### Chapters 9, 40, 41: dilations and periods -/

#check @Dilation.dilation_time
#print axioms Dilation.dilation_time
#check @Dilation.time_card
#print axioms Dilation.time_card
#check @Dilation.feasible_residues
#print axioms Dilation.feasible_residues
#check @Dilation.choose_le_card
#print axioms Dilation.choose_le_card
#check @Dilation.dilation_order
#print axioms Dilation.dilation_order
#check @Dilation.translate_growth
#print axioms Dilation.translate_growth
#check @Dilation.Boxes.cubic_scales
#print axioms Dilation.Boxes.cubic_scales
#check @Dilation.affine_scales
#print axioms Dilation.affine_scales
#check @Dilation.isBounded_slopeBody
#print axioms Dilation.isBounded_slopeBody
#check @Dilation.FourVariables.coefficient
#print axioms Dilation.FourVariables.coefficient
#check @Dilation.FourVariables.periodic_time_not_width
#print axioms Dilation.FourVariables.periodic_time_not_width
#check @Dilation.Wedge.missing_wedge
#print axioms Dilation.Wedge.missing_wedge
#check @SlopeCases.slope_cases
#print axioms SlopeCases.slope_cases
#check @SlopeCases.single_limit
#print axioms SlopeCases.single_limit
#check @SlopeCases.projection_stable
#print axioms SlopeCases.projection_stable
#check @SlopeCases.isEmpty_scalingLimit
#print axioms SlopeCases.isEmpty_scalingLimit
#check @SlopeCases.mixTime_periodic
#print axioms SlopeCases.mixTime_periodic
#check @SlopeCases.not_positive_coefficient
#print axioms SlopeCases.not_positive_coefficient

/-! ### Chapters 11, 12, 42, 51: contingency tables -/

#check @Rectangles.endpoints
#print axioms Rectangles.endpoints
#check @Rectangles.twoWay
#print axioms Rectangles.twoWay
#check @HigherMargins.oneWayEndpoints
#print axioms HigherMargins.oneWayEndpoints
#check @HigherMargins.oneWay
#print axioms HigherMargins.oneWay
#check @HigherMargins.threeWayEndpoints
#print axioms HigherMargins.threeWayEndpoints
#check @HigherMargins.threeWay
#print axioms HigherMargins.threeWay
#check @HigherMargins.lineSumsMix
#print axioms HigherMargins.lineSumsMix
#check @HigherMargins.lineSumsDilation
#print axioms HigherMargins.lineSumsDilation
#check @HigherMargins.hierMix
#print axioms HigherMargins.hierMix
#check @HigherMargins.hierDilation
#print axioms HigherMargins.hierDilation
#check @Multiplicity.exists_effective_threeWay
#print axioms Multiplicity.exists_effective_threeWay
#check @Multiplicity.effective_threeWay_distinct
#print axioms Multiplicity.effective_threeWay_distinct
#check @Multiplicity.binary_effective
#print axioms Multiplicity.binary_effective
#check @Multiplicity.binary_multWeights_quad
#print axioms Multiplicity.binary_multWeights_quad
#check @Multiplicity.multWeights_mixing
#print axioms Multiplicity.multWeights_mixing
#check @Multiplicity.twoWay222_parameter_speed
#print axioms Multiplicity.twoWay222_parameter_speed

/-! ### Chapters 13, 43, 49: designs -/

#check @DesignLattice.th_oa
#print axioms DesignLattice.th_oa
#check @DesignLattice.design_general_k_dilation
#print axioms DesignLattice.design_general_k_dilation
#check @DesignLattice.coset_reduction
#print axioms DesignLattice.coset_reduction
#check @DesignHeat.generator_speed
#print axioms DesignHeat.generator_speed
#check @DesignHeat.kernel_limit
#print axioms DesignHeat.kernel_limit
#check @DesignHeat.profile_limit
#print axioms DesignHeat.profile_limit
#check @DesignHeat.design_time
#print axioms DesignHeat.design_time
#check @DesignHeat.design_lower
#print axioms DesignHeat.design_lower
#check @DesignHeat.design_lower_hit
#print axioms DesignHeat.design_lower_hit

/-! ### Chapters 14, 19, 44, 48: flows, transfers and boxes -/

#check @NetworkWidth.flow
#print axioms NetworkWidth.flow
#check @NetworkWidth.hit_flow
#print axioms NetworkWidth.hit_flow
#check @NetworkWidth.flow_connected_distance
#print axioms NetworkWidth.flow_connected_distance
#check @NetworkWidth.maxArcWidth_formula
#print axioms NetworkWidth.maxArcWidth_formula
#check @NetworkWidth.cut_certificate
#print axioms NetworkWidth.cut_certificate
#check @NetworkWidth.two_routes
#print axioms NetworkWidth.two_routes
#check @NetworkWidth.forbidden_cells
#print axioms NetworkWidth.forbidden_cells
#check @NetworkWidth.inequality
#print axioms NetworkWidth.inequality
#check @NetworkWidth.knapsack
#print axioms NetworkWidth.knapsack
#check @NetworkWidth.knapsack_small
#print axioms NetworkWidth.knapsack_small
#check @TransferModels.Sites.exists_limit
#print axioms TransferModels.Sites.exists_limit
#check @TransferModels.Sites.complete_apply
#print axioms TransferModels.Sites.complete_apply
#check @TransferModels.Flows.exists_limit
#print axioms TransferModels.Flows.exists_limit
#check @TransferModels.Flows.tendsto_mixTime
#print axioms TransferModels.Flows.tendsto_mixTime
#check @TransferModels.Flows.tendsto_oneCycle
#print axioms TransferModels.Flows.tendsto_oneCycle
#check @TransferModels.Flows.arcVariance_eq_zero_iff
#print axioms TransferModels.Flows.arcVariance_eq_zero_iff
#check @TransferModels.Chart.chartOp_smul_iff
#print axioms TransferModels.Chart.chartOp_smul_iff
#check @Applications.BoxHeat.corner_worst
#print axioms Applications.BoxHeat.corner_worst
#check @Applications.BoxHeat.mixing_limit
#print axioms Applications.BoxHeat.mixing_limit
#check @Applications.BoxHeat.H_spec
#print axioms Applications.BoxHeat.H_spec
#check @Applications.BoxHeat.first_eigenvalue
#print axioms Applications.BoxHeat.first_eigenvalue

/-! ### Chapters 15, 50 and Appendix B: the triangle -/

#check @TriangleFold.measurePreserving_fold
#print axioms TriangleFold.measurePreserving_fold
#check @TriangleFold.tv_le_vertex
#print axioms TriangleFold.tv_le_vertex
#check @TriangleFold.table_mixing
#print axioms TriangleFold.table_mixing
#check @TriangleError.tail_error
#print axioms TriangleError.tail_error
#check @TriangleError.quadrature_error
#print axioms TriangleError.quadrature_error
#check @TriangleError.budget
#print axioms TriangleError.budget
#check @TriangleError.distance_lower
#print axioms TriangleError.distance_lower
#check @TriangleError.distance_upper
#print axioms TriangleError.distance_upper
#check @TriangleCertificate.gridMean_lower
#print axioms TriangleCertificate.gridMean_lower
#check @TriangleCertificate.gridMean_upper
#print axioms TriangleCertificate.gridMean_upper
#check @TriangleCertificate.lower_margin
#print axioms TriangleCertificate.lower_margin
#check @TriangleCertificate.upper_margin
#print axioms TriangleCertificate.upper_margin
#check @TriangleBracket.exists_threshold
#print axioms TriangleBracket.exists_threshold
#check @TriangleBracket.bracket
#print axioms TriangleBracket.bracket
#check @TriangleBracket.bracket_sq
#print axioms TriangleBracket.bracket_sq
#check @TriangleBracket.eventually_bracket
#print axioms TriangleBracket.eventually_bracket
#check @TriangleBracket.particle_bracket
#print axioms TriangleBracket.particle_bracket

/-! ### Chapters 16, 52-54: the strip -/

#check @Applications.StripSpeed.leading
#print axioms Applications.StripSpeed.leading
#check @Applications.StripResidual.dualNorm_residual_le
#print axioms Applications.StripResidual.dualNorm_residual_le
#check @Applications.StripModes.exists_mode_localization
#print axioms Applications.StripModes.exists_mode_localization
#check @Applications.StripModes.exists_kernel_error
#print axioms Applications.StripModes.exists_kernel_error
#check @Applications.StripThreshold.H_spec
#print axioms Applications.StripThreshold.H_spec
#check @Applications.StripThreshold.uniform_remainder
#print axioms Applications.StripThreshold.uniform_remainder
#check @Applications.StripThreshold.second_term
#print axioms Applications.StripThreshold.second_term
#check @Applications.StripThreshold.row_one
#print axioms Applications.StripThreshold.row_one
#check @Applications.StripThreshold.row_sqrt
#print axioms Applications.StripThreshold.row_sqrt
#check @Applications.StripThreshold.row_three_quarters
#print axioms Applications.StripThreshold.row_three_quarters

/-! ### Chapters 17, 55, 56 and Appendix C: thin and unit margins -/

#check @ThinMargins.effective_allDiverging_speed
#print axioms ThinMargins.effective_allDiverging_speed
#check @ThinMargins.loopFormula
#print axioms ThinMargins.loopFormula
#check @UnitMargins.effective_unit
#print axioms UnitMargins.effective_unit
#check @UnitMargins.effective_square
#print axioms UnitMargins.effective_square
#check @UnitMargins.effective_squareUnit
#print axioms UnitMargins.effective_squareUnit
#check @UnitMargins.square_mixTime_ratio
#print axioms UnitMargins.square_mixTime_ratio
#check @UnitMargins.square_relaxTime_ratio
#print axioms UnitMargins.square_relaxTime_ratio
#check @UnitMargins.triangle_mixTime_ratio
#print axioms UnitMargins.triangle_mixTime_ratio
#check @UnitMargins.triangleRoot_mixTime_ratio
#print axioms UnitMargins.triangleRoot_mixTime_ratio
#check @UnitMargins.addUnit_mixTime_ratio
#print axioms UnitMargins.addUnit_mixTime_ratio
#check @FiniteCells.cell_formula
#print axioms FiniteCells.cell_formula
#check @FiniteCells.minimum_sound
#print axioms FiniteCells.minimum_sound
#check @FiniteCells.strip_isLeast
#print axioms FiniteCells.strip_isLeast
#check @FiniteCells.length_labels
#print axioms FiniteCells.length_labels
#check @CellTime.effective_twoUnits
#print axioms CellTime.effective_twoUnits
#check @CellTime.effective_rootUnit
#print axioms CellTime.effective_rootUnit
#check @CellTime.twoUnits_mixTime
#print axioms CellTime.twoUnits_mixTime
#check @CellTime.rootUnit_mixTime
#print axioms CellTime.rootUnit_mixTime
#check @CellTime.limits_lt
#print axioms CellTime.limits_lt

/-! ### Chapters 18, 76: growing dimension -/

#check @DiagonalBound.Diagonal.worstTV_lower
#print axioms DiagonalBound.Diagonal.worstTV_lower
#check @DiagonalBound.Diagonal.mixTime_lower
#print axioms DiagonalBound.Diagonal.mixTime_lower
#check @DiagonalLimit.mixingTime_liminf
#print axioms DiagonalLimit.mixingTime_liminf
#check @OrderOfLimits.discrete
#print axioms OrderOfLimits.discrete
#check @OrderOfLimits.discrete_tv
#print axioms OrderOfLimits.discrete_tv
#check @OrderOfLimits.discrete_diag
#print axioms OrderOfLimits.discrete_diag
#check @OrderOfLimits.discrete_diag_tv
#print axioms OrderOfLimits.discrete_diag_tv
#check @OrderOfLimits.added
#print axioms OrderOfLimits.added
#check @OrderOfLimits.added_diag
#print axioms OrderOfLimits.added_diag
#check @OrderOfLimits.added_diag_atTop
#print axioms OrderOfLimits.added_diag_atTop

/-! ### Chapters 57-75: square tables -/

#check @SquareMixing.square
#print axioms SquareMixing.square
#check @SquareMixing.ratios
#print axioms SquareMixing.ratios
#check @SquareMixing.windows
#print axioms SquareMixing.windows
#check @SquareMixing.windows_sharp
#print axioms SquareMixing.windows_sharp
#check @SquareMixing.unitHeatKernel_spec
#print axioms SquareMixing.unitHeatKernel_spec
#check @SquareBarriers.vanish
#print axioms SquareBarriers.vanish
#check @SquareBarriers.simultaneous_comparison
#print axioms SquareBarriers.simultaneous_comparison
#check @SquareBarriers.small_cells
#print axioms SquareBarriers.small_cells
#check @SquareForces.row_reflection
#print axioms SquareForces.row_reflection
#check @SquareForces.table_reflection
#print axioms SquareForces.table_reflection
#check @SquareForces.exists_forces
#print axioms SquareForces.exists_forces
#check @SquareForces.Row.oneRowLower
#print axioms SquareForces.Row.oneRowLower
#check @SquareForces.Cost.cost_at
#print axioms SquareForces.Cost.cost_at
#check @SquareBridge.log_relative_volume_lower
#print axioms SquareBridge.log_relative_volume_lower
#check @SquareBridge.transport
#print axioms SquareBridge.transport
#check @SquareReflection.exists_reflection
#print axioms SquareReflection.exists_reflection
#check @SquareReflection.exists_ito
#print axioms SquareReflection.exists_ito
#check @SquareReflection.early
#print axioms SquareReflection.early
#check @SquareReflection.cell_tail_proved
#print axioms SquareReflection.cell_tail_proved
#check @SquareReflection.gap_bounds_unconditional
#print axioms SquareReflection.gap_bounds_unconditional
#check @SquareReflection.gapPI_uniform
#print axioms SquareReflection.gapPI_uniform
#check @SquareMesh.metric
#print axioms SquareMesh.metric
#check @SquareMesh.balls
#print axioms SquareMesh.balls
#check @SquareMesh.largePI
#print axioms SquareMesh.largePI
#check @SquareMesh.graphPI
#print axioms SquareMesh.graphPI
#check @SquareMesh.parabolicHarnack
#print axioms SquareMesh.parabolicHarnack
#check @SquareMesh.kernel
#print axioms SquareMesh.kernel
#check @SquareProfile.effective
#print axioms SquareProfile.effective
#check @SquareProfile.discrete_energy
#print axioms SquareProfile.discrete_energy
#check @SquareProfile.profile
#print axioms SquareProfile.profile
#check @SquareProfile.threshold_uniform
#print axioms SquareProfile.threshold_uniform
#check @SquareProfile.segment_density
#print axioms SquareProfile.segment_density
#check @SquareProfile.segment_endpoint
#print axioms SquareProfile.segment_endpoint

/-! ### Chapters 20-22, 34, 37-39: additions to the general theory -/

#check @UniversalMoves.exists_universal_list
#print axioms UniversalMoves.exists_universal_list
#check @UniversalMoves.exists_moveData_iff
#print axioms UniversalMoves.exists_moveData_iff
#check @WidthObstructions.simplex_estimates_fail
#print axioms WidthObstructions.simplex_estimates_fail
#check @WidthObstructions.width_obstruction
#print axioms WidthObstructions.width_obstruction
#check @OverlapConstants.overlapConstants
#print axioms OverlapConstants.overlapConstants
#check @StrongApprox.exists_strong_of_infinite
#print axioms StrongApprox.exists_strong_of_infinite
#check @StrongApprox.extForm_le_liminf
#print axioms StrongApprox.extForm_le_liminf
#check @StrongApprox.exists_recovery
#print axioms StrongApprox.exists_recovery
#check @MeshMoments.mesh_moments
#print axioms MeshMoments.mesh_moments
#check @MeshMoments.path_moments
#print axioms MeshMoments.path_moments
#check @TailAmplitude.exists_tail
#print axioms TailAmplitude.exists_tail
#check @TailAmplitude.tendsto_worstTV
#print axioms TailAmplitude.tendsto_worstTV
#check @TailAmplitude.amplitude_pos
#print axioms TailAmplitude.amplitude_pos
#check @UniformTV.uniformTV
#print axioms UniformTV.uniformTV
#check @UniformThreshold.continuousOn_mixTimeFrom
#print axioms UniformThreshold.continuousOn_mixTimeFrom
#check @UniformThreshold.uniformAbsolute
#print axioms UniformThreshold.uniformAbsolute
#check @UniformThreshold.uniformRelative
#print axioms UniformThreshold.uniformRelative
#check @Applications.TwoModes.tendsto_mixTimeFrom_even
#print axioms Applications.TwoModes.tendsto_mixTimeFrom_even
#check @Applications.TwoModes.tendsto_ratio_one_iff
#print axioms Applications.TwoModes.tendsto_ratio_one_iff
#check @GeometryExamples.Slack.required_slack
#print axioms GeometryExamples.Slack.required_slack
#check @GeometryExamples.Slack.preconnected_iff
#print axioms GeometryExamples.Slack.preconnected_iff
#check @GeometryExamples.Corner.card_corner
#print axioms GeometryExamples.Corner.card_corner
#check @GeometryExamples.Corner.no_area_lower_bound
#print axioms GeometryExamples.Corner.no_area_lower_bound
#check @GeometryExamples.Spike.inner_spike
#print axioms GeometryExamples.Spike.inner_spike
#check @GeometryExamples.Spike.weak_spike
#print axioms GeometryExamples.Spike.weak_spike
#check @GeometryExamples.Spike.energy_spike
#print axioms GeometryExamples.Spike.energy_spike
#check @GeometryExamples.Spike.energy_hypothesis_needed
#print axioms GeometryExamples.Spike.energy_hypothesis_needed

/-! ### Chapters 45-47: the interval, small fibers and the hypotheses -/

#check @Applications.Interval.heat_cosine
#print axioms Applications.Interval.heat_cosine
#check @Applications.Interval.worst_endpoint
#print axioms Applications.Interval.worst_endpoint
#check @Applications.Interval.mixing_limit
#print axioms Applications.Interval.mixing_limit
#check @Applications.Interval.relaxation_limit
#print axioms Applications.Interval.relaxation_limit
#check @SmallChecks.check_crossing
#print axioms SmallChecks.check_crossing
#check @SmallChecks.check_tables
#print axioms SmallChecks.check_tables
#check @SmallChecks.check_designs
#print axioms SmallChecks.check_designs
#check @SmallChecks.check_three_way
#print axioms SmallChecks.check_three_way
#check @SmallChecks.relaxation_eq
#print axioms SmallChecks.relaxation_eq
#check @Assumptions.no_lower_bound_long
#print axioms Assumptions.no_lower_bound_long
#check @Assumptions.no_uniform_weights
#print axioms Assumptions.no_uniform_weights
#check @Assumptions.neighbor_interval
#print axioms Assumptions.neighbor_interval
#check @Assumptions.corrected_order
#print axioms Assumptions.corrected_order
#check @Assumptions.no_lower_bound_geo
#print axioms Assumptions.no_lower_bound_geo
#check @Assumptions.no_uniform_matrix
#print axioms Assumptions.no_uniform_matrix

/-! ### Connections stated in the collection -/

#check @ModelIndex.flow_threshold
#print axioms ModelIndex.flow_threshold
#check @ModelIndex.strip_threshold
#print axioms ModelIndex.strip_threshold
#check @ModelIndex.interval_threshold
#print axioms ModelIndex.interval_threshold
#check @ModelIndex.sites_mixing
#print axioms ModelIndex.sites_mixing
#check @ModelIndex.hexagon_speed
#print axioms ModelIndex.hexagon_speed
#check @ModelIndex.hexagon_mixing
#print axioms ModelIndex.hexagon_mixing

namespace ReflectedFiber.Test.Applications

-- The two families of Appendix C, with no hypothesis beyond the range of the accuracy.
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Applications.BoxHeat.H ε ∧
    Tendsto (fun k => (CellTime.twoUnits.family.mixTime k ε : ℝ) /
      (CellTime.twoUnits.family.scale k : ℝ) ^ 2) atTop
        (𝓝 (2584 * Applications.BoxHeat.H ε / 33)) ∧
    Tendsto (fun k => (CellTime.rootUnit.family.mixTime k ε : ℝ) /
      (CellTime.rootUnit.family.scale k : ℝ) ^ 2) atTop
        (𝓝 (1216 * Applications.BoxHeat.H ε / 23)) :=
  ⟨(Applications.BoxHeat.H_spec h0 h1).1, CellTime.twoUnits_mixTime h0 h1,
    CellTime.rootUnit_mixTime h0 h1⟩

-- The numerical bracket has no hypotheses.
example : ∃ c : ℝ, 0.071266462 < c ∧ c < 0.071266463 ∧
    Tendsto (fun n : ℕ => (TriangleBracket.tableTime n : ℝ) / (3 * (n : ℝ)) ^ 2) atTop (𝓝 c) :=
  TriangleBracket.bracket

-- The iterated limit and the divergence along the diagonal concern the same normalized time.
example (σ : SquareMixing.MixStart) {α : ℝ} (h : α ∈ Ioo (0 : ℝ) 1) :
    OrderOfLimits.IteratedLimit
      (fun k n => (OrderOfLimits.squareTime σ k n α : ℝ) / (k * (n : ℝ) ^ 2)) (1 / 2) ∧
    Tendsto (fun k : ℕ => (OrderOfLimits.squareTime σ k k α : ℝ) / (k * (k : ℝ) ^ 2)) atTop atTop :=
  ⟨OrderOfLimits.discrete σ h, OrderOfLimits.discrete_diag σ h⟩

-- A connected graph on two sites satisfies the hypotheses of `sites_mixing`.
example := ModelIndex.sites_mixing (⊤ : SimpleGraph (Fin 2)) SimpleGraph.connected_top le_rfl

end ReflectedFiber.Test.Applications
