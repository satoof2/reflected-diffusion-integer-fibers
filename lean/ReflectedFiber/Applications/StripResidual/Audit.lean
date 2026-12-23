import ReflectedFiber.Applications.StripResidual

/-!
# Audit of public declarations in `ReflectedFiber.Applications.StripResidual`

Prints the type (`#check`) and axiom dependencies (`#print axioms`) of all public declarations
exported for StripResidual and handed off to StripModes.
-/

open ReflectedFiber.Applications.StripResidual

-- Setup: parameters, operator, norms, eigenbasis weights
#check @h
#print axioms h
#check @N
#print axioms N
#check @eta
#print axioms eta
#check @delta
#print axioms delta
#check @p
#print axioms p
#check @b
#print axioms b
#check @coord
#print axioms coord
#check @modeFn
#print axioms modeFn
#check @testFn
#print axioms testFn
#check @nu
#print axioms nu
#check @speed_eq_p
#print axioms speed_eq_p
#check @P_box
#print axioms P_box
#check @P_box_eq_tableP
#print axioms P_box_eq_tableP
#check @A_op
#print axioms A_op
#check @A_op_explicit
#print axioms A_op_explicit
#check @uinner
#print axioms uinner
#check @L2NormSq
#print axioms L2NormSq
#check @energy
#print axioms energy
#check @plusNormSq
#print axioms plusNormSq
#check @plusNorm
#print axioms plusNorm
#check @dualNorm
#print axioms dualNorm
#check @uinner_A_op_symm
#print axioms uinner_A_op_symm
#check @uinner_A_op_self
#print axioms uinner_A_op_self
#check @plusNormSq_eq_inner
#print axioms plusNormSq_eq_inner
#check @abs_uinner_le_dualNorm
#print axioms abs_uinner_le_dualNorm
#check @Eigenbasis.plusNormSq_eq
#print axioms Eigenbasis.plusNormSq_eq
#check @Eigenbasis.dualNorm_sq_eq
#print axioms Eigenbasis.dualNorm_sq_eq

-- Decompose: interior/endpoint split, cancellation, pointwise bounds, m = 1
#check @labelDeg
#print axioms labelDeg
#check @D_a
#print axioms D_a
#check @sum_D_a_sub_speed
#print axioms sum_D_a_sub_speed
#check @sum_abs_D_a_sub_speed_le
#print axioms sum_abs_D_a_sub_speed_le
#check @D_a_eq_speed_of_one
#print axioms D_a_eq_speed_of_one
#check @A_ext
#print axioms A_ext
#check @r_left
#print axioms r_left
#check @r_right
#print axioms r_right
#check @R_left
#print axioms R_left
#check @R_right
#print axioms R_right
#check @A_op_testFn_decompose
#print axioms A_op_testFn_decompose
#check @taylorErr
#print axioms taylorErr
#check @abs_taylorErr_le
#print axioms abs_taylorErr_le
#check @r_right_rev
#print axioms r_right_rev
#check @L_left_half_zero_of_one
#print axioms L_left_half_zero_of_one
#check @sum_r_left
#print axioms sum_r_left
#check @sum_r_right
#print axioms sum_r_right
#check @abs_r_left_le
#print axioms abs_r_left_le
#check @abs_r_right_le
#print axioms abs_r_right_le

-- Estimates: vertical oscillation, traces, dual norm bounds
#check @rowMean
#print axioms rowMean
#check @vertOsc
#print axioms vertOsc
#check @avg_maxVertOsc_sq_le
#print axioms avg_maxVertOsc_sq_le
#check @avg_maxRowAbs_sq_le
#print axioms avg_maxRowAbs_sq_le
#check @horiz_osc_energy_le
#print axioms horiz_osc_energy_le
#check @trace_left_le
#print axioms trace_left_le
#check @trace_right_le
#print axioms trace_right_le
#check @dualNorm_taylorErr_le
#print axioms dualNorm_taylorErr_le
#check @dualNorm_shiftErr_le
#print axioms dualNorm_shiftErr_le
#check @dualNorm_coeffErr_le
#print axioms dualNorm_coeffErr_le
#check @dualNorm_interior_le
#print axioms dualNorm_interior_le
#check @dualNorm_R_left_le
#print axioms dualNorm_R_left_le
#check @dualNorm_R_right_le
#print axioms dualNorm_R_right_le
#check @ReflectedFiber.Applications.StripResidual.residual
#print axioms ReflectedFiber.Applications.StripResidual.residual
#check @polyConst
#print axioms polyConst
#check @dualNorm_residual_le_sharp
#print axioms dualNorm_residual_le_sharp
#check @dualNorm_residual_le
#print axioms dualNorm_residual_le
#check @dualNorm_residual_le_paper_range
#print axioms dualNorm_residual_le_paper_range
#check @dualNorm_residual_le_one
#print axioms dualNorm_residual_le_one
