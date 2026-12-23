import ReflectedFiber.Applications.StripResidual.Estimates

/-!
# A corrector at the ends of a strip (Chapter 52)

Public entrypoint for StripResidual (`paper/strip.tex` Chapter 52, "A corrector at the ends of a strip").

## Contents

- `ReflectedFiber.Applications.StripResidual.Setup`:
  Strip parameters (`h`, `N`, `eta`, `delta`, `p`, `b`, `coord`, `modeFn`, `testFn`, `nu`),
  transition matrix `P_box` matching `StripSpeed.D` / `StripSpeed.tableP`, scaled generator
  `A_op = N^2 (I - P_box)`, uniform inner product `uinner`, energy norm `plusNorm`, dual norm
  `dualNorm`, and eigenbasis weights (`Eigenbasis.plusNormSq_eq`, `Eigenbasis.dualNorm_sq_eq`).
- `ReflectedFiber.Applications.StripResidual.Decompose`:
  Exact decomposition `A_op_testFn_decompose` into `A_ext - R_left - R_right`, local speed `D_a`
  and `sum_D_a_sub_speed` / `sum_abs_D_a_sub_speed_le`, pointwise Taylor bound `abs_taylorErr_le`,
  exact endpoint cancellation `sum_r_left` / `sum_r_right` (with `r_right_rev`), `m = 1` checks
  (`D_a_eq_speed_of_one`, `L_left_half_zero_of_one`), and endpoint pointwise bounds
  `abs_r_left_le` / `abs_r_right_le`.
- `ReflectedFiber.Applications.StripResidual.Estimates`:
  Vertical oscillation bound `avg_maxVertOsc_sq_le`, row maximum RMS bound `avg_maxRowAbs_sq_le`,
  left/right trace estimates `trace_left_le` / `trace_right_le`, separated dual bounds
  `dualNorm_interior_le`, `dualNorm_R_left_le`, `dualNorm_R_right_le`, and the combined dual norm
  upper bound `dualNorm_residual_le` (plus `dualNorm_residual_le_sharp`,
  `dualNorm_residual_le_paper_range`, and `dualNorm_residual_le_one`), uniformly for all `m ≤ n`.
-/
