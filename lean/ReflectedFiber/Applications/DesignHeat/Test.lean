import ReflectedFiber.Applications.DesignHeat

/-! Type and axiom checks for `ReflectedFiber.Applications.DesignHeat`. -/

open ReflectedFiber ReflectedFiber.DesignHeat Filter Topology

/-- The group consists of the 1920 distinct isometries. -/
example : Fintype.card G = Nat.factorial 5 * 16 := card_G

/-- The bound for the walk of FiberMix, with every definition of this module removed. -/
example (T : ℕ → ℕ)
    (hT : ∀ lam (h : 2 ≤ lam), FiberMix.Hit (FiberMix.oaSlice lam h).P (1 / 4) (T lam)) :
    ∃ c, 25 * Real.log 2 / 3024 ≤ c ∧
      Tendsto (fun lam : ℕ => (T lam : ℝ) / (4 * lam : ℝ) ^ 2) atTop (𝓝 c) := design_lower_hit hT

/-- Such thresholds exist, so the preceding statement is not vacuous. -/
example (lam : ℕ) (h : 2 ≤ lam) : ∃ t, FiberMix.Hit (FiberMix.oaSlice lam h).P (1 / 4) t :=
  ⟨_, hit_designTime h (by norm_num)⟩

/-- The left side of the integral equation in terms of the kernel. -/
example (q : ℝ → E 5 → E 5 → ℝ) (t : ℝ) (a : E 5) : chamberTV q t a =
    1 / 3840 * ∫ y, ∑ g : G, |q t a (act g y) - 1| ∂Body.vol F5 := rfl

/-- The kernel in the integral equation exists. -/
example : ∃ q, Body.IsHeatKernel K5 speed5 q := exists_heatKernel.imp fun _ h => h.1

#check ReflectedFiber.DesignHeat.corner
#check ReflectedFiber.DesignHeat.measurableSet_corner
#check ReflectedFiber.DesignHeat.integral_corner
#check ReflectedFiber.DesignHeat.IsSign
#check ReflectedFiber.DesignHeat.K5
#check ReflectedFiber.DesignHeat.Cone5
#check ReflectedFiber.DesignHeat.F5
#check ReflectedFiber.DesignHeat.abs_le_one
#check ReflectedFiber.DesignHeat.isClosed_K5
#check ReflectedFiber.DesignHeat.isCompact_K5
#check ReflectedFiber.DesignHeat.convex_K5
#check ReflectedFiber.DesignHeat.zero_mem_interior
#check ReflectedFiber.DesignHeat.nonempty_interior
#check ReflectedFiber.DesignHeat.G
#check ReflectedFiber.DesignHeat.card_G
#check ReflectedFiber.DesignHeat.sg
#check ReflectedFiber.DesignHeat.sg_cases
#check ReflectedFiber.DesignHeat.sg_mul_self
#check ReflectedFiber.DesignHeat.sg_sq
#check ReflectedFiber.DesignHeat.sg_injective
#check ReflectedFiber.DesignHeat.prod_sg
#check ReflectedFiber.DesignHeat.act
#check ReflectedFiber.DesignHeat.act_apply
#check ReflectedFiber.DesignHeat.act_symm_apply
#check ReflectedFiber.DesignHeat.act_injective
#check ReflectedFiber.DesignHeat.exists_act_comp
#check ReflectedFiber.DesignHeat.exists_act_symm
#check ReflectedFiber.DesignHeat.act_mem_K5
#check ReflectedFiber.DesignHeat.act_symm_mem_K5
#check ReflectedFiber.DesignHeat.act_mem_K5_iff
#check ReflectedFiber.DesignHeat.mem_K5_iff_of_cone
#check ReflectedFiber.DesignHeat.mem_F5_iff
#check ReflectedFiber.DesignHeat.F5_subset
#check ReflectedFiber.DesignHeat.zero_mem_F5
#check ReflectedFiber.DesignHeat.isClosed_F5
#check ReflectedFiber.DesignHeat.isCompact_F5
#check ReflectedFiber.DesignHeat.exists_act_symm_mem_cone
#check ReflectedFiber.DesignHeat.exists_act_mem_F5
#check ReflectedFiber.DesignHeat.Generic
#check ReflectedFiber.DesignHeat.abs_antitone_of_cone
#check ReflectedFiber.DesignHeat.act_unique
#check ReflectedFiber.DesignHeat.ae_ne_zero_of_linear
#check ReflectedFiber.DesignHeat.ae_generic
#check ReflectedFiber.DesignHeat.measurePreserving_act
#check ReflectedFiber.DesignHeat.setIntegral_K5
#check ReflectedFiber.DesignHeat.volume_K5_pos
#check ReflectedFiber.DesignHeat.volume_K5
#check ReflectedFiber.DesignHeat.volume_F5_pos
#check ReflectedFiber.DesignHeat.integral_vol
#check ReflectedFiber.DesignHeat.integral_K5
#check ReflectedFiber.DesignHeat.preimage_K5
#check ReflectedFiber.DesignHeat.integral_act
#check ReflectedFiber.DesignHeat.vert
#check ReflectedFiber.DesignHeat.bary
#check ReflectedFiber.DesignHeat.bary_apply
#check ReflectedFiber.DesignHeat.bary_mem_F5
#check ReflectedFiber.DesignHeat.mem_F5_iff_simplex
#check ReflectedFiber.DesignHeat.corner_volume
#check ReflectedFiber.DesignHeat.corner_moment
#check ReflectedFiber.DesignHeat.integrable_corner
#check ReflectedFiber.DesignHeat.integral_norm_sq_F5
#check ReflectedFiber.DesignHeat.integral_norm_sq
#check ReflectedFiber.DesignHeat.integral_coord
#check ReflectedFiber.DesignHeat.integrable_coord_sq
#check ReflectedFiber.DesignHeat.integral_coord_sq
#check ReflectedFiber.DesignHeat.speed5
#check ReflectedFiber.DesignHeat.speed5_apply
#check ReflectedFiber.DesignHeat.isPosDef_speed5
#check ReflectedFiber.DesignHeat.exists_heatKernel
#check ReflectedFiber.DesignHeat.kernelProperties
#check ReflectedFiber.DesignHeat.kernel_act
#check ReflectedFiber.DesignHeat.tv_act
#check ReflectedFiber.DesignHeat.chamberTV
#check ReflectedFiber.DesignHeat.continuousOn_abs
#check ReflectedFiber.DesignHeat.tv_eq_chamber
#check ReflectedFiber.DesignHeat.exists_max
#check ReflectedFiber.DesignHeat.maxTV
#check ReflectedFiber.DesignHeat.worstTV_eq
#check ReflectedFiber.DesignHeat.isGreatest_maxTV
#check ReflectedFiber.DesignHeat.maxTV_strict
#check ReflectedFiber.DesignHeat.rayleigh
#check ReflectedFiber.DesignHeat.gap_le
#check ReflectedFiber.DesignHeat.existsUnique_time
#check ReflectedFiber.DesignHeat.lower_bound
#check ReflectedFiber.DesignHeat.vec
#check ReflectedFiber.DesignHeat.vec_injective
#check ReflectedFiber.DesignHeat.mat
#check ReflectedFiber.DesignHeat.mat_mulVec
#check ReflectedFiber.DesignHeat.moves
#check ReflectedFiber.DesignHeat.mem_moves
#check ReflectedFiber.DesignHeat.card_moves
#check ReflectedFiber.DesignHeat.states
#check ReflectedFiber.DesignHeat.states_apply
#check ReflectedFiber.DesignHeat.adj
#check ReflectedFiber.DesignHeat.slice
#check ReflectedFiber.DesignHeat.modelEquiv
#check ReflectedFiber.DesignHeat.fiber
#check ReflectedFiber.DesignHeat.fiber_rhs
#check ReflectedFiber.DesignHeat.sliceTime
#check ReflectedFiber.DesignHeat.sliceTime_eq_of_hit
#check ReflectedFiber.DesignHeat.mixTime_fiber
#check ReflectedFiber.DesignHeat.cell
#check ReflectedFiber.DesignHeat.con
#check ReflectedFiber.DesignHeat.cells
#check ReflectedFiber.DesignHeat.moveData
#check ReflectedFiber.DesignHeat.design
#check ReflectedFiber.DesignHeat.family
#check ReflectedFiber.DesignHeat.scale_family
#check ReflectedFiber.DesignHeat.rhs_family
#check ReflectedFiber.DesignHeat.mixTime_family
#check ReflectedFiber.DesignHeat.prob_eq
#check ReflectedFiber.DesignHeat.center
#check ReflectedFiber.DesignHeat.center_apply
#check ReflectedFiber.DesignHeat.A_apply
#check ReflectedFiber.DesignHeat.rowSum_eq
#check ReflectedFiber.DesignHeat.rowSum_center
#check ReflectedFiber.DesignHeat.rhs_div_scale
#check ReflectedFiber.DesignHeat.positivePoint
#check ReflectedFiber.DesignHeat.sum_eq_one
#check ReflectedFiber.DesignHeat.norm_le_one
#check ReflectedFiber.DesignHeat.center_mem
#check ReflectedFiber.DesignHeat.isCompact_table
#check ReflectedFiber.DesignHeat.state_mem
#check ReflectedFiber.DesignHeat.eventually_near
#check ReflectedFiber.DesignHeat.table_nontrivial
#check ReflectedFiber.DesignHeat.exists_base
#check ReflectedFiber.DesignHeat.lim
#check ReflectedFiber.DesignHeat.tendsto_coordMax
#check ReflectedFiber.DesignHeat.labels
#check ReflectedFiber.DesignHeat.UR
#check ReflectedFiber.DesignHeat.UR_orthogonal
#check ReflectedFiber.DesignHeat.contr
#check ReflectedFiber.DesignHeat.mem_V
#check ReflectedFiber.DesignHeat.inversion_V
#check ReflectedFiber.DesignHeat.table
#check ReflectedFiber.DesignHeat.table_mem
#check ReflectedFiber.DesignHeat.contr_table
#check ReflectedFiber.DesignHeat.contrast
#check ReflectedFiber.DesignHeat.contrast_apply
#check ReflectedFiber.DesignHeat.coe_contrast_symm
#check ReflectedFiber.DesignHeat.inner_contrast
#check ReflectedFiber.DesignHeat.contrast_state
#check ReflectedFiber.DesignHeat.isSign_iff
#check ReflectedFiber.DesignHeat.body_eq
#check ReflectedFiber.DesignHeat.inner_move
#check ReflectedFiber.DesignHeat.sum_pairs
#check ReflectedFiber.DesignHeat.effective_eq
#check ReflectedFiber.DesignHeat.contrast_speed
#check ReflectedFiber.DesignHeat.designTime
#check ReflectedFiber.DesignHeat.designTime_eq
#check ReflectedFiber.DesignHeat.hit_designTime
#check ReflectedFiber.DesignHeat.mixTime_eq_designTime
#check ReflectedFiber.DesignHeat.generator_speed
#check ReflectedFiber.DesignHeat.pull
#check ReflectedFiber.DesignHeat.isHeatKernel_pull
#check ReflectedFiber.DesignHeat.worstTV_pull
#check ReflectedFiber.DesignHeat.kernel_limit
#check ReflectedFiber.DesignHeat.profile_limit
#check ReflectedFiber.DesignHeat.tendsto_designTime
#check ReflectedFiber.DesignHeat.design_time
#check ReflectedFiber.DesignHeat.design_lower
#check ReflectedFiber.DesignHeat.design_lower_hit

#print axioms ReflectedFiber.DesignHeat.corner
#print axioms ReflectedFiber.DesignHeat.measurableSet_corner
#print axioms ReflectedFiber.DesignHeat.integral_corner
#print axioms ReflectedFiber.DesignHeat.IsSign
#print axioms ReflectedFiber.DesignHeat.K5
#print axioms ReflectedFiber.DesignHeat.Cone5
#print axioms ReflectedFiber.DesignHeat.F5
#print axioms ReflectedFiber.DesignHeat.abs_le_one
#print axioms ReflectedFiber.DesignHeat.isClosed_K5
#print axioms ReflectedFiber.DesignHeat.isCompact_K5
#print axioms ReflectedFiber.DesignHeat.convex_K5
#print axioms ReflectedFiber.DesignHeat.zero_mem_interior
#print axioms ReflectedFiber.DesignHeat.nonempty_interior
#print axioms ReflectedFiber.DesignHeat.G
#print axioms ReflectedFiber.DesignHeat.card_G
#print axioms ReflectedFiber.DesignHeat.sg
#print axioms ReflectedFiber.DesignHeat.sg_cases
#print axioms ReflectedFiber.DesignHeat.sg_mul_self
#print axioms ReflectedFiber.DesignHeat.sg_sq
#print axioms ReflectedFiber.DesignHeat.sg_injective
#print axioms ReflectedFiber.DesignHeat.prod_sg
#print axioms ReflectedFiber.DesignHeat.act
#print axioms ReflectedFiber.DesignHeat.act_apply
#print axioms ReflectedFiber.DesignHeat.act_symm_apply
#print axioms ReflectedFiber.DesignHeat.act_injective
#print axioms ReflectedFiber.DesignHeat.exists_act_comp
#print axioms ReflectedFiber.DesignHeat.exists_act_symm
#print axioms ReflectedFiber.DesignHeat.act_mem_K5
#print axioms ReflectedFiber.DesignHeat.act_symm_mem_K5
#print axioms ReflectedFiber.DesignHeat.act_mem_K5_iff
#print axioms ReflectedFiber.DesignHeat.mem_K5_iff_of_cone
#print axioms ReflectedFiber.DesignHeat.mem_F5_iff
#print axioms ReflectedFiber.DesignHeat.F5_subset
#print axioms ReflectedFiber.DesignHeat.zero_mem_F5
#print axioms ReflectedFiber.DesignHeat.isClosed_F5
#print axioms ReflectedFiber.DesignHeat.isCompact_F5
#print axioms ReflectedFiber.DesignHeat.exists_act_symm_mem_cone
#print axioms ReflectedFiber.DesignHeat.exists_act_mem_F5
#print axioms ReflectedFiber.DesignHeat.Generic
#print axioms ReflectedFiber.DesignHeat.abs_antitone_of_cone
#print axioms ReflectedFiber.DesignHeat.act_unique
#print axioms ReflectedFiber.DesignHeat.ae_ne_zero_of_linear
#print axioms ReflectedFiber.DesignHeat.ae_generic
#print axioms ReflectedFiber.DesignHeat.measurePreserving_act
#print axioms ReflectedFiber.DesignHeat.setIntegral_K5
#print axioms ReflectedFiber.DesignHeat.volume_K5_pos
#print axioms ReflectedFiber.DesignHeat.volume_K5
#print axioms ReflectedFiber.DesignHeat.volume_F5_pos
#print axioms ReflectedFiber.DesignHeat.integral_vol
#print axioms ReflectedFiber.DesignHeat.integral_K5
#print axioms ReflectedFiber.DesignHeat.preimage_K5
#print axioms ReflectedFiber.DesignHeat.integral_act
#print axioms ReflectedFiber.DesignHeat.vert
#print axioms ReflectedFiber.DesignHeat.bary
#print axioms ReflectedFiber.DesignHeat.bary_apply
#print axioms ReflectedFiber.DesignHeat.bary_mem_F5
#print axioms ReflectedFiber.DesignHeat.mem_F5_iff_simplex
#print axioms ReflectedFiber.DesignHeat.corner_volume
#print axioms ReflectedFiber.DesignHeat.corner_moment
#print axioms ReflectedFiber.DesignHeat.integrable_corner
#print axioms ReflectedFiber.DesignHeat.integral_norm_sq_F5
#print axioms ReflectedFiber.DesignHeat.integral_norm_sq
#print axioms ReflectedFiber.DesignHeat.integral_coord
#print axioms ReflectedFiber.DesignHeat.integrable_coord_sq
#print axioms ReflectedFiber.DesignHeat.integral_coord_sq
#print axioms ReflectedFiber.DesignHeat.speed5
#print axioms ReflectedFiber.DesignHeat.speed5_apply
#print axioms ReflectedFiber.DesignHeat.isPosDef_speed5
#print axioms ReflectedFiber.DesignHeat.exists_heatKernel
#print axioms ReflectedFiber.DesignHeat.kernelProperties
#print axioms ReflectedFiber.DesignHeat.kernel_act
#print axioms ReflectedFiber.DesignHeat.tv_act
#print axioms ReflectedFiber.DesignHeat.chamberTV
#print axioms ReflectedFiber.DesignHeat.continuousOn_abs
#print axioms ReflectedFiber.DesignHeat.tv_eq_chamber
#print axioms ReflectedFiber.DesignHeat.exists_max
#print axioms ReflectedFiber.DesignHeat.maxTV
#print axioms ReflectedFiber.DesignHeat.worstTV_eq
#print axioms ReflectedFiber.DesignHeat.isGreatest_maxTV
#print axioms ReflectedFiber.DesignHeat.maxTV_strict
#print axioms ReflectedFiber.DesignHeat.rayleigh
#print axioms ReflectedFiber.DesignHeat.gap_le
#print axioms ReflectedFiber.DesignHeat.existsUnique_time
#print axioms ReflectedFiber.DesignHeat.lower_bound
#print axioms ReflectedFiber.DesignHeat.vec
#print axioms ReflectedFiber.DesignHeat.vec_injective
#print axioms ReflectedFiber.DesignHeat.mat
#print axioms ReflectedFiber.DesignHeat.mat_mulVec
#print axioms ReflectedFiber.DesignHeat.moves
#print axioms ReflectedFiber.DesignHeat.mem_moves
#print axioms ReflectedFiber.DesignHeat.card_moves
#print axioms ReflectedFiber.DesignHeat.states
#print axioms ReflectedFiber.DesignHeat.states_apply
#print axioms ReflectedFiber.DesignHeat.adj
#print axioms ReflectedFiber.DesignHeat.slice
#print axioms ReflectedFiber.DesignHeat.modelEquiv
#print axioms ReflectedFiber.DesignHeat.fiber
#print axioms ReflectedFiber.DesignHeat.fiber_rhs
#print axioms ReflectedFiber.DesignHeat.sliceTime
#print axioms ReflectedFiber.DesignHeat.sliceTime_eq_of_hit
#print axioms ReflectedFiber.DesignHeat.mixTime_fiber
#print axioms ReflectedFiber.DesignHeat.cell
#print axioms ReflectedFiber.DesignHeat.con
#print axioms ReflectedFiber.DesignHeat.cells
#print axioms ReflectedFiber.DesignHeat.moveData
#print axioms ReflectedFiber.DesignHeat.design
#print axioms ReflectedFiber.DesignHeat.family
#print axioms ReflectedFiber.DesignHeat.scale_family
#print axioms ReflectedFiber.DesignHeat.rhs_family
#print axioms ReflectedFiber.DesignHeat.mixTime_family
#print axioms ReflectedFiber.DesignHeat.prob_eq
#print axioms ReflectedFiber.DesignHeat.center
#print axioms ReflectedFiber.DesignHeat.center_apply
#print axioms ReflectedFiber.DesignHeat.A_apply
#print axioms ReflectedFiber.DesignHeat.rowSum_eq
#print axioms ReflectedFiber.DesignHeat.rowSum_center
#print axioms ReflectedFiber.DesignHeat.rhs_div_scale
#print axioms ReflectedFiber.DesignHeat.positivePoint
#print axioms ReflectedFiber.DesignHeat.sum_eq_one
#print axioms ReflectedFiber.DesignHeat.norm_le_one
#print axioms ReflectedFiber.DesignHeat.center_mem
#print axioms ReflectedFiber.DesignHeat.isCompact_table
#print axioms ReflectedFiber.DesignHeat.state_mem
#print axioms ReflectedFiber.DesignHeat.eventually_near
#print axioms ReflectedFiber.DesignHeat.table_nontrivial
#print axioms ReflectedFiber.DesignHeat.exists_base
#print axioms ReflectedFiber.DesignHeat.lim
#print axioms ReflectedFiber.DesignHeat.tendsto_coordMax
#print axioms ReflectedFiber.DesignHeat.labels
#print axioms ReflectedFiber.DesignHeat.UR
#print axioms ReflectedFiber.DesignHeat.UR_orthogonal
#print axioms ReflectedFiber.DesignHeat.contr
#print axioms ReflectedFiber.DesignHeat.mem_V
#print axioms ReflectedFiber.DesignHeat.inversion_V
#print axioms ReflectedFiber.DesignHeat.table
#print axioms ReflectedFiber.DesignHeat.table_mem
#print axioms ReflectedFiber.DesignHeat.contr_table
#print axioms ReflectedFiber.DesignHeat.contrast
#print axioms ReflectedFiber.DesignHeat.contrast_apply
#print axioms ReflectedFiber.DesignHeat.coe_contrast_symm
#print axioms ReflectedFiber.DesignHeat.inner_contrast
#print axioms ReflectedFiber.DesignHeat.contrast_state
#print axioms ReflectedFiber.DesignHeat.isSign_iff
#print axioms ReflectedFiber.DesignHeat.body_eq
#print axioms ReflectedFiber.DesignHeat.inner_move
#print axioms ReflectedFiber.DesignHeat.sum_pairs
#print axioms ReflectedFiber.DesignHeat.effective_eq
#print axioms ReflectedFiber.DesignHeat.contrast_speed
#print axioms ReflectedFiber.DesignHeat.designTime
#print axioms ReflectedFiber.DesignHeat.designTime_eq
#print axioms ReflectedFiber.DesignHeat.hit_designTime
#print axioms ReflectedFiber.DesignHeat.mixTime_eq_designTime
#print axioms ReflectedFiber.DesignHeat.generator_speed
#print axioms ReflectedFiber.DesignHeat.pull
#print axioms ReflectedFiber.DesignHeat.isHeatKernel_pull
#print axioms ReflectedFiber.DesignHeat.worstTV_pull
#print axioms ReflectedFiber.DesignHeat.kernel_limit
#print axioms ReflectedFiber.DesignHeat.profile_limit
#print axioms ReflectedFiber.DesignHeat.tendsto_designTime
#print axioms ReflectedFiber.DesignHeat.design_time
#print axioms ReflectedFiber.DesignHeat.design_lower
#print axioms ReflectedFiber.DesignHeat.design_lower_hit
