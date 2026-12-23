import ReflectedFiber.Applications.StripModes

/-!
# Audit of the public declarations of StripModes

Types and axiom dependencies, preceded by applicability checks that use only the hypotheses of
`paper/strip.tex`.
-/

open ReflectedFiber.Applications.StripModes
open ReflectedFiber.Applications.StripSpeed
open ReflectedFiber.Applications.StripResidual (N delta coord P_box h)

/-- The kernel comparison under exactly the paper's hypotheses, for the time interval `[1/2, 2]`. -/
example : ∃ C : ℝ, ∀ n m s : ℕ, 1 ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
    1 / 2 ≤ (s : ℝ) / (N n) ^ 2 → (s : ℝ) / (N n) ^ 2 ≤ 2 → ∀ z w : Box m n,
      |h m * N n * (P_box m n ^ s) z w - 1 - heatKernel m ((s : ℝ) / (N n) ^ 2)
        (coord m n z.1.val z.2.val) (coord m n w.1.val w.2.val)| ≤ C * delta m n := by
  obtain ⟨C, -, hC⟩ := exists_kernel_error (t₀ := 1 / 2) (by norm_num) 2
  refine ⟨C, fun n m s hm hmn hlo hhi z w => hC n ?_ m hmn s hlo hhi z w⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num at hmn; omega
  · exact hn

/-- The hypothesis bundle is inhabited, so the conditional lemmas are not vacuous. -/
example : ∃ n, StripModeHyp 1 n := by
  obtain ⟨N₀, h⟩ := exists_stripModeHyp
  refine ⟨N₀ + 1, h _ (Nat.le_succ _) 1 ?_⟩
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀]) (by norm_num)

-- StripModes/PointEval.lean
#check @ReflectedFiber.Applications.StripModes.cos1D
#print axioms ReflectedFiber.Applications.StripModes.cos1D
#check @ReflectedFiber.Applications.StripModes.abs_cos1D_le
#print axioms ReflectedFiber.Applications.StripModes.abs_cos1D_le
#check @ReflectedFiber.Applications.StripModes.lap1D
#print axioms ReflectedFiber.Applications.StripModes.lap1D
#check @ReflectedFiber.Applications.StripModes.eig1D
#print axioms ReflectedFiber.Applications.StripModes.eig1D
#check @ReflectedFiber.Applications.StripModes.lap1D_cos1D
#print axioms ReflectedFiber.Applications.StripModes.lap1D_cos1D
#check @ReflectedFiber.Applications.StripModes.sum_lap1D_mul
#print axioms ReflectedFiber.Applications.StripModes.sum_lap1D_mul
#check @ReflectedFiber.Applications.StripModes.lap1D_symm
#print axioms ReflectedFiber.Applications.StripModes.lap1D_symm
#check @ReflectedFiber.Applications.StripModes.eig1D_strictMono
#print axioms ReflectedFiber.Applications.StripModes.eig1D_strictMono
#check @ReflectedFiber.Applications.StripModes.sum_cos_midpoint_zero
#print axioms ReflectedFiber.Applications.StripModes.sum_cos_midpoint_zero
#check @ReflectedFiber.Applications.StripModes.cos1D_orthonormal
#print axioms ReflectedFiber.Applications.StripModes.cos1D_orthonormal
#check @ReflectedFiber.Applications.StripModes.cos1D_complete
#print axioms ReflectedFiber.Applications.StripModes.cos1D_complete
#check @ReflectedFiber.Applications.StripModes.lap1D_sum
#print axioms ReflectedFiber.Applications.StripModes.lap1D_sum
#check @ReflectedFiber.Applications.StripModes.uinner_sum_left
#print axioms ReflectedFiber.Applications.StripModes.uinner_sum_left
#check @ReflectedFiber.Applications.StripModes.prodCos
#print axioms ReflectedFiber.Applications.StripModes.prodCos
#check @ReflectedFiber.Applications.StripModes.abs_prodCos_le
#print axioms ReflectedFiber.Applications.StripModes.abs_prodCos_le
#check @ReflectedFiber.Applications.StripModes.prodCos_orthonormal
#print axioms ReflectedFiber.Applications.StripModes.prodCos_orthonormal
#check @ReflectedFiber.Applications.StripModes.prodCos_complete
#print axioms ReflectedFiber.Applications.StripModes.prodCos_complete
#check @ReflectedFiber.Applications.StripModes.lamB
#print axioms ReflectedFiber.Applications.StripModes.lamB
#check @ReflectedFiber.Applications.StripModes.lamB_nonneg
#print axioms ReflectedFiber.Applications.StripModes.lamB_nonneg
#check @ReflectedFiber.Applications.StripModes.lamB_ge
#print axioms ReflectedFiber.Applications.StripModes.lamB_ge
#check @ReflectedFiber.Applications.StripModes.energyB
#print axioms ReflectedFiber.Applications.StripModes.energyB
#check @ReflectedFiber.Applications.StripModes.p_mul_energyB_le_energy
#print axioms ReflectedFiber.Applications.StripModes.p_mul_energyB_le_energy
#check @ReflectedFiber.Applications.StripModes.energyB_eq_sum
#print axioms ReflectedFiber.Applications.StripModes.energyB_eq_sum
#check @ReflectedFiber.Applications.StripModes.sum_prodCos_sq_eq_L2NormSq
#print axioms ReflectedFiber.Applications.StripModes.sum_prodCos_sq_eq_L2NormSq
#check @ReflectedFiber.Applications.StripModes.sum_Icc_inv_le_one_add_log
#print axioms ReflectedFiber.Applications.StripModes.sum_Icc_inv_le_one_add_log
#check @ReflectedFiber.Applications.StripModes.sum_inv_fin_pos_le
#print axioms ReflectedFiber.Applications.StripModes.sum_inv_fin_pos_le
#check @ReflectedFiber.Applications.StripModes.sum_inv_one_add_p_lamB_le
#print axioms ReflectedFiber.Applications.StripModes.sum_inv_one_add_p_lamB_le
#check @ReflectedFiber.Applications.StripModes.abs_le_pointEval_mul_plusNorm
#print axioms ReflectedFiber.Applications.StripModes.abs_le_pointEval_mul_plusNorm
#check @ReflectedFiber.Applications.StripModes.eta_mul_one_add_log_h_le
#print axioms ReflectedFiber.Applications.StripModes.eta_mul_one_add_log_h_le
#check @ReflectedFiber.Applications.StripModes.C_pt
#print axioms ReflectedFiber.Applications.StripModes.C_pt
#check @ReflectedFiber.Applications.StripModes.abs_le_C_pt_mul_plusNorm
#print axioms ReflectedFiber.Applications.StripModes.abs_le_C_pt_mul_plusNorm
#check @ReflectedFiber.Applications.StripModes.sum_b_eq_zero
#print axioms ReflectedFiber.Applications.StripModes.sum_b_eq_zero
#check @ReflectedFiber.Applications.StripModes.abs_b_le
#print axioms ReflectedFiber.Applications.StripModes.abs_b_le
#check @ReflectedFiber.Applications.StripModes.abs_uinner_testFn_sub_delta_le
#print axioms ReflectedFiber.Applications.StripModes.abs_uinner_testFn_sub_delta_le
#check @ReflectedFiber.Applications.StripModes.L2Norm_testFn_sub_prodCos_le
#print axioms ReflectedFiber.Applications.StripModes.L2Norm_testFn_sub_prodCos_le
-- StripModes/Spectrum.lean
#check @ReflectedFiber.Applications.StripModes.P_box_isHermitian
#print axioms ReflectedFiber.Applications.StripModes.P_box_isHermitian
#check @ReflectedFiber.Applications.StripModes.stripEigenbasis
#print axioms ReflectedFiber.Applications.StripModes.stripEigenbasis
#check @ReflectedFiber.Applications.StripModes.eigE
#print axioms ReflectedFiber.Applications.StripModes.eigE
#check @ReflectedFiber.Applications.StripModes.eigL
#print axioms ReflectedFiber.Applications.StripModes.eigL
#check @ReflectedFiber.Applications.StripModes.eigE_orthonormal
#print axioms ReflectedFiber.Applications.StripModes.eigE_orthonormal
#check @ReflectedFiber.Applications.StripModes.eigE_eigen
#print axioms ReflectedFiber.Applications.StripModes.eigE_eigen
#check @ReflectedFiber.Applications.StripModes.eigE_complete
#print axioms ReflectedFiber.Applications.StripModes.eigE_complete
#check @ReflectedFiber.Applications.StripModes.eigL_nonneg
#print axioms ReflectedFiber.Applications.StripModes.eigL_nonneg
#check @ReflectedFiber.Applications.StripModes.eigE_uinner_expand
#print axioms ReflectedFiber.Applications.StripModes.eigE_uinner_expand
#check @ReflectedFiber.Applications.StripModes.eigE_plusNormSq_eq
#print axioms ReflectedFiber.Applications.StripModes.eigE_plusNormSq_eq
#check @ReflectedFiber.Applications.StripModes.eigE_dualNorm_sq_eq
#print axioms ReflectedFiber.Applications.StripModes.eigE_dualNorm_sq_eq
#check @ReflectedFiber.Applications.StripModes.uinner_sub_right
#print axioms ReflectedFiber.Applications.StripModes.uinner_sub_right
#check @ReflectedFiber.Applications.StripModes.uinner_neg_right
#print axioms ReflectedFiber.Applications.StripModes.uinner_neg_right
#check @ReflectedFiber.Applications.StripModes.nu_le
#print axioms ReflectedFiber.Applications.StripModes.nu_le
#check @ReflectedFiber.Applications.StripModes.le_nu
#print axioms ReflectedFiber.Applications.StripModes.le_nu
#check @ReflectedFiber.Applications.StripModes.nu_nonneg
#print axioms ReflectedFiber.Applications.StripModes.nu_nonneg
#check @ReflectedFiber.Applications.StripModes.stepEig
#print axioms ReflectedFiber.Applications.StripModes.stepEig
#check @ReflectedFiber.Applications.StripModes.P_box_mulVec_eigenbasis
#print axioms ReflectedFiber.Applications.StripModes.P_box_mulVec_eigenbasis
#check @ReflectedFiber.Applications.StripModes.P_box_pow_mulVec_eigenbasis
#print axioms ReflectedFiber.Applications.StripModes.P_box_pow_mulVec_eigenbasis
#check @ReflectedFiber.Applications.StripModes.energy_le_N_sq_mul_L2NormSq
#print axioms ReflectedFiber.Applications.StripModes.energy_le_N_sq_mul_L2NormSq
#check @ReflectedFiber.Applications.StripModes.stripEigenbasis_lam_le_N_sq
#print axioms ReflectedFiber.Applications.StripModes.stripEigenbasis_lam_le_N_sq
#check @ReflectedFiber.Applications.StripModes.stepEig_nonneg
#print axioms ReflectedFiber.Applications.StripModes.stepEig_nonneg
#check @ReflectedFiber.Applications.StripModes.stepEig_le_one
#print axioms ReflectedFiber.Applications.StripModes.stepEig_le_one
#check @ReflectedFiber.Applications.StripModes.h_mul_N_mul_P_box_pow
#print axioms ReflectedFiber.Applications.StripModes.h_mul_N_mul_P_box_pow
#check @ReflectedFiber.Applications.StripModes.sum_eigenbasis_sq
#print axioms ReflectedFiber.Applications.StripModes.sum_eigenbasis_sq
#check @ReflectedFiber.Applications.StripModes.K_cut
#print axioms ReflectedFiber.Applications.StripModes.K_cut
#check @ReflectedFiber.Applications.StripModes.J_cut
#print axioms ReflectedFiber.Applications.StripModes.J_cut
#check @ReflectedFiber.Applications.StripModes.R_cut
#print axioms ReflectedFiber.Applications.StripModes.R_cut
#check @ReflectedFiber.Applications.StripModes.specIdx
#print axioms ReflectedFiber.Applications.StripModes.specIdx
#check @ReflectedFiber.Applications.StripModes.Q_proj
#print axioms ReflectedFiber.Applications.StripModes.Q_proj
#check @ReflectedFiber.Applications.StripModes.speed_ge_one_twelfth
#print axioms ReflectedFiber.Applications.StripModes.speed_ge_one_twelfth
#check @ReflectedFiber.Applications.StripModes.speed_le_one_eighth
#print axioms ReflectedFiber.Applications.StripModes.speed_le_one_eighth
#check @ReflectedFiber.Applications.StripModes.nu_gap_ge
#print axioms ReflectedFiber.Applications.StripModes.nu_gap_ge
#check @ReflectedFiber.Applications.StripModes.specIdx_disjoint
#print axioms ReflectedFiber.Applications.StripModes.specIdx_disjoint
#check @ReflectedFiber.Applications.StripModes.uinner_Q_proj_eigen
#print axioms ReflectedFiber.Applications.StripModes.uinner_Q_proj_eigen
#check @ReflectedFiber.Applications.StripModes.uinner_sub_Q_proj_eigen
#print axioms ReflectedFiber.Applications.StripModes.uinner_sub_Q_proj_eigen
#check @ReflectedFiber.Applications.StripModes.plusNorm_sub_Q_proj_le_dual
#print axioms ReflectedFiber.Applications.StripModes.plusNorm_sub_Q_proj_le_dual
#check @ReflectedFiber.Applications.StripModes.plusNorm_sub_Q_proj_le
#print axioms ReflectedFiber.Applications.StripModes.plusNorm_sub_Q_proj_le
#check @ReflectedFiber.Applications.StripModes.no_ortho_unit_below_R
#print axioms ReflectedFiber.Applications.StripModes.no_ortho_unit_below_R
#check @ReflectedFiber.Applications.StripModes.StripModeHyp
#print axioms ReflectedFiber.Applications.StripModes.StripModeHyp
#check @ReflectedFiber.Applications.StripModes.StripModeHyp.hmn
#print axioms ReflectedFiber.Applications.StripModes.StripModeHyp.hmn
#check @ReflectedFiber.Applications.StripModes.nu_add_le_R_cut
#print axioms ReflectedFiber.Applications.StripModes.nu_add_le_R_cut
#check @ReflectedFiber.Applications.StripModes.abs_L2NormSq_Q_proj_sub_one_le
#print axioms ReflectedFiber.Applications.StripModes.abs_L2NormSq_Q_proj_sub_one_le
#check @ReflectedFiber.Applications.StripModes.L2Norm_Q_proj_ge_half
#print axioms ReflectedFiber.Applications.StripModes.L2Norm_Q_proj_ge_half
#check @ReflectedFiber.Applications.StripModes.specIdx_card_eq_one
#print axioms ReflectedFiber.Applications.StripModes.specIdx_card_eq_one
#check @ReflectedFiber.Applications.StripModes.modeIdx
#print axioms ReflectedFiber.Applications.StripModes.modeIdx
#check @ReflectedFiber.Applications.StripModes.specIdx_eq_singleton
#print axioms ReflectedFiber.Applications.StripModes.specIdx_eq_singleton
#check @ReflectedFiber.Applications.StripModes.modeLam
#print axioms ReflectedFiber.Applications.StripModes.modeLam
#check @ReflectedFiber.Applications.StripModes.modePhi
#print axioms ReflectedFiber.Applications.StripModes.modePhi
#check @ReflectedFiber.Applications.StripModes.modeIdx_injective
#print axioms ReflectedFiber.Applications.StripModes.modeIdx_injective
#check @ReflectedFiber.Applications.StripModes.modePhi_L2NormSq
#print axioms ReflectedFiber.Applications.StripModes.modePhi_L2NormSq
#check @ReflectedFiber.Applications.StripModes.modePhi_L2Norm
#print axioms ReflectedFiber.Applications.StripModes.modePhi_L2Norm
#check @ReflectedFiber.Applications.StripModes.modePhi_uinner_testFn
#print axioms ReflectedFiber.Applications.StripModes.modePhi_uinner_testFn
#check @ReflectedFiber.Applications.StripModes.modePhi_eigen
#print axioms ReflectedFiber.Applications.StripModes.modePhi_eigen
#check @ReflectedFiber.Applications.StripModes.modePhi_outer_eq
#print axioms ReflectedFiber.Applications.StripModes.modePhi_outer_eq
#check @ReflectedFiber.Applications.StripModes.modeLam_zero
#print axioms ReflectedFiber.Applications.StripModes.modeLam_zero
#check @ReflectedFiber.Applications.StripModes.modePhi_zero
#print axioms ReflectedFiber.Applications.StripModes.modePhi_zero
#check @ReflectedFiber.Applications.StripModes.retainedIdx
#print axioms ReflectedFiber.Applications.StripModes.retainedIdx
#check @ReflectedFiber.Applications.StripModes.other_lam_ge
#print axioms ReflectedFiber.Applications.StripModes.other_lam_ge
#check @ReflectedFiber.Applications.StripModes.C_lam
#print axioms ReflectedFiber.Applications.StripModes.C_lam
#check @ReflectedFiber.Applications.StripModes.C_phi
#print axioms ReflectedFiber.Applications.StripModes.C_phi
#check @ReflectedFiber.Applications.StripModes.abs_modeLam_sub_nu_le
#print axioms ReflectedFiber.Applications.StripModes.abs_modeLam_sub_nu_le
#check @ReflectedFiber.Applications.StripModes.abs_modePhi_sub_testFn_le
#print axioms ReflectedFiber.Applications.StripModes.abs_modePhi_sub_testFn_le
#check @ReflectedFiber.Applications.StripModes.eta_le_paper_range
#print axioms ReflectedFiber.Applications.StripModes.eta_le_paper_range
#check @ReflectedFiber.Applications.StripModes.delta_le_paper_range
#print axioms ReflectedFiber.Applications.StripModes.delta_le_paper_range
#check @ReflectedFiber.Applications.StripModes.exists_stripModeHyp
#print axioms ReflectedFiber.Applications.StripModes.exists_stripModeHyp
-- StripModes/Kernel.lean
#check @ReflectedFiber.Applications.StripModes.abs_one_sub_pow_sub_exp_le
#print axioms ReflectedFiber.Applications.StripModes.abs_one_sub_pow_sub_exp_le
#check @ReflectedFiber.Applications.StripModes.abs_exp_neg_sub_exp_neg_le
#print axioms ReflectedFiber.Applications.StripModes.abs_exp_neg_sub_exp_neg_le
#check @ReflectedFiber.Applications.StripModes.heatKernel
#print axioms ReflectedFiber.Applications.StripModes.heatKernel
#check @ReflectedFiber.Applications.StripModes.heatTerm
#print axioms ReflectedFiber.Applications.StripModes.heatTerm
#check @ReflectedFiber.Applications.StripModes.heatKernel_eq_tsum
#print axioms ReflectedFiber.Applications.StripModes.heatKernel_eq_tsum
#check @ReflectedFiber.Applications.StripModes.abs_modeFn_le
#print axioms ReflectedFiber.Applications.StripModes.abs_modeFn_le
#check @ReflectedFiber.Applications.StripModes.modeMajorant
#print axioms ReflectedFiber.Applications.StripModes.modeMajorant
#check @ReflectedFiber.Applications.StripModes.modeMajorant_nonneg
#print axioms ReflectedFiber.Applications.StripModes.modeMajorant_nonneg
#check @ReflectedFiber.Applications.StripModes.summable_modeMajorant
#print axioms ReflectedFiber.Applications.StripModes.summable_modeMajorant
#check @ReflectedFiber.Applications.StripModes.pow_mul_exp_le_majorant
#print axioms ReflectedFiber.Applications.StripModes.pow_mul_exp_le_majorant
#check @ReflectedFiber.Applications.StripModes.abs_heatTerm_le
#print axioms ReflectedFiber.Applications.StripModes.abs_heatTerm_le
#check @ReflectedFiber.Applications.StripModes.abs_heatTerm_le_majorant
#print axioms ReflectedFiber.Applications.StripModes.abs_heatTerm_le_majorant
#check @ReflectedFiber.Applications.StripModes.summable_majorant_succ
#print axioms ReflectedFiber.Applications.StripModes.summable_majorant_succ
#check @ReflectedFiber.Applications.StripModes.summable_heatTerm
#print axioms ReflectedFiber.Applications.StripModes.summable_heatTerm
#check @ReflectedFiber.Applications.StripModes.abs_heatKernel_le
#print axioms ReflectedFiber.Applications.StripModes.abs_heatKernel_le
#check @ReflectedFiber.Applications.StripModes.N_le_exp_J
#print axioms ReflectedFiber.Applications.StripModes.N_le_exp_J
#check @ReflectedFiber.Applications.StripModes.stepEig_pow_le_exp
#print axioms ReflectedFiber.Applications.StripModes.stepEig_pow_le_exp
#check @ReflectedFiber.Applications.StripModes.abs_spectral_sum_le
#print axioms ReflectedFiber.Applications.StripModes.abs_spectral_sum_le
#check @ReflectedFiber.Applications.StripModes.tailConst
#print axioms ReflectedFiber.Applications.StripModes.tailConst
#check @ReflectedFiber.Applications.StripModes.abs_highFreq_le
#print axioms ReflectedFiber.Applications.StripModes.abs_highFreq_le
#check @ReflectedFiber.Applications.StripModes.inv_N_le_delta
#print axioms ReflectedFiber.Applications.StripModes.inv_N_le_delta
#check @ReflectedFiber.Applications.StripModes.modeLam_mem
#print axioms ReflectedFiber.Applications.StripModes.modeLam_mem
#check @ReflectedFiber.Applications.StripModes.abs_modePhi_le
#print axioms ReflectedFiber.Applications.StripModes.abs_modePhi_le
#check @ReflectedFiber.Applications.StripModes.retainedConst
#print axioms ReflectedFiber.Applications.StripModes.retainedConst
#check @ReflectedFiber.Applications.StripModes.abs_retained_term_le
#print axioms ReflectedFiber.Applications.StripModes.abs_retained_term_le
#check @ReflectedFiber.Applications.StripModes.kernelConst
#print axioms ReflectedFiber.Applications.StripModes.kernelConst
#check @ReflectedFiber.Applications.StripModes.retained_sum_eq
#print axioms ReflectedFiber.Applications.StripModes.retained_sum_eq
#check @ReflectedFiber.Applications.StripModes.kernel_error
#print axioms ReflectedFiber.Applications.StripModes.kernel_error
#check @ReflectedFiber.Applications.StripModes.exists_kernel_error
#print axioms ReflectedFiber.Applications.StripModes.exists_kernel_error
#check @ReflectedFiber.Applications.StripModes.rowTV
#print axioms ReflectedFiber.Applications.StripModes.rowTV
#check @ReflectedFiber.Applications.StripModes.gridTV
#print axioms ReflectedFiber.Applications.StripModes.gridTV
#check @ReflectedFiber.Applications.StripModes.card_box
#print axioms ReflectedFiber.Applications.StripModes.card_box
#check @ReflectedFiber.Applications.StripModes.tableTime_eq
#print axioms ReflectedFiber.Applications.StripModes.tableTime_eq
#check @ReflectedFiber.Applications.StripModes.abs_rowTV_sub_gridTV_le
#print axioms ReflectedFiber.Applications.StripModes.abs_rowTV_sub_gridTV_le
#check @ReflectedFiber.Applications.StripModes.exists_rowTV_error
#print axioms ReflectedFiber.Applications.StripModes.exists_rowTV_error
#check @ReflectedFiber.Applications.StripModes.exists_worstTV_error
#print axioms ReflectedFiber.Applications.StripModes.exists_worstTV_error
-- StripModes.lean
#check @ReflectedFiber.Applications.StripModes.exists_mode_localization
#print axioms ReflectedFiber.Applications.StripModes.exists_mode_localization
