import ReflectedFiber.Applications.SquareProfile
open Filter Topology ReflectedFiber ReflectedFiber.SquareProfile ReflectedFiber.SquareMesh

/-! The statements of the paper from `k ≥ 2` alone: no further hypothesis is left. -/

example (k : ℕ) (hk : 2 ≤ k) :
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    Tendsto (fun n : ℕ => ⨆ p : Point k (n+1) × Set.Ici (0:ℝ),
      |D k n.succ_pos p.1 ⌊((n+1:ℕ):ℝ)^2*p.2⌋₊ -
        F k (scaled k p.1) (p.2 / (((k-1)^2 : ℕ) : ℝ))|) atTop (𝓝 0) :=
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  profile_iSup k

example (k : ℕ) (hk : 2 ≤ k) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    Tendsto (fun n : ℕ => ⨆ x : Point k (n+1), |(T k n.succ_pos x α : ℝ) / ((n+1:ℕ):ℝ)^2 -
      (((k-1)^2 : ℕ) : ℝ) * tau k (scaled k x) α|) atTop (𝓝 0) :=
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  threshold_iSup k h0 h1

/-- At `k = 2` the clock is `t/1`. -/
example : SquareBridge.d 2 = 1 := rfl

/-- The three tables with `k = n = 2` have the eigenvalues `1, 3/4, 1/4`. -/
example : eigen 2 0 = 1 ∧ eigen 2 1 = 3/4 ∧ eigen 2 2 = 1/4 := by
  refine ⟨by simp [eigen], ?_, ?_⟩
  · rw [eigen, show ((1:ℕ):ℝ) * Real.pi / (2*(((2:ℕ):ℝ)+1)) = Real.pi/6 by push_cast; ring,
      Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [eigen, show ((2:ℕ):ℝ) * Real.pi / (2*(((2:ℕ):ℝ)+1)) = Real.pi/3 by push_cast; ring,
      Real.cos_pi_div_three]
    norm_num

#check @ReflectedFiber.SquareProfile.k_pos
#print axioms ReflectedFiber.SquareProfile.k_pos
#check @ReflectedFiber.SquareProfile.d_pos
#print axioms ReflectedFiber.SquareProfile.d_pos
#check @ReflectedFiber.SquareProfile.d_cast
#print axioms ReflectedFiber.SquareProfile.d_cast
#check @ReflectedFiber.SquareProfile.interior_nonempty
#print axioms ReflectedFiber.SquareProfile.interior_nonempty
#check @ReflectedFiber.SquareProfile.nontrivial_V
#print axioms ReflectedFiber.SquareProfile.nontrivial_V
#check @ReflectedFiber.SquareProfile.isPosDef_id
#print axioms ReflectedFiber.SquareProfile.isPosDef_id
#check @ReflectedFiber.SquareProfile.exists_heat
#print axioms ReflectedFiber.SquareProfile.exists_heat
#check @ReflectedFiber.SquareProfile.heat
#print axioms ReflectedFiber.SquareProfile.heat
#check @ReflectedFiber.SquareProfile.heat_spec
#print axioms ReflectedFiber.SquareProfile.heat_spec
#check @ReflectedFiber.SquareProfile.heat_unique
#print axioms ReflectedFiber.SquareProfile.heat_unique
#check @ReflectedFiber.SquareProfile.rel
#print axioms ReflectedFiber.SquareProfile.rel
#check @ReflectedFiber.SquareProfile.continuous_rel
#print axioms ReflectedFiber.SquareProfile.continuous_rel
#check @ReflectedFiber.SquareProfile.rel_translate
#print axioms ReflectedFiber.SquareProfile.rel_translate
#check @ReflectedFiber.SquareProfile.translate_rel
#print axioms ReflectedFiber.SquareProfile.translate_rel
#check @ReflectedFiber.SquareProfile.rel_mem
#print axioms ReflectedFiber.SquareProfile.rel_mem
#check @ReflectedFiber.SquareProfile.heatE
#print axioms ReflectedFiber.SquareProfile.heatE
#check @ReflectedFiber.SquareProfile.effective
#print axioms ReflectedFiber.SquareProfile.effective
#check @ReflectedFiber.SquareProfile.unshift
#print axioms ReflectedFiber.SquareProfile.unshift
#check @ReflectedFiber.SquareProfile.unshift_shiftIso
#print axioms ReflectedFiber.SquareProfile.unshift_shiftIso
#check @ReflectedFiber.SquareProfile.unshift_preimage
#print axioms ReflectedFiber.SquareProfile.unshift_preimage
#check @ReflectedFiber.SquareProfile.unshift_fwd
#print axioms ReflectedFiber.SquareProfile.unshift_fwd
#check @ReflectedFiber.SquareProfile.limitHeat
#print axioms ReflectedFiber.SquareProfile.limitHeat
#check @ReflectedFiber.SquareProfile.limitHeat_spec
#print axioms ReflectedFiber.SquareProfile.limitHeat_spec
#check @ReflectedFiber.SquareProfile.limitHeat_fwd
#print axioms ReflectedFiber.SquareProfile.limitHeat_fwd
#check @ReflectedFiber.SquareProfile.tv_limitHeat
#print axioms ReflectedFiber.SquareProfile.tv_limitHeat
#check @ReflectedFiber.SquareProfile.weak_neumann
#print axioms ReflectedFiber.SquareProfile.weak_neumann
#check @ReflectedFiber.SquareProfile.kernel_identified
#print axioms ReflectedFiber.SquareProfile.kernel_identified
#check @ReflectedFiber.SquareProfile.Legal
#print axioms ReflectedFiber.SquareProfile.Legal
#check @ReflectedFiber.SquareProfile.rectangles
#print axioms ReflectedFiber.SquareProfile.rectangles
#check @ReflectedFiber.SquareProfile.diff
#print axioms ReflectedFiber.SquareProfile.diff
#check @ReflectedFiber.SquareProfile.card_rectangles
#print axioms ReflectedFiber.SquareProfile.card_rectangles
#check @ReflectedFiber.SquareProfile.discrete_energy
#print axioms ReflectedFiber.SquareProfile.discrete_energy
#check @ReflectedFiber.SquareProfile.frame
#print axioms ReflectedFiber.SquareProfile.frame
#check @ReflectedFiber.SquareProfile.D
#print axioms ReflectedFiber.SquareProfile.D
#check @ReflectedFiber.SquareProfile.T
#print axioms ReflectedFiber.SquareProfile.T
#check @ReflectedFiber.SquareProfile.F
#print axioms ReflectedFiber.SquareProfile.F
#check @ReflectedFiber.SquareProfile.tau
#print axioms ReflectedFiber.SquareProfile.tau
#check @ReflectedFiber.SquareProfile.F_zero
#print axioms ReflectedFiber.SquareProfile.F_zero
#check @ReflectedFiber.SquareProfile.F_of_pos
#print axioms ReflectedFiber.SquareProfile.F_of_pos
#check @ReflectedFiber.SquareProfile.F_eq
#print axioms ReflectedFiber.SquareProfile.F_eq
#check @ReflectedFiber.SquareProfile.tau_eq
#print axioms ReflectedFiber.SquareProfile.tau_eq
#check @ReflectedFiber.SquareProfile.tv_family
#print axioms ReflectedFiber.SquareProfile.tv_family
#check @ReflectedFiber.SquareProfile.mixTime_family
#print axioms ReflectedFiber.SquareProfile.mixTime_family
#check @ReflectedFiber.SquareProfile.limitTV_limit
#print axioms ReflectedFiber.SquareProfile.limitTV_limit
#check @ReflectedFiber.SquareProfile.mixTimeFrom_limit
#print axioms ReflectedFiber.SquareProfile.mixTimeFrom_limit
#check @ReflectedFiber.SquareProfile.tau_spec
#print axioms ReflectedFiber.SquareProfile.tau_spec
#check @ReflectedFiber.SquareProfile.profile
#print axioms ReflectedFiber.SquareProfile.profile
#check @ReflectedFiber.SquareProfile.profile_iSup
#print axioms ReflectedFiber.SquareProfile.profile_iSup
#check @ReflectedFiber.SquareProfile.threshold_uniform
#print axioms ReflectedFiber.SquareProfile.threshold_uniform
#check @ReflectedFiber.SquareProfile.threshold
#print axioms ReflectedFiber.SquareProfile.threshold
#check @ReflectedFiber.SquareProfile.threshold_iSup
#print axioms ReflectedFiber.SquareProfile.threshold_iSup
#check @ReflectedFiber.SquareProfile.firstRow
#print axioms ReflectedFiber.SquareProfile.firstRow
#check @ReflectedFiber.SquareProfile.firstRow_zero
#print axioms ReflectedFiber.SquareProfile.firstRow_zero
#check @ReflectedFiber.SquareProfile.firstRow_P
#print axioms ReflectedFiber.SquareProfile.firstRow_P
#check @ReflectedFiber.SquareProfile.chain
#print axioms ReflectedFiber.SquareProfile.chain
#check @ReflectedFiber.SquareProfile.row
#print axioms ReflectedFiber.SquareProfile.row
#check @ReflectedFiber.SquareProfile.row_pow
#print axioms ReflectedFiber.SquareProfile.row_pow
#check @ReflectedFiber.SquareProfile.eigen
#print axioms ReflectedFiber.SquareProfile.eigen
#check @ReflectedFiber.SquareProfile.cosVec
#print axioms ReflectedFiber.SquareProfile.cosVec
#check @ReflectedFiber.SquareProfile.eigen_eq_rate
#print axioms ReflectedFiber.SquareProfile.eigen_eq_rate
#check @ReflectedFiber.SquareProfile.cosVec_eigen
#print axioms ReflectedFiber.SquareProfile.cosVec_eigen
#check @ReflectedFiber.SquareProfile.eigen_strictAnti
#print axioms ReflectedFiber.SquareProfile.eigen_strictAnti
#check @ReflectedFiber.SquareProfile.segment_charpoly
#print axioms ReflectedFiber.SquareProfile.segment_charpoly
#check @ReflectedFiber.SquareProfile.seg
#print axioms ReflectedFiber.SquareProfile.seg
#check @ReflectedFiber.SquareProfile.seg_mem
#print axioms ReflectedFiber.SquareProfile.seg_mem
#check @ReflectedFiber.SquareProfile.seg_one
#print axioms ReflectedFiber.SquareProfile.seg_one
#check @ReflectedFiber.SquareProfile.dist_seg
#print axioms ReflectedFiber.SquareProfile.dist_seg
#check @ReflectedFiber.SquareProfile.continuous_seg
#print axioms ReflectedFiber.SquareProfile.continuous_seg
#check @ReflectedFiber.SquareProfile.integral_seg
#print axioms ReflectedFiber.SquareProfile.integral_seg
#check @ReflectedFiber.SquareProfile.heatE_series
#print axioms ReflectedFiber.SquareProfile.heatE_series
#check @ReflectedFiber.SquareProfile.segment_density
#print axioms ReflectedFiber.SquareProfile.segment_density
#check @ReflectedFiber.SquareProfile.exists_seg
#print axioms ReflectedFiber.SquareProfile.exists_seg
#check @ReflectedFiber.SquareProfile.F_seg
#print axioms ReflectedFiber.SquareProfile.F_seg
#check @ReflectedFiber.SquareProfile.segment_endpoint
#print axioms ReflectedFiber.SquareProfile.segment_endpoint
#check @ReflectedFiber.SquareProfile.inverse_gap
#print axioms ReflectedFiber.SquareProfile.inverse_gap
#check @ReflectedFiber.SquareProfile.inverse_gap_limit
#print axioms ReflectedFiber.SquareProfile.inverse_gap_limit
