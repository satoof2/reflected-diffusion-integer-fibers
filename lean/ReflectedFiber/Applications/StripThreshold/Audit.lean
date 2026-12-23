import ReflectedFiber.Applications.StripThreshold

/-!
# Audit of the public declarations of StripThreshold

Applicability checks under the hypotheses of `paper/tables.tex` Chapter 16, then types and axioms.
-/

open Filter Topology Asymptotics
open ReflectedFiber.Applications.StripThreshold
open ReflectedFiber.Applications.StripSpeed (tableTime H)

/-- The boxed estimate from `1 ≤ m ≤ n^(3/5)` alone, for whichever proof of `m ≤ n` is supplied. -/
example : ∃ C : ℝ, ∀ m n : ℕ, 1 ≤ m → (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) → ∀ h : m ≤ n,
    |(tableTime h : ℝ) / (n : ℝ) ^ 2 - 8 * H * (1 + 1 / (3 * (m : ℝ) + 2))| ≤
      C * (1 / (n : ℝ) + (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) :=
  let ⟨C, _, h⟩ := uniform_remainder
  ⟨C, fun m n h1 h2 _ => h m n h1 h2⟩

/-- The mixing time in the statements is the first step at which every start is within `1/4` of
uniform, for the explicit transition matrix `tableP` of the `2 × 3` tables. -/
example {m n : ℕ} (h : m ≤ n) :
    letI := Fintype.ofEquiv _ (ReflectedFiber.Applications.StripSpeed.rectangle h).symm
    tableTime h = sInf {t : ℕ | (⨆ z, 1 / 2 * ∑ y, |(ReflectedFiber.Applications.StripSpeed.tableP h ^ t)
      z y - (Fintype.card (ReflectedFiber.Applications.StripSpeed.Table m n) : ℝ)⁻¹|) ≤ 1 / 4} := rfl

/-- The hypotheses of `second_term` are inhabited: `m = k`, `n = k²`. -/
example : (fun k : ℕ => (tableTime (Nat.le_self_pow two_ne_zero k) : ℝ) -
    (8 * H * ((k ^ 2 : ℕ) : ℝ) ^ 2 + 8 * H / 3 * (((k ^ 2 : ℕ) : ℝ) ^ 2 / k))) =o[atTop]
      fun k : ℕ => ((k ^ 2 : ℕ) : ℝ) ^ 2 / k := by
  refine second_term (m := fun k => k) (n := fun k => k ^ 2) _ tendsto_id ?_
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (isLittleO_iff_tendsto' ?_).mpr (hlim.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with k hk h0
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact absurd h0 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [Function.comp_apply]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
    nth_rewrite 2 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_sub hk0]
    norm_num

-- StripThreshold/Crossing.lean
#check @ReflectedFiber.Applications.StripThreshold.G
#print axioms ReflectedFiber.Applications.StripThreshold.G
#check @ReflectedFiber.Applications.StripThreshold.prof
#print axioms ReflectedFiber.Applications.StripThreshold.prof
#check @ReflectedFiber.Applications.StripThreshold.qOf
#print axioms ReflectedFiber.Applications.StripThreshold.qOf
#check @ReflectedFiber.Applications.StripThreshold.dStar
#print axioms ReflectedFiber.Applications.StripThreshold.dStar
#check @ReflectedFiber.Applications.StripThreshold.qOf_pos
#print axioms ReflectedFiber.Applications.StripThreshold.qOf_pos
#check @ReflectedFiber.Applications.StripThreshold.qOf_lt_one
#print axioms ReflectedFiber.Applications.StripThreshold.qOf_lt_one
#check @ReflectedFiber.Applications.StripThreshold.qOf_anti
#print axioms ReflectedFiber.Applications.StripThreshold.qOf_anti
#check @ReflectedFiber.Applications.StripThreshold.series_eq
#print axioms ReflectedFiber.Applications.StripThreshold.series_eq
#check @ReflectedFiber.Applications.StripThreshold.pow_sq_le
#print axioms ReflectedFiber.Applications.StripThreshold.pow_sq_le
#check @ReflectedFiber.Applications.StripThreshold.summable_pow_sq
#print axioms ReflectedFiber.Applications.StripThreshold.summable_pow_sq
#check @ReflectedFiber.Applications.StripThreshold.abs_term_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_term_le
#check @ReflectedFiber.Applications.StripThreshold.summable_term
#print axioms ReflectedFiber.Applications.StripThreshold.summable_term
#check @ReflectedFiber.Applications.StripThreshold.continuous_G
#print axioms ReflectedFiber.Applications.StripThreshold.continuous_G
#check @ReflectedFiber.Applications.StripThreshold.intervalIntegrable_abs_G
#print axioms ReflectedFiber.Applications.StripThreshold.intervalIntegrable_abs_G
#check @ReflectedFiber.Applications.StripThreshold.abs_G_sub_two_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_G_sub_two_le
#check @ReflectedFiber.Applications.StripThreshold.abs_G_sub_one_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_G_sub_one_le
#check @ReflectedFiber.Applications.StripThreshold.pow_sub_pow_le
#print axioms ReflectedFiber.Applications.StripThreshold.pow_sub_pow_le
#check @ReflectedFiber.Applications.StripThreshold.abs_tail_increment_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_tail_increment_le
#check @ReflectedFiber.Applications.StripThreshold.integral_cos_mul
#print axioms ReflectedFiber.Applications.StripThreshold.integral_cos_mul
#check @ReflectedFiber.Applications.StripThreshold.integral_abs_cos
#print axioms ReflectedFiber.Applications.StripThreshold.integral_abs_cos
#check @ReflectedFiber.Applications.StripThreshold.prof_ge
#print axioms ReflectedFiber.Applications.StripThreshold.prof_ge
#check @ReflectedFiber.Applications.StripThreshold.prof_le
#print axioms ReflectedFiber.Applications.StripThreshold.prof_le
#check @ReflectedFiber.Applications.StripThreshold.prof_035
#print axioms ReflectedFiber.Applications.StripThreshold.prof_035
#check @ReflectedFiber.Applications.StripThreshold.prof_045
#print axioms ReflectedFiber.Applications.StripThreshold.prof_045
#check @ReflectedFiber.Applications.StripThreshold.prof_sub_ge
#print axioms ReflectedFiber.Applications.StripThreshold.prof_sub_ge
#check @ReflectedFiber.Applications.StripThreshold.prof_sub_le
#print axioms ReflectedFiber.Applications.StripThreshold.prof_sub_le
#check @ReflectedFiber.Applications.StripThreshold.exists_crossing
#print axioms ReflectedFiber.Applications.StripThreshold.exists_crossing
#check @ReflectedFiber.Applications.StripThreshold.HStar
#print axioms ReflectedFiber.Applications.StripThreshold.HStar
#check @ReflectedFiber.Applications.StripThreshold.qOf_HStar
#print axioms ReflectedFiber.Applications.StripThreshold.qOf_HStar
#check @ReflectedFiber.Applications.StripThreshold.qOf_HStar_mem
#print axioms ReflectedFiber.Applications.StripThreshold.qOf_HStar_mem
#check @ReflectedFiber.Applications.StripThreshold.dStar_HStar
#print axioms ReflectedFiber.Applications.StripThreshold.dStar_HStar
#check @ReflectedFiber.Applications.StripThreshold.HStar_pos
#print axioms ReflectedFiber.Applications.StripThreshold.HStar_pos
#check @ReflectedFiber.Applications.StripThreshold.interval_H_eq
#print axioms ReflectedFiber.Applications.StripThreshold.interval_H_eq
#check @ReflectedFiber.Applications.StripThreshold.exists_transverse
#print axioms ReflectedFiber.Applications.StripThreshold.exists_transverse
-- StripThreshold/Grid.lean
#check @ReflectedFiber.Applications.StripThreshold.lip_nonneg
#print axioms ReflectedFiber.Applications.StripThreshold.lip_nonneg
#check @ReflectedFiber.Applications.StripThreshold.lip_continuous
#print axioms ReflectedFiber.Applications.StripThreshold.lip_continuous
#check @ReflectedFiber.Applications.StripThreshold.abs_integral_sub_const_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_integral_sub_const_le
#check @ReflectedFiber.Applications.StripThreshold.abs_shift_integral_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_shift_integral_le
#check @ReflectedFiber.Applications.StripThreshold.abs_midpoint_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_midpoint_le
#check @ReflectedFiber.Applications.StripThreshold.abs_grid_average_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_grid_average_le
#check @ReflectedFiber.Applications.StripThreshold.lipG
#print axioms ReflectedFiber.Applications.StripThreshold.lipG
#check @ReflectedFiber.Applications.StripThreshold.summable_lipG
#print axioms ReflectedFiber.Applications.StripThreshold.summable_lipG
#check @ReflectedFiber.Applications.StripThreshold.lipG_nonneg
#print axioms ReflectedFiber.Applications.StripThreshold.lipG_nonneg
#check @ReflectedFiber.Applications.StripThreshold.abs_G_sub_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_G_sub_le
#check @ReflectedFiber.Applications.StripThreshold.heatKernel_eq
#print axioms ReflectedFiber.Applications.StripThreshold.heatKernel_eq
#check @ReflectedFiber.Applications.StripThreshold.abs_heatKernel_sub_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_heatKernel_sub_le
#check @ReflectedFiber.Applications.StripThreshold.distance_eq
#print axioms ReflectedFiber.Applications.StripThreshold.distance_eq
#check @ReflectedFiber.Applications.StripThreshold.distance_zero
#print axioms ReflectedFiber.Applications.StripThreshold.distance_zero
#check @ReflectedFiber.Applications.StripThreshold.abs_gridTV_sub_distance_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_gridTV_sub_distance_le
#check @ReflectedFiber.Applications.StripThreshold.abs_distance_sub_zero_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_distance_sub_zero_le
#check @ReflectedFiber.Applications.StripThreshold.exists_near_endpoint
#print axioms ReflectedFiber.Applications.StripThreshold.exists_near_endpoint
#check @ReflectedFiber.Applications.StripThreshold.exists_worst_profile_error
#print axioms ReflectedFiber.Applications.StripThreshold.exists_worst_profile_error
-- StripThreshold/Time.lean
#check @ReflectedFiber.Applications.StripThreshold.worst
#print axioms ReflectedFiber.Applications.StripThreshold.worst
#check @ReflectedFiber.Applications.StripThreshold.stripTime
#print axioms ReflectedFiber.Applications.StripThreshold.stripTime
#check @ReflectedFiber.Applications.StripThreshold.stripTime_eq_tableTime
#print axioms ReflectedFiber.Applications.StripThreshold.stripTime_eq_tableTime
#check @ReflectedFiber.Applications.StripThreshold.rowTV_le_worst
#print axioms ReflectedFiber.Applications.StripThreshold.rowTV_le_worst
#check @ReflectedFiber.Applications.StripThreshold.worst_succ_le
#print axioms ReflectedFiber.Applications.StripThreshold.worst_succ_le
#check @ReflectedFiber.Applications.StripThreshold.worst_antitone
#print axioms ReflectedFiber.Applications.StripThreshold.worst_antitone
#check @ReflectedFiber.Applications.StripThreshold.stripTime_le
#print axioms ReflectedFiber.Applications.StripThreshold.stripTime_le
#check @ReflectedFiber.Applications.StripThreshold.lt_stripTime
#print axioms ReflectedFiber.Applications.StripThreshold.lt_stripTime
#check @ReflectedFiber.Applications.StripThreshold.speed_bounds
#print axioms ReflectedFiber.Applications.StripThreshold.speed_bounds
#check @ReflectedFiber.Applications.StripThreshold.abs_stripTime_sub_le
#print axioms ReflectedFiber.Applications.StripThreshold.abs_stripTime_sub_le
#check @ReflectedFiber.Applications.StripThreshold.le_of_paper_range
#print axioms ReflectedFiber.Applications.StripThreshold.le_of_paper_range
#check @ReflectedFiber.Applications.StripThreshold.exists_delta_small
#print axioms ReflectedFiber.Applications.StripThreshold.exists_delta_small
#check @ReflectedFiber.Applications.StripThreshold.exists_stripTime_error
#print axioms ReflectedFiber.Applications.StripThreshold.exists_stripTime_error
#check @ReflectedFiber.Applications.StripThreshold.HStar_div_speed
#print axioms ReflectedFiber.Applications.StripThreshold.HStar_div_speed
#check @ReflectedFiber.Applications.StripThreshold.exists_remainder
#print axioms ReflectedFiber.Applications.StripThreshold.exists_remainder
-- StripThreshold.lean
#check @ReflectedFiber.Applications.StripThreshold.H_eq
#print axioms ReflectedFiber.Applications.StripThreshold.H_eq
#check @ReflectedFiber.Applications.StripThreshold.H_spec
#print axioms ReflectedFiber.Applications.StripThreshold.H_spec
#check @ReflectedFiber.Applications.StripThreshold.one_le_of_range
#print axioms ReflectedFiber.Applications.StripThreshold.one_le_of_range
#check @ReflectedFiber.Applications.StripThreshold.range_le
#print axioms ReflectedFiber.Applications.StripThreshold.range_le
#check @ReflectedFiber.Applications.StripThreshold.uniform_remainder
#print axioms ReflectedFiber.Applications.StripThreshold.uniform_remainder
#check @ReflectedFiber.Applications.StripThreshold.rpow_shift_le
#print axioms ReflectedFiber.Applications.StripThreshold.rpow_shift_le
#check @ReflectedFiber.Applications.StripThreshold.mul_remainder_le
#print axioms ReflectedFiber.Applications.StripThreshold.mul_remainder_le
#check @ReflectedFiber.Applications.StripThreshold.second_term_tendsto
#print axioms ReflectedFiber.Applications.StripThreshold.second_term_tendsto
#check @ReflectedFiber.Applications.StripThreshold.second_term
#print axioms ReflectedFiber.Applications.StripThreshold.second_term
#check @ReflectedFiber.Applications.StripThreshold.row_one
#print axioms ReflectedFiber.Applications.StripThreshold.row_one
#check @ReflectedFiber.Applications.StripThreshold.floor_rpow_le
#print axioms ReflectedFiber.Applications.StripThreshold.floor_rpow_le
#check @ReflectedFiber.Applications.StripThreshold.floor_sqrt_le
#print axioms ReflectedFiber.Applications.StripThreshold.floor_sqrt_le
#check @ReflectedFiber.Applications.StripThreshold.row_sqrt
#print axioms ReflectedFiber.Applications.StripThreshold.row_sqrt
#check @ReflectedFiber.Applications.StripThreshold.floor_three_quarters_le
#print axioms ReflectedFiber.Applications.StripThreshold.floor_three_quarters_le
#check @ReflectedFiber.Applications.StripThreshold.row_three_quarters
#print axioms ReflectedFiber.Applications.StripThreshold.row_three_quarters
#check @ReflectedFiber.Applications.StripThreshold.error_exceeds_correction
#print axioms ReflectedFiber.Applications.StripThreshold.error_exceeds_correction
