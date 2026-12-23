import ReflectedFiber.Applications.TwoModes

/-! Checks for TwoModes: the statements of `paper/spectra.tex` without auxiliary definitions,
sample values, and the axioms. -/

open Filter Set Topology ReflectedFiber.Test ReflectedFiber.Prescribed

namespace ReflectedFiber.Applications.TwoModes.Check

open ReflectedFiber.Applications.Interval

-- The states are `0, …, n` with `n = 2 r + 2`, and the start is one site right of the center `r + 1`.
example (r : ℕ) : segFamily.card (2 * r + 1) = (2 * r + 2) + 1 := card_seg _
example (r : ℕ) : segFamily.scale (2 * r + 1) = 2 * r + 2 := rfl
example (r : ℕ) : idx (st (2 * r + 1) (r + 2) (by omega)) = ((2 * r + 2) / 2 + 1 : ℕ) := by
  rw [idx_st]; congr 1; omega

-- The two eigenvalues, with `n + 1 = k + 2`.
example (k : ℕ) : rate k 1 = Real.cos (Real.pi / (2 * (k + 2))) ^ 2 := by simp [rate_eq]
example (k : ℕ) : rate k 2 = Real.cos (Real.pi / (k + 2)) ^ 2 := by
  rw [rate_eq]; congr 2; push_cast; field_simp

-- The accuracies `n⁻¹`, `n ^ (-4 / 3)` and `n⁻²`.
example : coefficient 1 = 1 / Real.pi ^ 2 := by
  rw [coefficient_of_le (by norm_num), beta]; field_simp
example : coefficient (4 / 3) = 4 / (3 * Real.pi ^ 2) := coefficient_four_thirds.2.2
example : coefficient 2 = 4 / Real.pi ^ 2 := by
  rw [coefficient_of_ge (by norm_num), beta]; field_simp; norm_num

-- At `p = 4 / 3` the ratio still tends to one, at `p = 2` it tends to two.
example : Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level (4 / 3) k) : ℝ) /
    ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body heat mid (level (4 / 3) k)))
    atTop (𝓝 1) := (tendsto_ratio_one_iff (by norm_num)).2 le_rfl
example : Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level 2 k) : ℝ) /
    ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body heat mid (level 2 k)))
    atTop (𝓝 2) := by
  have h := tendsto_ratio (p := 2) two_pos
  norm_num at h
  exact h

#check @tendsto_mixTimeFrom_even
#check @tendsto_mixTimeFrom_start
#check @tendsto_mixTimeFrom_mid
#check @tendsto_mixTimeFrom_mid_of
#check @tendsto_ratio
#check @tendsto_ratio_one_iff
#check @coefficient_four_thirds
#check @lt_coefficient_iff
#check @two_modes_le_tv
#check @tv_start_le
#check @mixTimeFrom_start_le
#check @le_mixTimeFrom_start_second
#check @wave_one_start_even
#check @wave_one_center_even
#check @heat_mid
#check @le_tv_mid
#check @exists_mixTimeFrom_mid_bounds
#print axioms cos_le_exp
#print axioms rate_eq
#print axioms rate_le
#print axioms abs_wave_one_start_le
#print axioms le_abs_wave_two_start
#print axioms two_modes_le_tv
#print axioms tv_le_sum
#print axioms tv_start_le
#print axioms mixTimeFrom_start_le
#print axioms le_mixTimeFrom_start_second
#print axioms wave_one_start_even
#print axioms wave_one_center_even
#print axioms tendsto_rhoTwo
#print axioms heat_mid
#print axioms eq_heat
#print axioms mixTimeFrom_eq_heat
#print axioms coefficient_of_le
#print axioms coefficient_of_ge
#print axioms coefficient_four_thirds
#print axioms lt_coefficient_iff
#print axioms tendsto_mixTimeFrom_start
#print axioms tendsto_mixTimeFrom_even
#print axioms le_tv_mid
#print axioms exists_mixTimeFrom_mid_bounds
#print axioms tendsto_mixTimeFrom_mid_of
#print axioms tendsto_mixTimeFrom_mid
#print axioms tendsto_ratio_of
#print axioms exists_data
#print axioms tendsto_ratio
#print axioms tendsto_ratio_one_iff

end ReflectedFiber.Applications.TwoModes.Check
