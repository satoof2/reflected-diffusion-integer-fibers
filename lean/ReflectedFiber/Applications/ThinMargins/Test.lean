import ReflectedFiber.Applications.ThinMargins
open Filter Topology ReflectedFiber.ThinMargins

-- Predecessor's 7 theorems (preserved unchanged)
#check scalar
#print axioms scalar
#check freeSpeed
#print axioms freeSpeed
#check completion
#print axioms completion
#check jointLabels
#print axioms jointLabels
#check cellDiverges
#print axioms cellDiverges
#check loopFormula
#print axioms loopFormula
#check rectangleFrame
#print axioms rectangleFrame

-- Concrete table MoveData, limiting body, tangent space, and bounded labels
#check tableMoveData_s
#print axioms tableMoveData_s
#check tableMoveData_prob
#print axioms tableMoveData_prob
#check ThinMarginData.tendsto_hausdorffEDist_limitBody
#print axioms ThinMarginData.tendsto_hausdorffEDist_limitBody
#check ThinMarginData.scalingLimit_V_eq
#print axioms ThinMarginData.scalingLimit_V_eq
#check ThinMarginData.eventually_image_restr_eq_thinY
#print axioms ThinMarginData.eventually_image_restr_eq_thinY

-- Cell minimum permutation invariance, equivariant minimization, isotropy, and all-diverging speed
#check ThinMarginData.cellValues_permBlockLI
#print axioms ThinMarginData.cellValues_permBlockLI
#check ThinMarginData.effective_perm_invariant
#print axioms ThinMarginData.effective_perm_invariant
#check ThinMarginData.exists_minimizer_covector_self
#print axioms ThinMarginData.exists_minimizer_covector_self
#check tableMoves_frame_sum
#print axioms tableMoves_frame_sum
#check effective_isotropic
#print axioms effective_isotropic
#check exists_effective_isotropic
#print axioms exists_effective_isotropic
#check effective_allDiverging_speed
#print axioms effective_allDiverging_speed
#check ThinMarginData.effective_perm_invariant_inner
#print axioms ThinMarginData.effective_perm_invariant_inner
#check ThinMarginData.tailScalingLimit_V_eq
#print axioms ThinMarginData.tailScalingLimit_V_eq
#check tableMoves_sum_sq
#print axioms tableMoves_sum_sq
#check inner_projection_unitCell
#print axioms inner_projection_unitCell
#check effective_coordinates
#print axioms effective_coordinates
#check effective_two_by_two
#print axioms effective_two_by_two

/-- Unequal limiting margins `(3,1)`, `(2,2)`, one sublinearly diverging and one bounded margin on
each side: the hypotheses are satisfiable with all three width classes present. -/
example : Nonempty (ThinMarginData 2 3 4 2 3 4) := by
  have hs : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hq : Tendsto (fun k : ℕ => (k + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero)).comp hs
  have hne (k : ℕ) : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    hinv.congr fun k => by field_simp [hne k]
  have h2 : Tendsto (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have hc (a : ℝ) : Tendsto (fun k : ℕ => a * ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 a) :=
    tendsto_const_nhds.congr fun k => by field_simp [hne k]
  have hmul (a : ℕ) (ha : 0 < a) : Tendsto (fun k : ℕ => a * (k + 1) ^ 2) atTop atTop :=
    hq.const_mul_atTop' ha
  exact ⟨{
    hr := le_rfl, hrM := by norm_num, hMR := by norm_num
    hs := le_rfl, hsN := by norm_num, hNS := by norm_num
    scale := fun k => (k + 1) ^ 2
    scale_pos := fun k => by positivity
    tendsto_scale := hq
    rowSum := fun k => ![3 * (k + 1) ^ 2, 1 * (k + 1) ^ 2, k + 1, 1]
    colSum := fun k => ![2 * (k + 1) ^ 2, 2 * (k + 1) ^ 2, k + 1, 1]
    total_eq := fun k => by simp [Fin.sum_univ_four]; ring
    α := ![3, 1], β := ![2, 2]
    α_pos := fun i => by fin_cases i <;> simp
    β_pos := fun j => by fin_cases j <;> simp
    row_lim := fun i => by
      fin_cases i
      · simpa using hc 3
      · simpa using hc 1
      · simpa using h1
      · simpa using h2
    col_lim := fun j => by
      fin_cases j
      · simpa using hc 2
      · simpa using hc 2
      · simpa using h1
      · simpa using h2
    row_div := fun i hi => by
      fin_cases i
      · exact hmul 3 (by norm_num)
      · exact hmul 1 (by norm_num)
      · exact hs
      · simp at hi
    col_div := fun j hj => by
      fin_cases j
      · exact hmul 2 (by norm_num)
      · exact hmul 2 (by norm_num)
      · exact hs
      · simp at hj
    rowBound := fun _ => 1, colBound := fun _ => 1
    row_fixed := fun i hi k => by fin_cases i <;> simp at hi ⊢
    col_fixed := fun j hj k => by fin_cases j <;> simp at hj ⊢ }⟩
