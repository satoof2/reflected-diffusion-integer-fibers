import ReflectedFiber.Applications.SmallChecks

/-! Tests, types and axioms for `ReflectedFiber.Applications.SmallChecks`. -/

open ReflectedFiber.SmallChecks

-- The loop returns the value once its fuel exceeds it, and nothing before.
example : search 32 414 0 = some 413 :=
  search_eq_some_iff.2 ⟨by omega, crossing_values.2.2.2.2.2⟩

example : search 32 413 0 ≠ some 413 := fun h => lt_irrefl _ (search_eq_some_iff.1 h).1

-- Zero margins: the pair of zero margins occurs and has the zero table only.
example : ((![0, 0], ![0, 0, 0]) : MarginPair) ∈ groups 4 ∧
    columnRows (![0, 0], ![0, 0, 0]) = {![0, 0, 0]} := by
  refine ⟨mem_groups.2 (by simp [Fin.sum_univ_succ]), by decide +kernel⟩

-- Incompatible totals do not occur.
example : ((![1, 0], ![0, 0, 0]) : MarginPair) ∉ groups 4 := fun h => by
  simpa [Fin.sum_univ_succ] using (mem_groups.1 h).1

-- At `lam = 1` there is no retained vector, so the program returns before computing a width.
example : states 1 = ∅ := Finset.card_eq_zero.1 card_states_values.1

#check @search_eq_some_iff
#check @four_pow_mul_pow
#check @passed_iff
#check @firstCrossing_iff
#check @search_eq_mixTime
#check @firstCrossing_of_cert
#check @crossing_values
#check @mixTime_values
#check @mem_entries
#check @mem_groups
#check @card_groups_total
#check @card_groups_four
#check @firstRow_injOn
#check @card_firstRows
#check @firstRows_eq_columnRows
#check @isLeast_entry
#check @isGreatest_entry
#check @entry_range
#check @sup_range_eq_twoWidth
#check @card_signs
#check @signs_eq
#check @mem_grid
#check @mem_states
#check @card_states_eq
#check @isLeast_cell
#check @isGreatest_cell
#check @reachable_eq_states
#check @card_states_eq_gridCount
#check @card_states_values
#check @card_design_values
#check @cells_complete
#check @rawMoves_counts
#check @image_rawMoves
#check @count_rawMoves
#check @contrast_action
#check @check_crossing
#check @check_tables
#check @check_designs
#check @check_three_way
#check @relaxation_eq
#check @relaxation_values
#check @ratio_column
#check @contrast_coefficients

#print axioms search_eq_some_iff
#print axioms four_pow_mul_pow
#print axioms passed_iff
#print axioms firstCrossing_iff
#print axioms search_eq_mixTime
#print axioms firstCrossing_of_cert
#print axioms crossing_values
#print axioms mixTime_values
#print axioms mem_entries
#print axioms mem_groups
#print axioms card_groups_total
#print axioms card_groups_four
#print axioms firstRow_injOn
#print axioms card_firstRows
#print axioms firstRows_eq_columnRows
#print axioms isLeast_entry
#print axioms isGreatest_entry
#print axioms entry_range
#print axioms sup_range_eq_twoWidth
#print axioms card_signs
#print axioms signs_eq
#print axioms mem_grid
#print axioms mem_states
#print axioms card_states_eq
#print axioms isLeast_cell
#print axioms isGreatest_cell
#print axioms reachable_eq_states
#print axioms card_states_eq_gridCount
#print axioms card_states_values
#print axioms card_design_values
#print axioms cells_complete
#print axioms rawMoves_counts
#print axioms image_rawMoves
#print axioms count_rawMoves
#print axioms contrast_action
#print axioms check_crossing
#print axioms check_tables
#print axioms check_designs
#print axioms check_three_way
#print axioms relaxation_eq
#print axioms relaxation_values
#print axioms ratio_column
#print axioms contrast_coefficients
