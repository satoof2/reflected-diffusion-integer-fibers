import ReflectedFiber.Applications.DiagonalLimit

open ReflectedFiber.DiagonalLimit

#check scale
#check mixingTime
#check squareStart
#check addedMargins
#check addedDiagonal
#check numerator_lower
#check denominator_tendsto
#check mixingTime_liminf
#check square_mixingTime_liminf
#check square_tv_tendsto_one
#check square_mixingTimeFrom_div_cube
#check square_mixingTime_div_cube
#check added_mixingTime_liminf

#print axioms scale
#print axioms mixingTime
#print axioms squareStart
#print axioms addedMargins
#print axioms addedDiagonal
#print axioms numerator_lower
#print axioms denominator_tendsto
#print axioms mixingTime_liminf
#print axioms square_mixingTime_liminf
#print axioms square_tv_tendsto_one
#print axioms square_mixingTimeFrom_div_cube
#print axioms square_mixingTime_div_cube
#print axioms added_mixingTime_liminf

-- The extra margins in the model are precisely the floors in Chapter 18.
example (k : ℕ) (i : Fin (k + k)) (hi : k ≤ i.val) :
    addedMargins k i = ⌊Real.sqrt (k : ℝ)⌋₊ := by
  simp [addedMargins, Nat.not_lt.mpr hi]
