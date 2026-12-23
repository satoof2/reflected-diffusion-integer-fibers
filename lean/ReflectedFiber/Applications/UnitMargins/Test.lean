import ReflectedFiber.Applications.UnitMargins

/-! Types and axioms of the results of UnitMargins, and checks of the concrete families. -/

open ReflectedFiber ReflectedFiber.UnitMargins ReflectedFiber.ThinMargins Filter Topology

/-! The margins of the families are those of the paper, with `L = n + 1`. -/

example (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (i : Fin k) : (square k hk).rowSum n i = n + 1 := one_mul _
example (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (i : Fin k) : (square k hk).colSum n i = n + 1 := one_mul _
example (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (i : Fin k) :
    (addUnit (square k hk)).rowSum n i.castSucc = n + 1 ∧
      (addUnit (square k hk)).rowSum n (Fin.last k) = 1 := by
  simp [addUnit, square, dilated]
example (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (j : Fin k) :
    (addUnit (square k hk)).colSum n j.castSucc = n + 1 ∧
      (addUnit (square k hk)).colSum n (Fin.last k) = 1 := by
  simp [addUnit, square, dilated]
example (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : (square k hk).family.scale n = n + 1 ∧
    (addUnit (square k hk)).family.scale n = n + 1 := ⟨rfl, rfl⟩
example (n : ℕ) : triangle.rowSum n 0 = n + 1 ∧ triangle.rowSum n 1 = 2 * (n + 1) ∧
    ∀ j, triangle.colSum n j = n + 1 := by simp [triangle, dilated]
example (n : ℕ) : (addUnit (addRoot triangle)).rowSum n =
    ![n + 1, 2 * (n + 1), (n + 1).sqrt, 1] := by
  funext i
  fin_cases i
  · exact one_mul _
  · rfl
  · rfl
  · rfl

/-- Every signed rectangle is proposed with the probability of the paper,
`p = 1 / (k² (k + 1)²)`. -/
example (k : ℕ) (hk : 2 ≤ k) : (addUnit (square k hk)).moveData.prob =
    1 / ((k : ℝ) ^ 2 * (k + 1) ^ 2) := by
  refine (tableMoveData_prob _ _ _ _).trans ?_
  push_cast
  ring_nf

/-- Agreement with the kernel computations of FiniteCells. -/
example : unitSpeed 2 2 = 13 / 81 ∧ unitSpeed 2 3 = 17 / 156 ∧ unitSpeed 3 3 = 23 / 304 ∧
    unitSpeed 3 4 = 29 / 500 := by norm_num [unitSpeed]

/-! The ratios apply to the concrete triangle at accuracy `1 / 4`. -/

example : Tendsto (fun n => ((addUnit triangle).family.mixTime n (1 / 4) : ℝ) /
    triangle.family.mixTime n (1 / 4)) atTop (𝓝 (78 / 17)) :=
  triangle_mixTime_ratio triangle (by norm_num) (by norm_num)
example : Tendsto (fun n => ((addUnit (addRoot triangle)).family.mixTime n (1 / 4) : ℝ) /
    triangle.family.mixTime n (1 / 4)) atTop (𝓝 (250 / 29)) :=
  triangleRoot_mixTime_ratio triangle (by norm_num) (by norm_num)

#check mem_thinY_iff_label
#print axioms mem_thinY_iff_label
#check card_thinY
#print axioms card_thinY
#check sum_moves
#print axioms sum_moves
#check source_eq
#print axioms source_eq
#check graphOp_eq
#print axioms graphOp_eq
#check graph_equation
#print axioms graph_equation
#check cellCost_pot
#print axioms cellCost_pot
#check unitSpeed_eq
#print axioms unitSpeed_eq
#check unitSpeed_correction
#print axioms unitSpeed_correction
#check isLeast_unit
#print axioms isLeast_unit
#check effective_unit
#print axioms effective_unit
#check effective_square
#print axioms effective_square
#check effective_squareUnit
#print axioms effective_squareUnit
#check blockIso_mem
#print axioms blockIso_mem
#check mixTime_ratio
#print axioms mixTime_ratio
#check relaxTime_ratio
#print axioms relaxTime_ratio
#check addUnit_mixTime_ratio
#print axioms addUnit_mixTime_ratio
#check addUnit_relaxTime_ratio
#print axioms addUnit_relaxTime_ratio
#check addRoot_mixTime_ratio
#print axioms addRoot_mixTime_ratio
#check addRoot_relaxTime_ratio
#print axioms addRoot_relaxTime_ratio
#check square_mixTime_ratio
#print axioms square_mixTime_ratio
#check square_relaxTime_ratio
#print axioms square_relaxTime_ratio
#check three_mixTime_ratio
#print axioms three_mixTime_ratio
#check three_relaxTime_ratio
#print axioms three_relaxTime_ratio
#check triangle_speeds
#print axioms triangle_speeds
#check triangle_mixTime_ratio
#print axioms triangle_mixTime_ratio
#check triangle_relaxTime_ratio
#print axioms triangle_relaxTime_ratio
#check triangleRoot_mixTime_ratio
#print axioms triangleRoot_mixTime_ratio
#check triangleRoot_relaxTime_ratio
#print axioms triangleRoot_relaxTime_ratio
