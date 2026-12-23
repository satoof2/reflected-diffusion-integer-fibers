import ReflectedFiber.Applications.HigherMargins

open FiberMix ReflectedFiber.HigherMargins Module

-- Dimensions table in families.tex L155-161: 1, 4, 8, 12, 27
example :
    finrank ℝ (lineKer (Fin 2) (Fin 2) (Fin 2) ℝ) = 1 ∧
    finrank ℝ (lineKer (Fin 2) (Fin 3) (Fin 3) ℝ) = 4 ∧
    finrank ℝ (lineKer (Fin 3) (Fin 3) (Fin 3) ℝ) = 8 ∧
    finrank ℝ (lineKer (Fin 3) (Fin 3) (Fin 4) ℝ) = 12 ∧
    finrank ℝ (lineKer (Fin 4) (Fin 4) (Fin 4) ℝ) = 27 := by
  simp [finrank_lineKer]

-- Distinction between ∅ ∈ ℋ (total fixed -> bounded) and ℋ = ∅ (unbounded)
example (b₀ : Row (fun _ : Fin 2 => Fin 2) {(∅ : Finset (Fin 2))} → ℤ) :
    BoundedRealSlice (hierMatrixZ (fun _ : Fin 2 => Fin 2) {(∅ : Finset (Fin 2))}) b₀ :=
  bounded_realSlice_hier (fun _ : Fin 2 => Fin 2) (Finset.singleton_nonempty _) b₀

example (b₀ : Row (fun _ : Fin 2 => Fin 2) (∅ : Finset (Finset (Fin 2))) → ℤ) :
    ¬ BoundedRealSlice (hierMatrixZ (fun _ : Fin 2 => Fin 2) (∅ : Finset (Finset (Fin 2)))) b₀ :=
  not_bounded_realSlice_of_empty (fun _ : Fin 2 => Fin 2) b₀

#check oneWayEndpoints
#print axioms oneWayEndpoints
#check oneWay
#print axioms oneWay
#check threeWayEndpoints
#print axioms threeWayEndpoints
#check threeWay
#print axioms threeWay
#check rareLabelsThreeWay
#print axioms rareLabelsThreeWay
#check exchangeWalk_uniform_and_count_independent
#print axioms exchangeWalk_uniform_and_count_independent
#check labeled_assignment_not_uniform_on_tables
#print axioms labeled_assignment_not_uniform_on_tables
#check oneWaySwap_disturbs_twoWayMargins
#print axioms oneWaySwap_disturbs_twoWayMargins
#check twoByTwoByTwo_connected
#print axioms twoByTwoByTwo_connected
#check twoByTwoByTwo_lineSums
#print axioms twoByTwoByTwo_lineSums
#check lineSumsMix
#print axioms lineSumsMix
#check lineSumsDilation
#print axioms lineSumsDilation
#check lineSumsLayerDP
#print axioms lineSumsLayerDP
#check hierMix
#print axioms hierMix
#check hierDilation
#print axioms hierDilation
