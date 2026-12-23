import ReflectedFiber.Applications.CellTime

/-! Types and axioms of the results of CellTime, and two independent checks. -/

open ReflectedFiber ReflectedFiber.CellTime ReflectedFiber.UnitMargins ReflectedFiber.ThinMargins
open ReflectedFiber.Applications Filter Topology

/-- The certificate of FiniteCells gives the speed of the second family without UnitMargins. -/
example : IsEffective rootUnit.tailScalingLimit rootUnit.tailBoundedLabels
    ((23 / 304 : ℝ) • ContinuousLinearMap.id ℝ rootUnit.tailScalingLimit.V) :=
  effective_of_hasSpeed (M := 3) (N := 3) (b := 1) rootUnit
    (fun i hi => by obtain rfl : i = Fin.last 3 := Fin.ext (by have := i.2; simp; omega)
                    rfl)
    (fun i hi => by obtain rfl : i = Fin.last 3 := Fin.ext (by have := i.2; simp; omega)
                    rfl)
    FiniteCells.Test.speed_3_3_1

/-- The margin `⌊√L⌋` diverges in the second family. -/
example : Tendsto (fun k => rootUnit.rowSum k 2) atTop atTop := rootUnit.row_div 2 (by decide)

/-- The unit clock at accuracy `1 / 4`. -/
example : Tendsto (fun k => (twoUnits.family.mixTime k (1 / 4) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
    (𝓝 (2584 * BoxHeat.H (1 / 4) / 33)) := twoUnits_mixTime (by norm_num) (by norm_num)

#check @effective_of_hasSpeed
#check @labels_iff
#check @mixTime_equiv
#check @square_two_mixTime
#check @freeCell_speed
#check @CellTime.tendsto_mixTime
#check twoUnits_margins
#check rootUnit_margins
#check proposal_prob
#check card_twoUnits
#check card_rootUnit
#check effective_twoUnits
#check effective_rootUnit
#check freeCell_intervals
#check @twoUnits_mixTime
#check @rootUnit_mixTime
#check @limits_lt
#check @BoxHeat.H_spec
#print axioms effective_of_hasSpeed
#print axioms labels_iff
#print axioms CellTime.card_thinY
#print axioms mixTime_equiv
#print axioms square_two_mixTime
#print axioms square_two_tendsto
#print axioms freeCell_image
#print axioms freeCell_speed
#print axioms CellTime.tendsto_mixTime
#print axioms twoUnits_margins
#print axioms rootUnit_margins
#print axioms proposal_prob
#print axioms card_twoUnits
#print axioms card_rootUnit
#print axioms effective_twoUnits
#print axioms effective_rootUnit
#print axioms freeCell_intervals
#print axioms twoUnits_mixTime
#print axioms rootUnit_mixTime
#print axioms limits_lt
#print axioms BoxHeat.H_spec
