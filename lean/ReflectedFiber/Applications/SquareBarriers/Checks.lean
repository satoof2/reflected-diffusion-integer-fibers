module
import ReflectedFiber.Applications.SquareBarriers
import ReflectedFiber.Applications.SquareReflection.Stationary
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Types and axioms of the public statements of SquareBarriers, and small tests of the definitions. -/

open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection ReflectedFiber.SquareBarriers
open Reflection Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

#check @ReflectedFiber.SquareBarriers.largest
#print axioms ReflectedFiber.SquareBarriers.largest
#check @ReflectedFiber.SquareBarriers.massSize
#print axioms ReflectedFiber.SquareBarriers.massSize
#check @ReflectedFiber.SquareBarriers.curve
#print axioms ReflectedFiber.SquareBarriers.curve
#check @ReflectedFiber.SquareBarriers.BelowCurves
#print axioms ReflectedFiber.SquareBarriers.BelowCurves
#check @ReflectedFiber.SquareBarriers.LateSmall
#print axioms ReflectedFiber.SquareBarriers.LateSmall
#check @ReflectedFiber.SquareBarriers.simultaneous_comparison
#print axioms ReflectedFiber.SquareBarriers.simultaneous_comparison
#check @ReflectedFiber.SquareBarriers.vanish
#print axioms ReflectedFiber.SquareBarriers.vanish
#check @ReflectedFiber.SquareBarriers.small_cells
#print axioms ReflectedFiber.SquareBarriers.small_cells
#check @ReflectedFiber.SquareBarriers.small_law
#print axioms ReflectedFiber.SquareBarriers.small_law
#check @ReflectedFiber.SquareBarriers.exists_barriers
#print axioms ReflectedFiber.SquareBarriers.exists_barriers
#check @ReflectedFiber.SquareBarriers.failure_eq
#print axioms ReflectedFiber.SquareBarriers.failure_eq
#check @ReflectedFiber.SquareBarriers.cellRate_of_rowForce
#print axioms ReflectedFiber.SquareBarriers.cellRate_of_rowForce
#check @ReflectedFiber.SquareBarriers.globalRate_of_tableForce
#print axioms ReflectedFiber.SquareBarriers.globalRate_of_tableForce
#check @ReflectedFiber.SquareBarriers.measurable_belowCurves
#print axioms ReflectedFiber.SquareBarriers.measurable_belowCurves
#check @ReflectedFiber.SquareBarriers.measurable_lateSmall
#print axioms ReflectedFiber.SquareBarriers.measurable_lateSmall
#check @ReflectedFiber.SquareBarriers.measurable_exceeds
#print axioms ReflectedFiber.SquareBarriers.measurable_exceeds
#check @ReflectedFiber.SquareBarriers.Increment.increment
#print axioms ReflectedFiber.SquareBarriers.Increment.increment
#check @ReflectedFiber.SquareBarriers.Contact.comparison
#print axioms ReflectedFiber.SquareBarriers.Contact.comparison
#check @ReflectedFiber.SquareBarriers.Slide.slide_of_cost
#print axioms ReflectedFiber.SquareBarriers.Slide.slide_of_cost
#check @ReflectedFiber.SquareBarriers.Restart.restart
#print axioms ReflectedFiber.SquareBarriers.Restart.restart
#check @ReflectedFiber.SquareBarriers.Restart.restart_of_cost
#print axioms ReflectedFiber.SquareBarriers.Restart.restart_of_cost
#check @ReflectedFiber.SquareBarriers.Small.half_lt
#print axioms ReflectedFiber.SquareBarriers.Small.half_lt
#check @ReflectedFiber.SquareBarriers.Small.late_bound
#print axioms ReflectedFiber.SquareBarriers.Small.late_bound

/-- The curve starts above one and ends at the shift. -/
example (δ : ℝ) : ReflectedFiber.SquareBarriers.curve δ 0 = 1 + δ ∧
    ReflectedFiber.SquareBarriers.curve δ (1 / 2) = δ := by
  norm_num [ReflectedFiber.SquareBarriers.curve]

/-- The critical time `k/2` is not one of the late times of `prop:small`. -/
example {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε) :
    (k : ℝ) / 2 ∉ Icc ((1 / 2 + ε) * k) (2 * (k : ℝ)) := by
  have : 0 < ε * k := by positivity
  rintro ⟨h, -⟩
  linarith

/-- For `ε < 1` the late times are a nonempty interval. -/
example (k : ℕ) {ε : ℝ} (he : ε < 1) : (2 * k : ℝ) ∈ Icc ((1 / 2 + ε) * k) (2 * (k : ℝ)) :=
  ⟨by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], le_rfl⟩

/-- `prop:vanish` with the heat kernels of the unit bodies constructed. -/
example : ∃ K : (k : ℕ) → HeatKernel k, (∀ k, 2 ≤ k → NeumannSpec k 1 (K k)) ∧
    ∀ η : ℝ, 0 < η → Tendsto (fun k : ℕ => ⨆ x ∈ relativeBody k 1,
      affineHeatLaw (K k) 1 (1 / (2 * k)) x {y | ∃ p, η < y p}) atTop (𝓝 0) := by
  have h (k : ℕ) : ∃ P : HeatKernel k, 2 ≤ k → NeumannSpec k 1 P := by
    by_cases hk : 2 ≤ k
    · obtain ⟨P, hP⟩ := exists_neumannSpec (k := k) (by omega) one_pos
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ => 0, fun h => (hk h).elim⟩
  choose K hK using h
  exact ⟨K, hK, fun η hη => vanish hK hη⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for i in List.range env.header.moduleNames.size do
    let m := env.header.moduleNames[i]!
    unless (`ReflectedFiber.Applications.SquareBarriers).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      n := Nat.succ n
      for a in ← collectAxioms c do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{c} depends on {a}"
  logInfo m!"checked {n} declarations of SquareBarriers"
