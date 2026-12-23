module
import ReflectedFiber.Applications.SquareForces
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Types and axioms of the public statements of SquareForces, and small tests of the definitions. -/

open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection ReflectedFiber.SquareForces
open Reflection Filter MeasureTheory
open scoped Topology ENNReal NNReal

-- `prop:A`, `prop:B`
#check @RowForce
#print axioms RowForce
#check @TableForce
#print axioms TableForce
#check @row_reflection
#print axioms row_reflection
#check @table_reflection
#print axioms table_reflection
#check @forces_of_neumann
#print axioms forces_of_neumann
#check @exists_forces
#print axioms exists_forces
#check @highProb_iff_tendsto_iSup
#print axioms highProb_iff_tendsto_iSup
#check @RowRate.rowRate
#print axioms RowRate.rowRate
#check @Average.average
#print axioms Average.average
-- `lem:grid`, `lem:overlap`
#check @exists_gridGain
#print axioms exists_gridGain
#check @Overlap.grid_overlap
#print axioms Overlap.grid_overlap
#check @Overlap.bad_weight
#print axioms Overlap.bad_weight
-- `lem:global`
#check @Global.global_grid
#print axioms Global.global_grid
-- `lem:copy`
#check @Copy.copy_tail
#print axioms Copy.copy_tail
#check @Copy.allCopiesClose
#print axioms Copy.allCopiesClose
-- `lem:matching`, `lem:med`
#check @Matching.matching_brownian
#print axioms Matching.matching_brownian
#check @Median.medianMeanError
#print axioms Median.medianMeanError
-- `lem:dyad`, `lem:one`, `lem:cost`
#check @Dyadic.exists_threshold_for_row
#print axioms Dyadic.exists_threshold_for_row
#check @Row.oneRowLower
#print axioms Row.oneRowLower
#check @Row.endpointLower
#print axioms Row.endpointLower
#check @Cost.cost_at
#print axioms Cost.cost_at

/-- The starting points are not empty: the constant table lies in every body. -/
example (k : ℕ) (hk : 2 ≤ k) : Nonempty (BodyStart k) := by
  refine ⟨⟨WithLp.toLp 2 fun _ => 1, hk, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩⟩ <;> simp [rowSum, colSum]

/-- An entry filling half of its row forces a rate at least `2 - η`, as in the manuscript. -/
example {k : ℕ} {lam η : ℝ} {Y L : ℝ → E k} (h : RowForce (1/2) lam η Y L) {u t : ℝ}
    (hu : 0 ≤ u) (ht : t ≤ 3) (hl : lam ≤ t - u) (i j : Fin k)
    (hy : ∀ s ∈ Set.Icc u t, k * (1/2) ≤ Y (k * s) (i,j)) :
    2 - η ≤ min (rowSum (L (k * t)) i / k - rowSum (L (k * u)) i / k)
      (colSum (L (k * t)) j / k - colSum (L (k * u)) j / k) / (k * (t - u)) := by
  have := h u t hu ht hl i j hy
  norm_num at this ⊢
  linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for i in List.range env.header.moduleNames.size do
    let m := env.header.moduleNames[i]!
    unless (`ReflectedFiber.Applications.SquareForces).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      n := Nat.succ n
      for a in ← collectAxioms c do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{c} depends on {a}"
  logInfo m!"checked {n} declarations of SquareForces"
