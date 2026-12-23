module
import ReflectedFiber.Applications.SquareMixing
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Types and axioms of the public statements of SquareMixing, and small tests of the definitions. -/

open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection ReflectedFiber.SquareMixing
open Filter MeasureTheory Set Asymptotics
open scoped Topology NNReal

#check @ReflectedFiber.SquareMixing.heatTV_eq_affine
#print axioms ReflectedFiber.SquareMixing.heatTV_eq_affine
#check @ReflectedFiber.SquareMixing.permutation_start
#print axioms ReflectedFiber.SquareMixing.permutation_start
#check @ReflectedFiber.SquareMixing.square
#print axioms ReflectedFiber.SquareMixing.square
#check @ReflectedFiber.SquareMixing.ratios
#print axioms ReflectedFiber.SquareMixing.ratios
#check @ReflectedFiber.SquareMixing.windows
#print axioms ReflectedFiber.SquareMixing.windows
#check @ReflectedFiber.SquareMixing.windows_sharp
#print axioms ReflectedFiber.SquareMixing.windows_sharp
#check @ReflectedFiber.SquareMixing.worstTV
#print axioms ReflectedFiber.SquareMixing.worstTV
#check @ReflectedFiber.SquareMixing.worstTV_eq_iSup
#print axioms ReflectedFiber.SquareMixing.worstTV_eq_iSup
#check @ReflectedFiber.SquareMixing.worstTV_le_iff
#print axioms ReflectedFiber.SquareMixing.worstTV_le_iff
#check @ReflectedFiber.SquareMixing.hit_worstTV_eq_iSup
#print axioms ReflectedFiber.SquareMixing.hit_worstTV_eq_iSup
#check @ReflectedFiber.SquareMixing.worstTV_hitSet_nonempty
#print axioms ReflectedFiber.SquareMixing.worstTV_hitSet_nonempty
#check @ReflectedFiber.SquareMixing.Fσ_hit_pos
#print axioms ReflectedFiber.SquareMixing.Fσ_hit_pos
#check @ReflectedFiber.SquareMixing.Fσ_zero
#print axioms ReflectedFiber.SquareMixing.Fσ_zero
#check @ReflectedFiber.SquareMixing.heatTV_tendsto_at_zero
#print axioms ReflectedFiber.SquareMixing.heatTV_tendsto_at_zero
#check @ReflectedFiber.SquareMixing.Fσ_eq_of_neumannSpec
#print axioms ReflectedFiber.SquareMixing.Fσ_eq_of_neumannSpec
#check @ReflectedFiber.SquareMixing.unitHeatKernel_spec
#print axioms ReflectedFiber.SquareMixing.unitHeatKernel_spec
#check @ReflectedFiber.SquareMixing.smoothing
#print axioms ReflectedFiber.SquareMixing.smoothing
#check @ReflectedFiber.SquareMixing.Smoothing.coupling_bound
#print axioms ReflectedFiber.SquareMixing.Smoothing.coupling_bound
#check @ReflectedFiber.SquareMixing.Smoothing.log_test
#print axioms ReflectedFiber.SquareMixing.Smoothing.log_test
#check @ReflectedFiber.SquareMixing.Smoothing.kl_of_tests
#print axioms ReflectedFiber.SquareMixing.Smoothing.kl_of_tests
#check @ReflectedFiber.SquareMixing.Upper.late_small
#print axioms ReflectedFiber.SquareMixing.Upper.late_small
#check @ReflectedFiber.SquareMixing.Upper.gap_log
#print axioms ReflectedFiber.SquareMixing.Upper.gap_log
#check @ReflectedFiber.SquareMixing.Upper.first
#print axioms ReflectedFiber.SquareMixing.Upper.first
#check @ReflectedFiber.SquareMixing.Upper.change_reference
#print axioms ReflectedFiber.SquareMixing.Upper.change_reference
#check @ReflectedFiber.SquareMixing.Upper.second
#print axioms ReflectedFiber.SquareMixing.Upper.second
#check @ReflectedFiber.SquareMixing.Upper.third
#print axioms ReflectedFiber.SquareMixing.Upper.third
#check @ReflectedFiber.SquareMixing.Upper.three_intervals
#print axioms ReflectedFiber.SquareMixing.Upper.three_intervals
#check @ReflectedFiber.SquareMixing.Upper.decay
#print axioms ReflectedFiber.SquareMixing.Upper.decay
#check @ReflectedFiber.SquareMixing.Upper.event_decay
#print axioms ReflectedFiber.SquareMixing.Upper.event_decay
#check @ReflectedFiber.SquareMixing.Upper.dilated
#print axioms ReflectedFiber.SquareMixing.Upper.dilated
#check @ReflectedFiber.SquareMixing.upper
#print axioms ReflectedFiber.SquareMixing.upper
#check @ReflectedFiber.SquareMixing.main
#print axioms ReflectedFiber.SquareMixing.main
#check @ReflectedFiber.SquareMixing.ratio
#print axioms ReflectedFiber.SquareMixing.ratio
#check @ReflectedFiber.SquareMixing.PointWindowBound
#print axioms ReflectedFiber.SquareMixing.PointWindowBound
#check @ReflectedFiber.SquareMixing.salez_interval
#print axioms ReflectedFiber.SquareMixing.salez_interval
#check @ReflectedFiber.SquareMixing.Salez.chain
#print axioms ReflectedFiber.SquareMixing.Salez.chain
#check @ReflectedFiber.SquareMixing.Salez.gradientBound
#print axioms ReflectedFiber.SquareMixing.Salez.gradientBound
#check @ReflectedFiber.SquareMixing.Salez.pointWindowBound_of_stationaryNormalLaw
#print axioms ReflectedFiber.SquareMixing.Salez.pointWindowBound_of_stationaryNormalLaw
#check @ReflectedFiber.SquareMixing.window_point
#print axioms ReflectedFiber.SquareMixing.window_point
#check @ReflectedFiber.SquareMixing.maxWindow_le
#print axioms ReflectedFiber.SquareMixing.maxWindow_le
#check @ReflectedFiber.SquareMixing.worst_hit_eventually
#print axioms ReflectedFiber.SquareMixing.worst_hit_eventually
#check @ReflectedFiber.SquareMixing.window_of_gap
#print axioms ReflectedFiber.SquareMixing.window_of_gap
#check @ReflectedFiber.SquareReflection.gap_bounds_unconditional
#print axioms ReflectedFiber.SquareReflection.gap_bounds_unconditional
#check @ReflectedFiber.SquareReflection.early
#print axioms ReflectedFiber.SquareReflection.early
#check @ReflectedFiber.SquareReflection.Harnack.of_stationaryNormalLaw
#print axioms ReflectedFiber.SquareReflection.Harnack.of_stationaryNormalLaw
#check @ReflectedFiber.SquareBridge.transport
#print axioms ReflectedFiber.SquareBridge.transport
#check @ReflectedFiber.SquareBarriers.small_law
#print axioms ReflectedFiber.SquareBarriers.small_law

/-- `th:square`, `co:ratio` and `co:window` with the kernels constructed: no hypothesis is left. -/
example : ∃ K : (k : ℕ) → HeatKernel k, (∀ k ≥ 2, NeumannSpec k 1 (K k)) ∧
    (∀ α ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun k : ℕ => (k : ℝ) * hit (identityTV (K k)) α) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * hit (worstTV (K k)) α) atTop (𝓝 (1 / 2))) ∧
    ∀ a ∈ Ioo (0 : ℝ) (1 / 2),
      (fun k : ℕ => max (hit (worstTV (K k)) a - hit (worstTV (K k)) (1 - a))
        (hit (identityTV (K k)) a - hit (identityTV (K k)) (1 - a))) =O[atTop]
        fun k : ℕ => √(Real.log k) / (k : ℝ) ^ (3 / 2 : ℝ) :=
  ⟨unitHeatKernel, unitHeatKernel_spec, (square unitHeatKernel_spec).1,
    fun _ ha => windows unitHeatKernel_spec ha⟩

/-- The distance is the supremum over events used in the manuscript. -/
example {k : ℕ} {P : HeatKernel k} (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ≥0) (x : V k) :
    heatTV P 1 t x = supEventDiff (P t x) (relativeUniform k 1) := by
  have := hP.markov t
  have := relativeUniform_prob hk one_pos
  exact tv_eq_supEventDiff _ _

/-- Both profiles equal one at time zero. -/
example {k : ℕ} {K : (k : ℕ) → HeatKernel k} (hk : 2 ≤ k) (hP : NeumannSpec k 1 (K k)) :
    identityTV (K k) 0 = 1 ∧ worstTV (K k) 0 = 1 :=
  ⟨Fσ_zero hk hP .vertex, Fσ_zero hk hP .worst⟩

/-- The start of `identityTV` is the identity table. -/
example (k : ℕ) : translate 1 (identityStart k) = identityTable k := by
  simp [identityStart, translate]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for i in List.range env.header.moduleNames.size do
    let m := env.header.moduleNames[i]!
    unless (`ReflectedFiber.Applications.SquareMixing).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      n := Nat.succ n
      for a in ← collectAxioms c do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{c} depends on {a}"
  logInfo m!"checked {n} declarations of SquareMixing"
