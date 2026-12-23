import ReflectedFiber.Applications.OrderOfLimits
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Types and axioms of the public statements of OrderOfLimits, and small tests of the definitions. -/

open ReflectedFiber ReflectedFiber.OrderOfLimits ReflectedFiber.SquareMixing
open Filter Set
open scoped Topology

#check @ReflectedFiber.OrderOfLimits.IteratedLimit
#print axioms ReflectedFiber.OrderOfLimits.IteratedLimit
#check @ReflectedFiber.OrderOfLimits.discrete
#print axioms ReflectedFiber.OrderOfLimits.discrete
#check @ReflectedFiber.OrderOfLimits.discrete_tv
#print axioms ReflectedFiber.OrderOfLimits.discrete_tv
#check @ReflectedFiber.OrderOfLimits.added
#print axioms ReflectedFiber.OrderOfLimits.added
#check @ReflectedFiber.OrderOfLimits.discrete_diag
#print axioms ReflectedFiber.OrderOfLimits.discrete_diag
#check @ReflectedFiber.OrderOfLimits.discrete_diag_tv
#print axioms ReflectedFiber.OrderOfLimits.discrete_diag_tv
#check @ReflectedFiber.OrderOfLimits.added_diag
#print axioms ReflectedFiber.OrderOfLimits.added_diag
#check @ReflectedFiber.OrderOfLimits.added_diag_atTop
#print axioms ReflectedFiber.OrderOfLimits.added_diag_atTop
#check @ReflectedFiber.OrderOfLimits.vol_eq
#print axioms ReflectedFiber.OrderOfLimits.vol_eq
#check @ReflectedFiber.OrderOfLimits.hasWeakGrad_of_heatSobolev
#print axioms ReflectedFiber.OrderOfLimits.hasWeakGrad_of_heatSobolev
#check @ReflectedFiber.OrderOfLimits.heatSobolev_of_hasWeakGrad
#print axioms ReflectedFiber.OrderOfLimits.heatSobolev_of_hasWeakGrad
#check @ReflectedFiber.OrderOfLimits.heatSobolev_iff
#print axioms ReflectedFiber.OrderOfLimits.heatSobolev_iff
#check @ReflectedFiber.OrderOfLimits.flow
#print axioms ReflectedFiber.OrderOfLimits.flow
#check @ReflectedFiber.OrderOfLimits.weakNeumann_heat
#print axioms ReflectedFiber.OrderOfLimits.weakNeumann_heat
#check @ReflectedFiber.OrderOfLimits.integral_eq
#print axioms ReflectedFiber.OrderOfLimits.integral_eq
#check @ReflectedFiber.OrderOfLimits.law_eq
#print axioms ReflectedFiber.OrderOfLimits.law_eq
#check @ReflectedFiber.OrderOfLimits.tv_eq_heatTV
#print axioms ReflectedFiber.OrderOfLimits.tv_eq_heatTV
#check @ReflectedFiber.OrderOfLimits.F_eq_heatTV
#print axioms ReflectedFiber.OrderOfLimits.F_eq_heatTV
#check @ReflectedFiber.OrderOfLimits.rel_identity
#print axioms ReflectedFiber.OrderOfLimits.rel_identity
#check @ReflectedFiber.OrderOfLimits.F_identity
#print axioms ReflectedFiber.OrderOfLimits.F_identity
#check @ReflectedFiber.OrderOfLimits.tau_identity
#print axioms ReflectedFiber.OrderOfLimits.tau_identity
#check @ReflectedFiber.OrderOfLimits.worstTV_eq
#print axioms ReflectedFiber.OrderOfLimits.worstTV_eq
#check @ReflectedFiber.OrderOfLimits.worst_mixTime
#print axioms ReflectedFiber.OrderOfLimits.worst_mixTime
#check @ReflectedFiber.OrderOfLimits.outer_time
#print axioms ReflectedFiber.OrderOfLimits.outer_time
#check @ReflectedFiber.OrderOfLimits.outer_tv
#print axioms ReflectedFiber.OrderOfLimits.outer_tv
#check @ReflectedFiber.OrderOfLimits.tv_congr
#print axioms ReflectedFiber.OrderOfLimits.tv_congr
#check @ReflectedFiber.OrderOfLimits.worstTV_congr
#print axioms ReflectedFiber.OrderOfLimits.worstTV_congr
#check @ReflectedFiber.OrderOfLimits.mixTime_congr
#print axioms ReflectedFiber.OrderOfLimits.mixTime_congr
#check @ReflectedFiber.OrderOfLimits.mixTimeFrom_congr
#print axioms ReflectedFiber.OrderOfLimits.mixTimeFrom_congr
#check @ReflectedFiber.OrderOfLimits.margins_eq
#print axioms ReflectedFiber.OrderOfLimits.margins_eq
#check @ReflectedFiber.OrderOfLimits.rectangles_eq
#print axioms ReflectedFiber.OrderOfLimits.rectangles_eq
#check @ReflectedFiber.OrderOfLimits.mixTime_eq_iSup
#print axioms ReflectedFiber.OrderOfLimits.mixTime_eq_iSup
#check @ReflectedFiber.OrderOfLimits.identityState
#print axioms ReflectedFiber.OrderOfLimits.identityState
#check @ReflectedFiber.OrderOfLimits.squareTime
#print axioms ReflectedFiber.OrderOfLimits.squareTime
#check @ReflectedFiber.OrderOfLimits.squareTV
#print axioms ReflectedFiber.OrderOfLimits.squareTV
#check @ReflectedFiber.OrderOfLimits.squareTime_vertex
#print axioms ReflectedFiber.OrderOfLimits.squareTime_vertex
#check @ReflectedFiber.OrderOfLimits.squareTime_worst
#print axioms ReflectedFiber.OrderOfLimits.squareTime_worst
#check @ReflectedFiber.OrderOfLimits.squareTV_vertex
#print axioms ReflectedFiber.OrderOfLimits.squareTV_vertex
#check @ReflectedFiber.OrderOfLimits.squareTV_worst
#print axioms ReflectedFiber.OrderOfLimits.squareTV_worst
#check @ReflectedFiber.OrderOfLimits.squareTime_worst_diag
#print axioms ReflectedFiber.OrderOfLimits.squareTime_worst_diag
#check @ReflectedFiber.OrderOfLimits.squareTime_vertex_diag
#print axioms ReflectedFiber.OrderOfLimits.squareTime_vertex_diag
#check @ReflectedFiber.OrderOfLimits.squareTV_vertex_diag
#print axioms ReflectedFiber.OrderOfLimits.squareTV_vertex_diag
#check @ReflectedFiber.OrderOfLimits.addedMargins
#print axioms ReflectedFiber.OrderOfLimits.addedMargins
#check @ReflectedFiber.OrderOfLimits.two_le_add
#print axioms ReflectedFiber.OrderOfLimits.two_le_add
#check @ReflectedFiber.OrderOfLimits.addedWalk
#print axioms ReflectedFiber.OrderOfLimits.addedWalk
#check @ReflectedFiber.OrderOfLimits.addedTime
#print axioms ReflectedFiber.OrderOfLimits.addedTime
#check @ReflectedFiber.OrderOfLimits.addedTime_eq
#print axioms ReflectedFiber.OrderOfLimits.addedTime_eq
#check @ReflectedFiber.OrderOfLimits.addedTime_diag
#print axioms ReflectedFiber.OrderOfLimits.addedTime_diag
#check @ReflectedFiber.OrderOfLimits.worstTV_limit
#print axioms ReflectedFiber.OrderOfLimits.worstTV_limit
#check @ReflectedFiber.OrderOfLimits.mixTime_limit
#print axioms ReflectedFiber.OrderOfLimits.mixTime_limit
#check @ReflectedFiber.OrderOfLimits.inner_time
#print axioms ReflectedFiber.OrderOfLimits.inner_time
#check @ReflectedFiber.OrderOfLimits.inner_tv
#print axioms ReflectedFiber.OrderOfLimits.inner_tv
#check @ReflectedFiber.OrderOfLimits.addedData
#print axioms ReflectedFiber.OrderOfLimits.addedData
#check @ReflectedFiber.OrderOfLimits.inner_added
#print axioms ReflectedFiber.OrderOfLimits.inner_added

/-- The statements of `th:discrete` (times) and of the example in chapter 18 with the limits
written out. The only hypotheses are those of the manuscript. -/
example {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (σ : MixStart) : ∃ l : ℕ → ℝ,
    (∀ k ≥ 2, Tendsto (fun n : ℕ => (squareTime σ k n α : ℝ) / (k * (n : ℝ) ^ 2)) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 (1 / 2)) := discrete σ ⟨h0, h1⟩

example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : (∃ l : ℕ → ℝ,
    (∀ k ≥ 2, Tendsto (fun L : ℕ => (addedTime k L ε : ℝ) / (k * (L : ℝ) ^ 2)) atTop
      (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 2)) ∧
    ((8 : ℝ) : EReal) ≤ liminf (fun k : ℕ =>
      (((addedTime k k ε : ℝ) / ((k : ℝ) ^ 3 * Real.log k) : ℝ) : EReal)) atTop :=
  ⟨added ⟨h0, h1⟩, added_diag ⟨h0, h1⟩⟩

/-- The start of `squareTime .vertex` is `n` times the identity matrix. -/
example (k : ℕ) [Nontrivial (Fin k)] (n : ℕ) (i j : Fin k) :
    (SquareMesh.toPoint k 0 (identityState k n)).val (i, j) = if i = j then (n : ℤ) else 0 := by
  rw [identityState, Equiv.apply_symm_apply]
  rfl

/-- The worst times are the maxima over the starting tables, as in the manuscript. -/
example (k : ℕ) (hk : 2 ≤ k) [Nontrivial (Fin k)] (n : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    squareTime .worst k n α = ⨆ z, (SquareMesh.single k n).mixTimeFrom 0 z α ∧
      addedTime k n α = ⨆ z, (addedWalk k hk n).mixTimeFrom 0 z α := by
  rw [squareTime_worst, addedTime_eq hk]
  exact ⟨mixTime_eq_iSup _ _ h0 h1.le, mixTime_eq_iSup _ _ h0 h1.le⟩

/-- The additional example has `k` margins `L` and `k` margins `⌊√L⌋`. -/
example (k L : ℕ) (i : Fin k) : addedMargins k L (Fin.castAdd k i) = L ∧
    addedMargins k L (Fin.natAdd k i) = L.sqrt := by
  simp [addedMargins]

/-- Every signed proposal has probability `1 / (R (R-1) S (S-1))`, `R = S = 2 k`; the holding
probability `1/2` is part of `MoveData.P`. -/
example (k : ℕ) (h : 2 ≤ k) :
    (ThinMargins.tableMoveData (k + k) (k + k) (two_le_add h) (two_le_add h)).prob =
      DiagonalBound.proposal (k + k) (k + k) := by
  rw [← rectangles_eq, DiagonalBound.prob_rectangles, DiagonalBound.proposal]

/-- An iterated limit is weaker than any statement on the diagonal: here it is zero, while the
values with `n = k` are one. -/
example : IteratedLimit (fun k n => if n = k then 1 else 0) 0 ∧
    ∀ k : ℕ, (if k = k then (1 : ℝ) else 0) = 1 := by
  refine ⟨⟨fun _ => 0, fun k _ => tendsto_const_nhds.congr' ?_, tendsto_const_nhds⟩, by simp⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [hn.ne']

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for i in List.range env.header.moduleNames.size do
    let m := env.header.moduleNames[i]!
    unless (`ReflectedFiber.Applications.OrderOfLimits).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constNames do
      n := Nat.succ n
      for a in ← collectAxioms c do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "{c} depends on {a}"
  logInfo m!"checked {n} declarations of OrderOfLimits"
