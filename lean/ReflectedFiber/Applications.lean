import ReflectedFiber.Applications.Assumptions
import ReflectedFiber.Applications.BoxHeat
import ReflectedFiber.Applications.CellTime
import ReflectedFiber.Applications.Clocks
import ReflectedFiber.Applications.DesignHeat
import ReflectedFiber.Applications.DesignLattice
import ReflectedFiber.Applications.DiagonalBound
import ReflectedFiber.Applications.DiagonalLimit
import ReflectedFiber.Applications.Dilation
import ReflectedFiber.Applications.FiniteCells
import ReflectedFiber.Applications.GeometryExamples
import ReflectedFiber.Applications.HigherMargins
import ReflectedFiber.Applications.Interval
import ReflectedFiber.Applications.MeshMoments
import ReflectedFiber.Applications.Multiplicity
import ReflectedFiber.Applications.NetworkWidth
import ReflectedFiber.Applications.OrderCorollaries
import ReflectedFiber.Applications.OrderOfLimits
import ReflectedFiber.Applications.OverlapConstants
import ReflectedFiber.Applications.RawWeights
import ReflectedFiber.Applications.Rectangles
import ReflectedFiber.Applications.SlopeCases
import ReflectedFiber.Applications.SmallChecks
import ReflectedFiber.Applications.SquareBarriers
import ReflectedFiber.Applications.SquareBridge
import ReflectedFiber.Applications.SquareForces
import ReflectedFiber.Applications.SquareMesh
import ReflectedFiber.Applications.SquareMixing
import ReflectedFiber.Applications.SquareProfile
import ReflectedFiber.Applications.SquareReflection
import ReflectedFiber.Applications.SquareTransport
import ReflectedFiber.Applications.StripModes
import ReflectedFiber.Applications.StripResidual
import ReflectedFiber.Applications.StripSpeed
import ReflectedFiber.Applications.StripThreshold
import ReflectedFiber.Applications.StrongApprox
import ReflectedFiber.Applications.TailAmplitude
import ReflectedFiber.Applications.ThinMargins
import ReflectedFiber.Applications.TransferModels
import ReflectedFiber.Applications.TriangleBracket
import ReflectedFiber.Applications.TriangleCertificate
import ReflectedFiber.Applications.TriangleError
import ReflectedFiber.Applications.TriangleFold
import ReflectedFiber.Applications.TwoModes
import ReflectedFiber.Applications.UniformOrder
import ReflectedFiber.Applications.UniformTV
import ReflectedFiber.Applications.UniformThreshold
import ReflectedFiber.Applications.UnitMargins
import ReflectedFiber.Applications.UniversalMoves
import ReflectedFiber.Applications.WidthObstructions

/-!
# The applications, Chapters 7 to 76 and Appendices A to D

This file imports every proof module below `ReflectedFiber/Applications/`, so a successful build also
shows that their declarations are compatible. `ReflectedFiber.Main` and `ReflectedFiber.Consequences`
do not import any of them. The statement-by-statement index is `lean/THEOREMS.md`.

| Paper | Modules |
|---|---|
| 7-8, 24-27 orders for one fiber | `Clocks`, `UniformOrder`, `RawWeights` |
| 9-10, 27, 41 changes of moves, sizes, dilations | `OrderCorollaries`, `Dilation` |
| 11-12, 42, 51 contingency tables | `Rectangles`, `HigherMargins`, `Multiplicity` |
| 13, 43, 49 balanced designs | `DesignLattice`, `DesignHeat` |
| 14, 44, 48 flows, inequalities, transfers, boxes | `NetworkWidth`, `TransferModels`, `BoxHeat` |
| 15, 50, B the triangle | `TriangleFold`, `TriangleError`, `TriangleCertificate`, `TriangleBracket` |
| 16, 52-54 the strip | `StripSpeed`, `StripResidual`, `StripModes`, `StripThreshold` |
| 17, 55-56, C thin and unit margins | `FiniteCells`, `ThinMargins`, `UnitMargins`, `CellTime` |
| 18, 76 the diagonal statistic | `DiagonalBound`, `DiagonalLimit`, `OrderOfLimits` |
| 57-75 square tables | `SquareBridge`, `SquareReflection`, `SquareForces`, `SquareBarriers`, `SquareTransport`, `SquareMixing`, `SquareMesh`, `SquareProfile` |
| 20-22, 34, 37-40 additions to the general theory | `UniversalMoves`, `WidthObstructions`, `OverlapConstants`, `StrongApprox`, `MeshMoments`, `TailAmplitude`, `UniformTV`, `UniformThreshold`, `TwoModes`, `SlopeCases` |
| 20, 22, 29 three examples | `GeometryExamples` |
| 45-47 interval, small fibers, hypotheses | `Interval`, `SmallChecks`, `Assumptions` |

**Reading the results.** Unless a module says otherwise, the matrix, the moves and the dimension are
fixed and the accuracy is a fixed `0 < ε < 1`. Three kinds of statements about large dimension are
separate: limits of the diffusion as `k → ∞` (`SquareMixing`), iterated limits and lower bounds along a
diagonal (`OrderOfLimits`). In Appendix C the finite cell speeds (`FiniteCells`) and the limits of the
mixing times (`CellTime`) are separate theorems as well.

**Conditional theorems.** `SquareReflection.IsotropicCheegerBound` is a definition and is not proved.
`SquareReflection.gap_bounds` assumes it; use `SquareReflection.gap_bounds_unconditional`.

The section below joins existing theorems: the thresholds
`H(ε)` of different modules agree, and the mixing limits of two models of Chapter 19 follow.
-/

open Filter Set Topology

noncomputable section

namespace ReflectedFiber.ModelIndex

open ReflectedFiber.Applications

/-! ### One time `H(ε)` for the unit interval with generator `∂²` -/

/-- The threshold in the flow models is the threshold of the box, `BoxHeat.H`. -/
theorem flow_threshold {κ : ℝ → ℝ → ℝ → ℝ}
    (hκ : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) : Body.mixTime (Icc (0 : ℝ) 1) κ ε = BoxHeat.H ε := Dilation.unit_time hκ h0 h1

/-- The threshold of the strip is the threshold of the box at accuracy `1 / 4`. -/
theorem strip_threshold : StripSpeed.H = BoxHeat.H (1 / 4) := by
  have h := StripThreshold.H_spec.2.2.2.2
  rw [BoxHeat.H, h]; ring

/-- `Interval.H` belongs to the generator `¼ ∂²` and is four times as large. -/
theorem interval_threshold (ε : ℝ) : Interval.H ε = 4 * BoxHeat.H ε := by
  rw [BoxHeat.H]; ring

/-! ### Site transfers (Chapter 19, second row of the table) -/

/-- For particles on a connected graph with `r ≥ 2` sites the mixing time divided by `L²` converges at
every fixed accuracy, to the mixing time of the reflected diffusion with coefficient `p L_G`. -/
theorem sites_mixing {r : ℕ} (G : SimpleGraph (Fin r)) [DecidableRel G.Adj] (hG : G.Connected)
    (hr : 2 ≤ r) : ∃ (S : ScalingLimit (TransferModels.Sites.family G hG hr)) (C : S.V →L[ℝ] S.V),
      TransferModels.Sites.IsLimit G hG hr S C ∧ ∃ q, Body.IsHeatKernel S.body C q ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun k => ((TransferModels.Sites.family G hG hr).mixTime k ε : ℝ) /
          ((TransferModels.Sites.family G hG hr).scale k : ℝ) ^ 2) atTop
          (𝓝 (Body.mixTime S.body q ε)) := by
  obtain ⟨S, C, h⟩ := TransferModels.Sites.exists_limit G hG hr
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) h.isPosDef
  exact ⟨S, C, h, q, hq, fun ε h0 h1 => TransferModels.tendsto_mixTime h.effective hq h0 h1⟩

/-! ### The hexagon (Chapter 19 and Appendix A) -/

/-- Rows `(3 n, 3 n)` and columns `(2 n, 2 n, 2 n)` with `n = k + 1`. -/
def hexagon : ThinMargins.ThinMarginData 2 2 2 3 3 3 :=
  UnitMargins.dilated le_rfl (by norm_num) (fun _ => 3) (fun _ => 2) (fun _ => by norm_num)
    (fun _ => by norm_num) (by simp)

theorem hexagon_spec (k : ℕ) : hexagon.rowSum k = (fun _ => 3 * (k + 1)) ∧
    hexagon.colSum k = (fun _ => 2 * (k + 1)) ∧ hexagon.scale k = k + 1 := ⟨rfl, rfl, rfl⟩

/-- The matrix of Theorem A is `1 / 2` times the identity in the Frobenius metric. -/
theorem hexagon_speed {C : hexagon.tailScalingLimit.V →L[ℝ] hexagon.tailScalingLimit.V}
    (hC : IsEffective hexagon.tailScalingLimit hexagon.tailBoundedLabels C) :
    C = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ hexagon.tailScalingLimit.V := by
  have h := (ThinMargins.effective_allDiverging_speed hexagon hC).2
  norm_num at h ⊢
  exact h

/-- The mixing time converges on the clock `n²` and on the clock `N²`, `N = 6 n`. The two limits
differ by the factor `36`. Neither a numerical value nor a worst start is asserted. -/
theorem hexagon_mixing {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ τ : ℝ, 0 < τ ∧
    Tendsto (fun k => (hexagon.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 τ) ∧
    Tendsto (fun k => (hexagon.family.mixTime k ε : ℝ) / (6 * ((k + 1 : ℕ) : ℝ)) ^ 2) atTop
      (𝓝 (τ / 36)) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective hexagon.tailScalingLimit hexagon.tailBoundedLabels
  obtain ⟨q, hq, hp⟩ := NeumannKernel.exists_heatKernel hexagon.tailScalingLimit.isCompact_body
    (Profile.convex_body _) (Columns.interior_nonempty _) hC.toIsPosDef
  have h := TriangleFold.tendsto_mixTime_of_tail hexagon
    (NoCutoff.tendsto_mixTime hq hp (Kernel.kernelLimit _ _ hC hq) h0 h1)
  refine ⟨_, (NoCutoff.mixTime_spec hq hp h0 h1).1, h, (h.div_const 36).congr fun k => ?_⟩
  change (hexagon.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 / 36 = _
  rw [div_div]; congr 1; ring

end ReflectedFiber.ModelIndex
