import ReflectedFiber.GaussianHeat
import ReflectedFiber.Paths

/-!
# The results of `ReflectedFiber.Paths` with the moments of Gaussian supplied

`Gaussian.momentBounds_holds` discharges the hypothesis `Contract.MomentBounds D`. The moments and
the tightness then hold without hypotheses. The only open hypothesis of `pathLimit_of_kernelLimit`
is `KernelLimit S q`; `Body.IsHeatKernel` belongs to the statement of Theorem C.

`ReflectedFiber.GaussianHeat` is not a module, so this file and its importers cannot use the
`module` header.
-/

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Paths

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- Fourth moments of the increments at all real times, from every state. -/
theorem pathMoments_holds : Contract.PathMoments S :=
  pathMoments S (Gaussian.momentBounds_holds D)

/-- The laws of the interpolated walks from all states at all scales form a tight set. -/
theorem isTightMeasureSet_pathLaw_holds {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet {μ | ∃ (k : ℕ) (z : F.State k), μ = S.pathLaw k T z} :=
  isTightMeasureSet_pathLaw S (Gaussian.momentBounds_holds D) hT

/-- The path assertion of Theorem C, from the uniform convergence of the kernels. -/
theorem pathLimit_of_kernelLimit {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (hq : Body.IsHeatKernel S.body C q) (hk : KernelLimit S q) : PathLimit S q :=
  pathLimit S (Gaussian.momentBounds_holds D) hq hk

/-- The path part of `TheoremC`, from the first part of `TheoremB`. -/
theorem theoremC_paths {Λ : BoundedLabels F} (hB : ∀ C, IsEffective S Λ C → ∀ q,
      Body.IsHeatKernel S.body C q → KernelLimit S q) :
    ∀ C, IsEffective S Λ C → ∀ q, Body.IsHeatKernel S.body C q → PathLimit S q :=
  fun C hC q hq => pathLimit_of_kernelLimit S hq (hB C hC q hq)

end ReflectedFiber.Paths
