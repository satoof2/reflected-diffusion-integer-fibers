module

public import ReflectedFiber.NeumannKernel
public import ReflectedFiber.NeumannSobolev.Density

/-!
# The reflected heat kernel without hypotheses on density

The results of `NeumannKernel.lean` with `Contract.SmoothDense K` supplied by
`Neumann.smoothDense` of Sobolev theory. The body `K` is compact and convex with nonempty interior and
`C` is positive definite; nothing else is assumed.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- **Existence of the reflected heat kernel**, continuous and strictly positive on `K × K`. -/
theorem exists_heatKernel (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) : ∃ q, Body.IsHeatKernel K C q ∧ Contract.KernelProperties K q :=
  exists_heatKernel_of_smoothDense hK hc hi hC (smoothDense hK hc hi)

/-- Every heat kernel has the properties of `Contract.KernelProperties`. -/
theorem kernelProperties_heatKernel (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hC : Body.IsPosDef C) {q : ℝ → V → V → ℝ}
    (hq : Body.IsHeatKernel K C q) : Contract.KernelProperties K q :=
  kernelProperties_of_isHeatKernel hK hc hi hC (smoothDense hK hc hi) hq

/-- `H¹(K)` embeds compactly in `L²(K)`. -/
theorem sobolevCompact (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Contract.SobolevCompact K :=
  sobolevCompact_of_smoothDense hK hc hi (smoothDense hK hc hi)

/-- The reflected flow has representatives continuous on `K` at positive times. -/
theorem heat_rep (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) {t : ℝ} (ht : 0 < t) (f : L2 K) : ∃ g : V → ℝ, ContinuousOn g K ∧
      (reflectedForm K hC.symm hC.pos).heat t f =ᵐ[Body.vol K] g :=
  exists_heat_rep hK hc hi hC (smoothDense hK hc hi) ht f

end ReflectedFiber.NeumannKernel
