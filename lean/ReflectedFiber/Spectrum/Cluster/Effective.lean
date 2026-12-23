import ReflectedFiber.Kernel
import ReflectedFiber.Spectrum.Cluster.Supply

/-!
# Theorem C, projections, for the effective matrix of Theorem A

The two arguments of `clusterLimit` are supplied by `Kernel.kernelLimit` and
`tendsto_eigenvalue`. No hypotheses remain beyond the data of Chapter 4.

This file is not a `module` because `ReflectedFiber.Kernel` is not one.
-/

open Filter Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}

/-- **The field `spectral` of `Main.Inputs`** for the effective matrix. -/
theorem spectral (hC : IsEffective S Λ C) :
    ∀ β u, Body.IsSpectrum S.body C β u →
      (∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) ∧ ClusterLimit S β u :=
  spectral_of_kernelLimit S Λ hC fun _ hq => Kernel.kernelLimit S Λ hC hq

/-- **Theorem C, projections**, with no hypotheses beyond the data of Chapter 4. -/
theorem clusterLimit_effective (hC : IsEffective S Λ C) {β : ℕ → ℝ} {u : ℕ → S.V → ℝ}
    (hs : Body.IsSpectrum S.body C β u) : ClusterLimit S β u :=
  (spectral S Λ hC β u hs).2

end ReflectedFiber.Spectrum
