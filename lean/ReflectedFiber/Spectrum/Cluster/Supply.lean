module

public import ReflectedFiber.Spectrum.Cluster
public import ReflectedFiber.Spectrum.Eigenvalues

/-!
# The spectral input for the effective matrix, from the kernel limit alone

The eigenvalue argument of `clusterLimit` is supplied by `tendsto_eigenvalue`.
**The results are conditional** on `KernelLimit` only.
-/

@[expose] public section

open Filter Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}

/-- The field `spectral` of `Main.Inputs` from its field `kernel`. -/
theorem spectral_of_kernelLimit (hC : IsEffective S Λ C)
    (hk : ∀ q, Body.IsHeatKernel S.body C q → KernelLimit S q) :
    ∀ β u, Body.IsSpectrum S.body C β u →
      (∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) ∧ ClusterLimit S β u :=
  spectral_of_kernel S hC.toIsPosDef hk fun _ _ hs => tendsto_eigenvalue S Λ hC hs

end ReflectedFiber.Spectrum
