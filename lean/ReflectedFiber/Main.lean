import ReflectedFiber.Contracts
import ReflectedFiber.Cell
import ReflectedFiber.Columns
import ReflectedFiber.GaussianHeat
import ReflectedFiber.Kernel
import ReflectedFiber.NeumannKernel
import ReflectedFiber.NeumannSpectral
import ReflectedFiber.NeumannSobolev.Density
import ReflectedFiber.Paths
import ReflectedFiber.Precision
import ReflectedFiber.Profile
import ReflectedFiber.Spectrum
import ReflectedFiber.Spectrum.Cluster.Effective

/-!
# Theorems A, B and C

`mainTheorem : MainTheorem` has no hypotheses beyond the data of Chapter 4. The analytic inputs of
Theorems B and C are collected in `Inputs` and proved in `inputs` for every effective matrix.
-/

open Filter Topology
namespace ReflectedFiber.Main

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}
  (S : ScalingLimit F) (Λ : BoundedLabels F)

theorem theoremA : TheoremA S Λ := Cell.theoremA S Λ

/-- The conclusions of 14 and 15 used below, for one matrix. Proved in `inputs`. -/
structure Inputs (C : S.V →L[ℝ] S.V) : Prop where
  kernel : ∀ q, Body.IsHeatKernel S.body C q → KernelLimit S q
  spectral : ∀ β u, Body.IsSpectrum S.body C β u →
    (∀ i, Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))) ∧ ClusterLimit S β u

variable {Λ} in
/-- The kernel limit (14) and the spectral limits (15) hold for the matrix of Theorem A. -/
theorem inputs {C : S.V →L[ℝ] S.V} (h : IsEffective S Λ C) : Inputs S C :=
  ⟨fun _ hq => Kernel.kernelLimit S Λ h hq, Spectrum.spectral S Λ h⟩

theorem spectrum {C : S.V →L[ℝ] S.V} (h : Body.IsPosDef C) (p : Inputs S C) :
    SpectralLimit S C := by
  let := Profile.nontrivial_V S
  have hk := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  have hd := Neumann.smoothDense S.isCompact_body hc hi
  refine ⟨Neumann.exists_isSpectrum_of_compact_of_rep h hk hc hi
    (NeumannKernel.sobolevCompact_of_smoothDense hk hc hi hd)
    ⟨1, one_pos, NeumannKernel.exists_heat_rep hk hc hi h hd one_pos⟩, ?_⟩
  intro β u hs
  obtain ⟨he, hp⟩ := p.spectral β u hs
  exact ⟨Neumann.isSpectrum_zero h hk hi hs, fun i =>
    ⟨Spectrum.eventual_dimension S i, he i⟩, hp⟩

theorem theoremB : TheoremB S Λ := by
  intro C h
  have p := inputs S h
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  have hd := Neumann.smoothDense S.isCompact_body hc hi
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel_of_smoothDense S.isCompact_body hc hi
    h.toIsPosDef hd
  refine ⟨⟨q, hq⟩, ?_⟩
  intro r hr
  obtain ⟨⟨β, u, hs⟩, he⟩ := spectrum S h.toIsPosDef p
  have hp := NeumannKernel.kernelProperties_of_isHeatKernel S.isCompact_body hc hi
    h.toIsPosDef hd hr
  exact ⟨p.kernel r hr, Precision.precisionLimit h.toIsPosDef hr hp (p.kernel r hr) hs
    ((he β u hs).2.1 1).2⟩

theorem theoremC : TheoremC S Λ := by
  intro C h
  exact ⟨spectrum S h.toIsPosDef (inputs S h), fun q hq =>
    Paths.pathLimit S (Gaussian.momentBounds_holds D) hq ((inputs S h).kernel q hq)⟩

/-- **Theorems A, B and C** for all data of Chapter 4. -/
theorem mainTheorem : MainTheorem := by
  intro a b d f s
  exact ⟨Cell.subsequenceExists f, fun l => ⟨theoremA s l, theoremB s l, theoremC s l⟩⟩

end ReflectedFiber.Main
