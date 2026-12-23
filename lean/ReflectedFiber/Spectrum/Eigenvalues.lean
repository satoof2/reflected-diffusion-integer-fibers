module

public import ReflectedFiber.Spectrum
public import ReflectedFiber.Spectrum.Eigenvalues.Upper
public import ReflectedFiber.Spectrum.Eigenvalues.Lower

/-!
# Convergence of the eigenvalues, Theorem C

For the effective matrix `C` of Theorem A and every `Body.IsSpectrum S.body C β u`, the eigenvalue
of `L² (1 - P_L)` of each fixed rank converges to `β i`. Ranks count multiplicity on both sides.

* `tendsto_eigenvalue_of_energy`: the same from the two energy inequalities of Energy as explicit
  hypotheses, for a general positive definite `C`.
* `tendsto_eigenvalue`, `eigenvalueLimit`: no hypotheses beyond the data of Chapter 4.
* `first_eigenvalue`: the first positive eigenvalue, for Precision.

The first component of `Main.Inputs.spectral` is
`fun β u hs => tendsto_eigenvalue S Λ hC hs`.
-/

@[expose] public section

open Filter Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- The label data of Theorem A along a subsequence. -/
def labelsSubseq (Λ : BoundedLabels F) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    BoundedLabels (F.subseq φ hφ) where
  H := Λ.H
  bounded i hi := (Λ.bounded i hi).imp fun _ h k => h (φ k)
  diverging i hi := (Λ.diverging i hi).comp hφ.tendsto_atTop
  Y := Λ.Y
  shift := Λ.shift ∘ φ
  image_eq k := Λ.image_eq (φ k)

/-- The effective matrix does not change along a subsequence. -/
theorem isEffective_subseq {S : ScalingLimit F} {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    IsEffective (S.subseq φ hφ) (labelsSubseq Λ φ hφ) C :=
  ⟨⟨hC.symm, hC.pos⟩, hC.formula⟩

variable (S : ScalingLimit F) {C : S.V →L[ℝ] S.V} {β : ℕ → ℝ} {u : ℕ → S.V → ℝ}

/-- Conditional form: both energy inequalities are hypotheses, the lower one along every
subsequence. -/
theorem tendsto_eigenvalue_of_energy (hC : Body.IsPosDef C)
    (hL : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ), Contract.EnergyLower (S.subseq φ hφ) C)
    (hU : Contract.EnergyUpper S C) (hs : Body.IsSpectrum S.body C β u) (i : ℕ) :
    Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i)) := by
  have hcard := eventual_dimension S i
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_eigenvalue_lt hC (hL id strictMono_id) hU hs i hcard hε,
    eventually_lt_eigenvalue hC hL hs i hcard hε] with k h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem C, eigenvalues.** Every fixed rank converges, with multiplicity. -/
theorem tendsto_eigenvalue (Λ : BoundedLabels F) (hC : IsEffective S Λ C)
    (hs : Body.IsSpectrum S.body C β u) (i : ℕ) :
    Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i)) :=
  tendsto_eigenvalue_of_energy S hC.toIsPosDef
    (fun φ hφ => Energy.energyLower (S.subseq φ hφ) (labelsSubseq Λ φ hφ)
      (isEffective_subseq hC φ hφ))
    (Energy.energyUpper S Λ hC) hs i

/-- The same with the existence of each rank, as stated in `Contracts`. -/
theorem eigenvalueLimit (Λ : BoundedLabels F) (hC : IsEffective S Λ C)
    (hs : Body.IsSpectrum S.body C β u) : EigenvalueLimit (F := F) β :=
  fun i => ⟨eventual_dimension S i, tendsto_eigenvalue S Λ hC hs i⟩

/-- The first positive eigenvalue, for Precision. -/
theorem first_eigenvalue (Λ : BoundedLabels F) (hC : IsEffective S Λ C)
    (hs : Body.IsSpectrum S.body C β u) :
    0 < β 1 ∧ Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 (β 1)) :=
  ⟨Neumann.isSpectrum_gap hC.toIsPosDef S.isCompact_body
    ((Columns.convex_K S).linear_preimage S.V.subtype) (Columns.interior_nonempty S) hs,
    tendsto_eigenvalue S Λ hC hs 1⟩

end ReflectedFiber.Spectrum
