module

public import ReflectedFiber.NeumannSpectral
public import ReflectedFiber.NeumannKernel.Existence

/-!
# Existence of the spectrum without open inputs

The two hypotheses of `exists_isSpectrum_of_compact_of_rep` are discharged by
`NeumannKernel.sobolevCompact` and `NeumannKernel.heat_rep`, which rest on
`smoothDense`. `neumannTheory` collects the statement `Contract.NeumannTheory`.

The conditional file `NeumannSpectral.lean` does not import Sobolev theory and Neumann heat kernel.
-/

@[expose] public section

open MeasureTheory

namespace ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- **The spectrum of the reflected problem exists**, with eigenfunctions continuous on `K`. -/
theorem exists_isSpectrum [Nontrivial V] (hC : Body.IsPosDef C) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) : ∃ β u, Body.IsSpectrum K C β u :=
  exists_isSpectrum_of_compact_of_rep hC hK hc hi (NeumannKernel.sobolevCompact hK hc hi)
    ⟨1, one_pos, NeumannKernel.heat_rep hK hc hi hC one_pos⟩

/-- **`Contract.NeumannTheory`** for every body and every coefficient. -/
theorem neumannTheory : Contract.NeumannTheory K C := fun _ hK hc hi hC =>
  ⟨NeumannKernel.sobolevCompact hK hc hi, smoothDense hK hc hi, resolventExists hC,
    exists_isSpectrum hC hK hc hi, NeumannKernel.exists_heatKernel hK hc hi hC⟩

end ReflectedFiber.Neumann
