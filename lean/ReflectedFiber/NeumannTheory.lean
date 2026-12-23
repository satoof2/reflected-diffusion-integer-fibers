module

public import ReflectedFiber.NeumannSobolev
public import ReflectedFiber.NeumannSpectral.Existence

/-!
# The reflected problem on a convex body

`theory` proves `Contract.NeumannTheory K C` for every `K` and `C`; the only hypotheses are those
inside the statement. The five parts come from

* `sobolevCompact`, `smoothDense` (Sobolev theory, `NeumannSobolev`),
* `resolventExists` (`Neumann`),
* `exists_isSpectrum` (Neumann spectrum, `NeumannSpectral.Existence`),
* `NeumannKernel.exists_heatKernel` (Neumann heat kernel, `NeumannKernel.Existence`).

The kernel is constructed from the `L²` semigroup on the body. No discrete kernel and none of the
Compact to Paths is imported, so Kernel may use this file.

The order properties of the resolvents and of the semigroup are stated here without the hypothesis
`Contract.SmoothDense K` of `NeumannKernel.Positivity`: `heat_markov`, `res_nonneg_of_nonneg`,
`abs_res_le` and `abs_heat_le`.
-/

@[expose] public section

open MeasureTheory

namespace ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`Contract.NeumannTheory`**: compactness, density, resolvents, spectrum and the continuous,
strictly positive heat kernel, for every compact convex body and positive definite coefficient. -/
theorem theory (K : Set V) (C : V →L[ℝ] V) : Contract.NeumannTheory K C := fun _ hK hc hi hC =>
  ⟨sobolevCompact hK hc hi, smoothDense hK hc hi, resolventExists hC,
    exists_isSpectrum hC hK hc hi, NeumannKernel.exists_heatKernel hK hc hi hC⟩

/-! ### Positivity and contraction in the supremum norm -/

variable {K : Set V} {C : V →L[ℝ] V} (hK : IsCompact K) (hc : Convex ℝ K)
  (hi : (interior K).Nonempty) (hC : Body.IsPosDef C)
include hK hc hi

/-- The reflected semigroup is a symmetric Markov semigroup on `L²(ν)`. -/
theorem heat_markov : NeumannKernel.SymmetricMarkov (bodyForm K hC).heat :=
  NeumannKernel.symmetricMarkov_heat ⟨hK, hc, hi⟩ hC (smoothDense hK hc hi)

/-- The resolvents preserve nonnegative functions. -/
theorem res_nonneg_of_nonneg {α : ℝ} (hα : 0 < α) {f : L2 K} (hf : 0 ≤ f) :
    0 ≤ (bodyForm K hC).res α f :=
  NeumannKernel.res_nonneg_of_nonneg ⟨hK, hc, hi⟩ hC (smoothDense hK hc hi) hα hf

/-- The operators `α R_α` are contractions in the supremum norm. -/
theorem abs_res_le {α : ℝ} (hα : 0 < α) {f : L2 K} {B : ℝ}
    (hf : ∀ᵐ x ∂Body.vol K, |f x| ≤ B) :
    ∀ᵐ x ∂Body.vol K, |(bodyForm K hC).res α f x| ≤ B / α := by
  have mono {f g : L2 K} (h : f ≤ g) : (bodyForm K hC).res α f ≤ (bodyForm K hC).res α g := by
    have := res_nonneg_of_nonneg hK hc hi hC hα (sub_nonneg.2 h)
    rwa [map_sub, sub_nonneg] at this
  have e : (bodyForm K hC).res α (B • NeumannKernel.unit K) = (B / α) • NeumannKernel.unit K := by
    rw [map_smul, res_one hC.symm hC.pos hα, smul_smul, div_eq_mul_inv]
  rw [← NeumannKernel.abs_le_smul_unit] at hf ⊢
  rw [← e]
  refine abs_le'.2 ⟨mono ((le_abs_self f).trans hf), ?_⟩
  rw [← map_neg]
  exact mono ((neg_le_abs f).trans hf)

/-- The reflected semigroup is a contraction in the supremum norm. -/
theorem abs_heat_le {t : ℝ} (ht : 0 ≤ t) {f : L2 K} {B : ℝ}
    (hf : ∀ᵐ x ∂Body.vol K, |f x| ≤ B) :
    ∀ᵐ x ∂Body.vol K, |(bodyForm K hC).heat t f x| ≤ B :=
  NeumannKernel.abs_le_smul_unit.1 <|
    (heat_markov hK hc hi hC).abs_le_smul_unit ht (NeumannKernel.abs_le_smul_unit.2 hf)

end ReflectedFiber.Neumann
