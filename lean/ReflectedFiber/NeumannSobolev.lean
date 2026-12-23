module

public import ReflectedFiber.NeumannSobolev.Compact

/-!
# Sobolev theory on a convex body

`K` is a compact convex set with nonempty interior in a finite-dimensional real inner product space.

* `smoothDense`: `Contract.SmoothDense`, with `exists_smooth_approx` in terms of `L²` norms.
* `poincare`: the Poincaré inequality with constant `2 ^ (d - 1) (diam K) ²`;
  `ae_eq_const_of_grad_eq_zero`: functions with zero gradient are constant.
* `sobolevCompact`: `Contract.SobolevCompact`; `isCompactOperator_incl` and
  `isCompactOperator_res_reflectedForm` are the operator versions.

The spectrum, positivity and the continuous kernel in `Contract.NeumannTheory` are not proved here.
-/

@[expose] public section

namespace ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- The first three of the five parts of `Contract.NeumannTheory`. -/
theorem sobolev_part (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) :
    Contract.SobolevCompact K ∧ Contract.SmoothDense K ∧ Contract.ResolventExists K C :=
  ⟨sobolevCompact hK hc hi, smoothDense hK hc hi, resolventExists hC⟩

end ReflectedFiber.Neumann
