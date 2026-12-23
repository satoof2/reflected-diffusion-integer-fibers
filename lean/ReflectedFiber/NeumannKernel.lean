module

public import ReflectedFiber.NeumannKernel.Gaussian
public import ReflectedFiber.NeumannKernel.Compact

/-!
# The reflected heat kernel on a convex body

The continuous, strictly positive heat kernel of `div (C ∇)` with conormal reflection on a compact
convex body `K`, constructed from the `L²` semigroup of `Neumann.lean`. The discrete kernels and
Kernel are not used, so Kernel may depend on this file.

**All existence results here are conditional on `Contract.SmoothDense K`**, which
appears as an explicit hypothesis. No other open statement is assumed.

* `Semigroup`: the interfaces `L2Semigroup`, `SymmetricMarkov`, `Smoothing`.
* `Density`: `Smoothing` gives a kernel continuous on `(0, ∞) × K × K`, and `Body.IsHeatKernel`.
* `Regularity`: a lower kernel and a uniform initial condition give `Smoothing`.
* `Positivity`: weak positivity and the radial inequality from `Contract.SmoothDense`.
* `Gaussian`: the free Gaussian is a subsolution; `smoothing_heat`.
* `Compact`: compact resolvents and `Contract.SobolevCompact` from `Smoothing`.

Weak positivity (`SymmetricMarkov.nonneg`, almost everywhere) and strict positivity (`kernel_pos`,
at all points of `K`) are separate statements. The second comes from the Gaussian lower bound.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-! ### Strict positivity -/

/-- **Gaussian lower bound for the kernel**, at every pair of points of `K`. -/
theorem gauss_le_kernel (hB : IsBody K) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K)
    {s : V ≃L[ℝ] V} (hs : ∀ v w, ⟪s v, s (C w)⟫ = ⟪v, w⟫) {t : ℝ} (ht : 0 < t) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    gauss s t x y ≤ bodyMass s K * kernel (reflectedForm K hC.symm hC.pos).heat t x y := by
  have hT := l2Semigroup_heat hB hC
  have hS := smoothing_heat hB hC hd
  set T := (reflectedForm K hC.symm hC.pos).heat with hTdef
  have h1 : hB.gaussL2 s t x ≤ bodyMass s K • state T t x := by
    refine le_of_test fun f hf => ?_
    rw [real_inner_smul_right, real_inner_comm, real_inner_comm (state T t x)]
    refine hB.le_of_ae_le (f := fun x => ⟪hB.gaussL2 s t x, f⟫)
      (g := fun x => bodyMass s K * ⟪state T t x, f⟫)
      (continuous_inner_gaussL2 s hB ht f).continuousOn
      (continuousOn_const.mul (continuousOn_inner_state hS hB ht f)) ?_ hx
    filter_upwards [gauss_le_heat hB hC hs hd ht hf, state_ae hS hB ht f] with z h2 h3
    rwa [← h3]
  refine hB.le_of_ae_le (contDiff_gauss s t x).continuous.continuousOn
    (continuousOn_const.mul (continuousOn_kernel_right hT hS hB ht hx)) ?_ hy
  rw [← Lp.coeFn_le] at h1
  filter_upwards [h1, gaussL2_ae hB s t x, Lp.coeFn_smul (bodyMass s K) (state T t x),
    kernel_ae hT hS hB ht hx] with z h2 h3 h4 h5
  rwa [h3, h4, Pi.smul_apply, h5, smul_eq_mul] at h2

/-- **Strict positivity** at all positive times and all points of `K`, vertices included. -/
theorem kernel_pos (hB : IsBody K) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K) {t : ℝ}
    (ht : 0 < t) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    0 < kernel (reflectedForm K hC.symm hC.pos).heat t x y := by
  obtain ⟨s, hs⟩ := exists_rootInv hC
  exact pos_of_mul_pos_right ((gauss_pos s ht x y).trans_le
    (gauss_le_kernel hB hC hd hs ht hx hy)) (bodyMass_pos s hB).le

/-! ### Existence, conditional on density of smooth functions -/

/-- **The reflected heat kernel exists**, with all of `Contract.KernelProperties`. -/
theorem exists_heatKernel_of_smoothDense (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K) :
    ∃ q, Body.IsHeatKernel K C q ∧ Contract.KernelProperties K q := by
  have hB : IsBody K := ⟨hK, hc, hi⟩
  have hS := smoothing_heat hB hC hd
  exact ⟨_, isHeatKernel_of_smoothing hB hC hS, kernelProperties (l2Semigroup_heat hB hC) hS hB
    fun _ ht _ hx _ hy => kernel_pos hB hC hd ht hx hy⟩

/-- Every heat kernel has the properties of `Contract.KernelProperties`, by uniqueness. -/
theorem kernelProperties_of_isHeatKernel (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K)
    {q : ℝ → V → V → ℝ} (hq : Body.IsHeatKernel K C q) : Contract.KernelProperties K q := by
  obtain ⟨q', hq', h⟩ := exists_heatKernel_of_smoothDense hK hc hi hC hd
  have e {t : ℝ} (ht : 0 < t) {x y : V} (hx : x ∈ K) (hy : y ∈ K) : q t x y = q' t x y :=
    hq.eq hK hc hi hC hq' ht hx hy
  refine ⟨fun t ht x hx y hy => ?_, fun t ht x hx y hy => ?_, fun t ht x hx => ?_,
    fun s hs t ht x hx y hy => ?_⟩
  · rw [e ht hx hy, e ht hy hx, h.symm t ht x hx y hy]
  · rw [e ht hx hy]
    exact h.pos t ht x hx y hy
  · rw [← h.mass t ht x hx]
    refine integral_congr_ae ?_
    filter_upwards [Body.ae_mem_vol hK] with y hy using e ht hx hy
  · rw [e (add_pos hs ht) hx hy, ← h.comp s hs t ht x hx y hy]
    refine integral_congr_ae ?_
    filter_upwards [Body.ae_mem_vol hK] with w hw
    rw [e hs hx hw, e ht hw hy]

/-- `Contract.SobolevCompact` follows from `Contract.SmoothDense`, through the kernel. -/
theorem sobolevCompact_of_smoothDense (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hd : Contract.SmoothDense K) : Contract.SobolevCompact K := by
  have hB : IsBody K := ⟨hK, hc, hi⟩
  have hC : Body.IsPosDef (1 : V →L[ℝ] V) :=
    ⟨fun _ _ => rfl, fun v hv => real_inner_self_pos.2 hv⟩
  exact sobolevCompact_of_isCompactOperator
    (isCompactOperator_incl_of_smoothing hB hC (smoothing_heat hB hC hd))

/-! ### Continuous representatives of eigenfunctions, for Neumann spectrum -/

/-- At positive times the reflected flow has representatives continuous on `K`. This is the input
`hrep` of the spectral construction in Neumann spectrum. -/
theorem exists_heat_rep (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K) {t : ℝ} (ht : 0 < t) (f : L2 K) :
    ∃ g : V → ℝ, ContinuousOn g K ∧
      (reflectedForm K hC.symm hC.pos).heat t f =ᵐ[Body.vol K] g :=
  (smoothing_heat ⟨hK, hc, hi⟩ hC hd).rep t ht f

/-- The semigroup acts on weak eigenvectors by the exponential. -/
theorem heat_of_eigenvector {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D]
    {Q : ClosedForm H D} (hd : DenseRange Q.ι) {u : D} {β : ℝ}
    (hu : ∀ v, Q.a u v = β * ⟪Q.ι u, Q.ι v⟫) {t : ℝ} (ht : 0 < t) :
    Q.heat t (Q.ι u) = Real.exp (-β * t) • Q.ι u := by
  refine ext_inner_right ℝ fun f => ?_
  rw [ClosedForm.heat_symm hd ht.le, real_inner_smul_left, real_inner_comm, real_inner_comm f]
  let F : ℝ → ℝ := fun r => Real.exp (β * r) * ⟪Q.heat r f, Q.ι u⟫
  have hF : ContinuousOn F (Icc 0 t) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inner (𝕜 := ℝ)
      ((ClosedForm.continuousOn_heat hd f).mono fun r hr => hr.1) continuousOn_const)
  have hder (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt F 0 r := by
    obtain ⟨w, h1, h2⟩ := ClosedForm.heat_weak hd f hr.1
    have h3 := (((hasDerivAt_id' r).const_mul β).exp).mul (h2 u)
    refine h3.congr_deriv ?_
    rw [Q.symm w u, hu w, ← h1, real_inner_comm (Q.ι w) (Q.ι u)]
    ring
  obtain ⟨c, -, h4⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) ht hF hder
  have h5 : F t = F 0 := by
    have := (div_eq_zero_iff.1 h4.symm).resolve_right (by linarith)
    linarith
  simp only [F, mul_zero, Real.exp_zero, one_mul] at h5
  rw [show Q.heat 0 f = f by rw [ClosedForm.heat_zero hd]; rfl] at h5
  rw [← h5, ← mul_assoc, ← Real.exp_add]
  simp

/-- **Weak eigenfunctions have representatives continuous on all of `K`.** -/
theorem exists_eigenfunction_rep (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K) {u : sobolev K} {β : ℝ}
    (hu : ∀ v, (reflectedForm K hC.symm hC.pos).a u v = β * ⟪incl K u, incl K v⟫) :
    ∃ g : V → ℝ, ContinuousOn g K ∧ incl K u =ᵐ[Body.vol K] g := by
  obtain ⟨g, hg, h⟩ := exists_heat_rep hK hc hi hC hd one_pos (incl K u)
  have h1 : (reflectedForm K hC.symm hC.pos).heat 1 (incl K u) =
      Real.exp (-β * 1) • incl K u :=
    heat_of_eigenvector (Q := reflectedForm K hC.symm hC.pos)
      (denseRange_incl hc hK.measurableSet) hu one_pos
  rw [h1] at h
  refine ⟨fun x => (Real.exp (-β * 1))⁻¹ * g x, continuousOn_const.mul hg, ?_⟩
  filter_upwards [h, Lp.coeFn_smul (Real.exp (-β * 1)) (incl K u)] with x h2 h3
  rw [← h2, h3, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

end ReflectedFiber.NeumannKernel
