module

public import ReflectedFiber.Consequences.Reflection.Green
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The conormal condition at a smooth face

For a function `u` that is smooth up to the boundary, the weak form of `div (C ∇ u) = g` against all
of `H¹(K)` is equivalent, near a smooth face with inward unit normal `n`, to the classical equation
together with `∂_{C n} u = 0` on the face.

* `form_eq_of_interior`: in the interior the weak form is the classical operator.
* `conormal_iff`: near a smooth face, the weak form holds for all test functions with arbitrary
  boundary values if and only if the derivative in the direction `C n` vanishes on the face.
* `conormal_of_weak`: the classical consequences of the global weak equation.

These are statements about functions. The corresponding statement about the process is in
`Reflection.Local`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Reflection

open Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {u v : V → ℝ} {x₀ n : V}

theorem integrable_of_continuous (hK : IsCompact K) (hi : (interior K).Nonempty) {f : V → ℝ}
    (hf : Continuous f) : Integrable f (vol K) :=
  memLp_one_iff_integrable.1 (memLp_of_continuousOn hK hi hf.continuousOn 1)

/-- The weak equation differs from the classical one by the integral of a divergence. -/
theorem form_add_integral_generator (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    form K C (∇ u) (∇ v) + ∫ x, generator C u x * v x ∂vol K =
      ∫ x, divergence (fun y => v y • C (∇ u y)) x ∂vol K := by
  have h1 : Continuous fun x => ⟪C (∇ u x), ∇ v x⟫ :=
    (contDiff_flux hu C).continuous.inner (contDiff_gradient hv).continuous
  have h2 : Continuous fun x => generator C u x * v x := (continuous_generator hu C).mul hv.continuous
  rw [form, ← integral_add (integrable_of_continuous hK hi h1) (integrable_of_continuous hK hi h2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [divergence_smul (hv.differentiable (by simp) x)
    ((contDiff_flux hu C).differentiable (by simp) x), real_inner_comm]
  have : ⟪∇ v x, C (∇ u x)⟫ = fderiv ℝ v x (C (∇ u x)) := InnerProductSpace.toDual_symm_apply
  rw [this, generator]
  ring

theorem integral_divergence_of_interior (hK : IsCompact K) (hi : (interior K).Nonempty) {W : V → V}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (hWK : tsupport W ⊆ interior K) :
    ∫ x, divergence W x ∂vol K = 0 := by
  simpa using integral_inner_of_interior hK hi hW hWc hWK (hasWeakGrad_one hK hi)

theorem integral_divergence_of_face (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hn : ‖n‖ = 1) {W : V → V} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (hWK : tsupport W ⊆ faceNhd K x₀ n) (hWn : ∀ y, ⟪n, y - x₀⟫ = 0 → ⟪n, W y⟫ = 0) :
    ∫ x, divergence W x ∂vol K = 0 := by
  simpa using integral_inner_of_face hK hi hn hW hWc hWK hWn (hasWeakGrad_one hK hi)

/-- In the interior the weak form is the classical operator `div (C ∇ u)`. -/
theorem form_eq_of_interior (hK : IsCompact K) (hi : (interior K).Nonempty) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvK : tsupport v ⊆ interior K) :
    form K C (∇ u) (∇ v) = -∫ x, generator C u x * v x ∂vol K := by
  rw [eq_neg_iff_add_eq_zero, form_add_integral_generator hK hi hu hv]
  exact integral_divergence_of_interior hK hi (hv.smul (contDiff_flux hu C)) hvc.smul_right
    ((tsupport_smul_subset_left _ _).trans hvK)

/-- If the conormal derivative vanishes on a smooth face, there is no boundary term. -/
theorem form_eq_of_face (hK : IsCompact K) (hi : (interior K).Nonempty) (hn : ‖n‖ = 1)
    (hu : ContDiff ℝ ∞ u)
    (h : ∀ y ∈ faceNhd K x₀ n, ⟪n, y - x₀⟫ = 0 → ⟪n, C (∇ u y)⟫ = 0) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (hvK : tsupport v ⊆ faceNhd K x₀ n) :
    form K C (∇ u) (∇ v) = -∫ x, generator C u x * v x ∂vol K := by
  rw [eq_neg_iff_add_eq_zero, form_add_integral_generator hK hi hu hv]
  refine integral_divergence_of_face hK hi hn (hv.smul (contDiff_flux hu C)) hvc.smul_right
    ((tsupport_smul_subset_left _ _).trans hvK) fun y hy => ?_
  rw [inner_smul_right]
  by_cases hyK : y ∈ faceNhd K x₀ n
  · rw [h y hyK hy, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hyK (hvK h'), zero_mul]

/-- **Necessity of the conormal condition.** -/
theorem inner_flux_eq_zero (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hn : ‖n‖ = 1) (hu : ContDiff ℝ ∞ u)
    (h : ∀ v : V → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ faceNhd K x₀ n →
      form K C (∇ u) (∇ v) = -∫ x, generator C u x * v x ∂vol K)
    {y₀ : V} (hy : y₀ ∈ faceNhd K x₀ n) (hy0 : ⟪n, y₀ - x₀⟫ = 0) : ⟪n, C (∇ u y₀)⟫ = 0 := by
  by_contra ha0
  let a : V → ℝ := fun y => ⟪n, C (∇ u y)⟫
  have ha : ContDiff ℝ ∞ a := contDiff_const.inner ℝ (contDiff_flux hu C)
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((isOpen_faceNhd K x₀ n).inter (isOpen_ne_fun ha.continuous continuous_const)).mem_nhds
      (show y₀ ∈ faceNhd K x₀ n ∩ {y | a y ≠ 0} from ⟨hy, ha0⟩))
  have hr2 : 0 < r ^ 2 := by positivity
  -- a radially decreasing bump at `y₀`
  let ρ : V → ℝ := fun y => 1 - ‖y - y₀‖ ^ 2 / r ^ 2
  let β : V → ℝ := fun y => Real.smoothTransition (ρ y)
  have hρ : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp hρ
  have hβ0 {y : V} (hy : y ∉ Metric.closedBall y₀ r) : β y = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    have : 1 ≤ ‖y - y₀‖ ^ 2 / r ^ 2 := by
      rw [one_le_div hr2]
      gcongr
    simp only [ρ]
    linarith
  have hβs : tsupport β ⊆ Metric.closedBall y₀ r :=
    closure_minimal (fun y hy => by_contra fun h' => hy (hβ0 h')) Metric.isClosed_closedBall
  -- the test function
  let v : V → ℝ := fun y => β y * (a y)⁻¹
  have hv : ContDiff ℝ ∞ v := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hyB : y ∈ Metric.closedBall y₀ r
    · exact hβ.contDiffAt.mul (ha.contDiffAt.inv (hrO hyB).2)
    · have h0 : v =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyB] with z hz
        simp only [v]
        rw [hβ0 hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hvs : tsupport v ⊆ Metric.closedBall y₀ r :=
    closure_minimal (fun y hy => by_contra fun h' => hy (by simp only [v]; rw [hβ0 h', zero_mul]))
      Metric.isClosed_closedBall
  have hva (y : V) : v y * a y = β y := by
    by_cases hyB : y ∈ Metric.closedBall y₀ r
    · exact inv_mul_cancel_right₀ (hrO hyB).2 _
    · simp only [v]
      rw [hβ0 hyB, zero_mul, zero_mul]
  let W : V → V := fun y => v y • C (∇ u y)
  have hW : ContDiff ℝ ∞ W := hv.smul (contDiff_flux hu C)
  have i1 : ∫ x, divergence W x ∂vol K = 0 := by
    rw [← form_add_integral_generator hK hi hu hv,
      h v hv ((isCompact_closedBall y₀ r).of_isClosed_subset
        (isClosed_tsupport v) hvs) (hvs.trans fun y hy => (hrO hy).1), neg_add_cancel]
  -- remove the normal component
  have hZ : ContDiff ℝ ∞ fun y => β y • n := hβ.smul contDiff_const
  have hW's : tsupport (fun y => W y - β y • n) ⊆ Metric.closedBall y₀ r := by
    refine closure_minimal (fun y hy => by_contra fun h' => hy ?_) Metric.isClosed_closedBall
    simp only [W, v]
    rw [hβ0 h']
    simp
  have i2 : ∫ x, divergence (fun y => W y - β y • n) x ∂vol K = 0 := by
    refine integral_divergence_of_face hK hi hn (hW.sub hZ) ((isCompact_closedBall y₀ r).of_isClosed_subset
      (isClosed_tsupport _) hW's)
      (hW's.trans fun y hy => (hrO hy).1) fun y _ => ?_
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    have := hva y
    simp only [a] at this
    rw [this]
    ring
  have hdiv (x : V) : divergence (fun y => W y - β y • n) x =
      divergence W x - fderiv ℝ β x n := by
    rw [divergence_sub (hW.differentiable (by simp) x) (hZ.differentiable (by simp) x),
      divergence_smul (hβ.differentiable (by simp) x) (differentiableAt_const n)]
    simp [divergence]
  have hβd : Continuous fun x => fderiv ℝ β x n :=
    (hβ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i3 : ∫ x, fderiv ℝ β x n ∂vol K = 0 := by
    simp only [hdiv] at i2
    have := integral_sub (integrable_of_continuous hK hi (continuous_divergence
      (hW.of_le (by simp) : ContDiff ℝ 1 W))) (integrable_of_continuous hK hi hβd)
    rw [this, i1, zero_sub, neg_eq_zero] at i2
    exact i2
  -- the bump decreases in the direction `n` on `K`
  have hheight (x : V) : ⟪n, x - x₀⟫ = ⟪n, x - y₀⟫ := by
    rw [← sub_add_sub_cancel x y₀ x₀, inner_add_right, hy0, add_zero]
  have hfd (x : V) : fderiv ℝ β x n =
      deriv Real.smoothTransition (ρ x) * (-(2 * ⟪n, x - y₀⟫ / r ^ 2)) := by
    have h1 : HasFDerivAt ρ (-((r ^ 2)⁻¹ • (2 • (innerSL ℝ (x - y₀))))) x := by
      have := (((hasFDerivAt_id x).sub_const y₀).norm_sq.mul_const (r ^ 2)⁻¹).const_sub 1
      simpa [ρ, div_eq_mul_inv] using this
    have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (ρ x)) (ρ x) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h3 := h2.comp_hasFDerivAt x h1
    change HasFDerivAt β _ x at h3
    rw [h3.fderiv]
    change _ * -((r ^ 2)⁻¹ * (2 • ⟪x - y₀, n⟫)) = _
    rw [real_inner_comm n (x - y₀), nsmul_eq_mul]
    push_cast
    ring
  have hneg {x : V} (hx : x ∈ K) : fderiv ℝ β x n ≤ 0 := by
    by_cases hxB : x ∈ Metric.closedBall y₀ r
    · have h1 : 0 ≤ ⟪n, x - y₀⟫ := by
        rw [← hheight]
        exact (mem_iff_of_mem_faceNhd (hrO hxB).1).1 hx
      rw [hfd]
      refine mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg ?_
      have : 0 ≤ 2 * ⟪n, x - y₀⟫ / r ^ 2 := by positivity
      linarith
    · have : fderiv ℝ β x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hxB (hβs (tsupport_fderiv_subset ℝ h'))
      simp [this]
  have hzero : EqOn (fun x => fderiv ℝ β x n) (fun _ => 0) K := by
    refine eqOn_of_ae_eq_vol hK hc hi hβd.continuousOn continuousOn_const ?_
    have h1 : 0 ≤ᵐ[vol K] fun x => -fderiv ℝ β x n :=
      (ae_mem_vol hK).mono fun x hx => neg_nonneg.2 (hneg hx)
    have h2 := (integral_eq_zero_iff_of_nonneg_ae h1
      (integrable_of_continuous hK hi hβd.neg)).1 (by rw [integral_neg, i3, neg_zero])
    exact h2.mono fun x hx => neg_eq_zero.1 hx
  -- but it drops from one to zero along the ray `y₀ + s n`
  have hray (s : ℝ) : HasDerivAt (fun s : ℝ => β (y₀ + s • n)) (fderiv ℝ β (y₀ + s • n) n) s := by
    have h1 : HasDerivAt (fun s : ℝ => y₀ + s • n) n s := by
      simpa using ((hasDerivAt_id s).smul_const n).const_add y₀
    exact (hβ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1
  obtain ⟨c, hc', hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => β (y₀ + s • n))
    (fun s => fderiv ℝ β (y₀ + s • n) n) hr
    (fun s _ => (hray s).continuousAt.continuousWithinAt) fun s _ => hray s
  have hcB : y₀ + c • n ∈ Metric.closedBall y₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one,
      Real.norm_of_nonneg hc'.1.le]
    exact hc'.2.le
  have hcK : y₀ + c • n ∈ K := by
    refine (mem_iff_of_mem_faceNhd (hrO hcB).1).2 ?_
    rw [hheight, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    simpa using hc'.1.le
  have e1 : β (y₀ + r • n) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    simp only [ρ]
    rw [add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le, div_self hr2.ne',
      sub_self]
  have e0 : β (y₀ + (0 : ℝ) • n) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    simp [ρ]
  have e2 : fderiv ℝ β (y₀ + c • n) n = 0 := hzero hcK
  rw [e2, e1, e0] at hslope
  have : (0 - 1) / (r - 0) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  linarith

/-- **The conormal condition at a smooth face.** The left side is the weak equation near the face,
tested with functions of arbitrary boundary values. The right side is a pointwise condition on
classical derivatives: `u` is stationary in the direction `C n`, where `n` is the inward normal. -/
theorem conormal_iff (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hn : ‖n‖ = 1) (hu : ContDiff ℝ ∞ u) :
    (∀ v : V → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ faceNhd K x₀ n →
      form K C (∇ u) (∇ v) = -∫ x, generator C u x * v x ∂vol K) ↔
    ∀ y ∈ faceNhd K x₀ n, ⟪n, y - x₀⟫ = 0 → fderiv ℝ u y (C n) = 0 := by
  constructor
  · intro h y hy hy0
    rw [← inner_flux hC.symm]
    exact inner_flux_eq_zero hK hc hi hn hu h hy hy0
  · intro h v hv hvc hvK
    exact form_eq_of_face hK hi hn hu
      (fun y hy hy0 => (inner_flux hC.symm u y n).trans (h y hy hy0)) hv hvc hvK

/-- If `u` is smooth and solves the weak equation against all of `H¹(K)`, then it solves the classical
equation on `K`, and its derivative in the direction `C n` vanishes at every point of a smooth face
with inward unit normal `n`. Nothing is claimed at intersections of faces. -/
theorem conormal_of_weak (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hu : ContDiff ℝ ∞ u) {g : V → ℝ} (hg : ContinuousOn g K)
    (h : ∀ v Gv, HasWeakGrad K v Gv → form K C (∇ u) Gv = -∫ x, g x * v x ∂vol K) :
    (∀ x ∈ K, generator C u x = g x) ∧
      ∀ x₀ n, IsSmoothFace K x₀ n → fderiv ℝ u x₀ (C n) = 0 := by
  have hgi : ∀ {v : V → ℝ}, Continuous v → Integrable (fun x => g x * v x) (vol K) := fun hv =>
    memLp_one_iff_integrable.1 (memLp_of_continuousOn hK hi (hg.mul hv.continuousOn) 1)
  have hgen : ∀ x ∈ K, generator C u x = g x := by
    have hint : Integrable (fun x => generator C u x - g x) (vol K) :=
      (integrable_of_continuous hK hi (continuous_generator hu C)).sub
        (by simpa using hgi (continuous_const (y := (1 : ℝ))))
    have h1 := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := interior K)
      (hint.locallyIntegrable.locallyIntegrableOn _) fun φ hφ hφc hφK => by
        have a := form_eq_of_interior (C := C) hK hi hu hφ hφc hφK
        rw [h φ (∇ φ) (hasWeakGrad_of_contDiff hK hi hφ), neg_inj] at a
        have b : ∫ x, (generator C u x * φ x - g x * φ x) ∂vol K =
            ∫ x, generator C u x * φ x ∂vol K - ∫ x, g x * φ x ∂vol K :=
          integral_sub (integrable_of_continuous hK hi
          ((continuous_generator hu C).mul hφ.continuous)) (hgi hφ.continuous)
        rw [a, sub_self] at b
        rw [← b]
        exact integral_congr_ae (.of_forall fun x => by simp only [smul_eq_mul]; ring)
    have h2 : ∀ᵐ x ∂vol K, x ∈ interior K := by
      have h3 : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier K :=
        measure_eq_zero_iff_ae_notMem.1 (hc.addHaar_frontier volume)
      have h4 : ∀ᵐ x ∂vol K, x ∉ frontier K :=
        (Measure.smul_absolutelyContinuous (μ := volume.restrict K)).ae_le (ae_restrict_of_ae h3)
      filter_upwards [ae_mem_vol hK, h4] with x hx hx'
      by_contra h5
      exact hx' ⟨subset_closure hx, h5⟩
    refine fun x hx => eqOn_of_ae_eq_vol hK hc hi (continuous_generator hu C).continuousOn hg ?_ hx
    filter_upwards [h1, h2] with x hx hx' using sub_eq_zero.1 (hx hx')
  refine ⟨hgen, fun x₀ n hf => ?_⟩
  refine (conormal_iff hK hc hi hC hf.norm_eq_one hu).1 (fun v hv _ _ => ?_) x₀ hf.mem_faceNhd
    (by simp)
  rw [h v (∇ v) (hasWeakGrad_of_contDiff hK hi hv)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_vol hK] with x hx
  rw [hgen x hx]

end ReflectedFiber.Reflection
