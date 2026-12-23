module

public import ReflectedFiber.NeumannSobolev.Dilation
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smoothing on a convex body

`smoothing b K δ f` contracts towards the support ball of the bump `b` and averages over the centre.
For `x ∈ K` only values of `f` in `K` enter, and the smoothing is defined and smooth on all of `V`,
so contraction and mollification are one step. Its gradient on `K` is `1 - δ` times the smoothing of
the weak gradient, by one application of the weak equation for each `x`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal Convolution

namespace ReflectedFiber.Neumann

section Smoothing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : V} (b : ContDiffBump c) {K : Set V} {δ : ℝ} {x : V}

/-- The probability law with the normalized bump as density. -/
noncomputable def bumpLaw : Measure V :=
  volume.withDensity fun h => ENNReal.ofReal (b.normed volume h)

instance : IsProbabilityMeasure (bumpLaw b) := ⟨by
  rw [bumpLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed (.of_forall b.nonneg_normed),
    b.integral_normed, ENNReal.ofReal_one]⟩

theorem normed_eq_zero {h : V} (hh : h ∉ Metric.closedBall c b.rOut) : b.normed volume h = 0 :=
  image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_normed_eq])

theorem ae_bumpLaw : ∀ᵐ h ∂bumpLaw b, h ∈ Metric.closedBall c b.rOut := by
  have hm : Measurable fun h => ENNReal.ofReal (b.normed volume h) :=
    b.continuous_normed.measurable.ennreal_ofReal
  rw [bumpLaw, ae_withDensity_iff hm]
  refine .of_forall fun h hh => ?_
  by_contra hn
  simp [normed_eq_zero b hn] at hh

theorem integral_bumpLaw (F : V → E) : ∫ h, F h ∂bumpLaw b = ∫ h, b.normed volume h • F h := by
  rw [bumpLaw, integral_withDensity_eq_integral_toReal_smul
    b.continuous_normed.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b.nonneg_normed _)]

/-- The bump rescaled by `δ` and reflected. -/
noncomputable def kern (δ : ℝ) (z : V) : ℝ :=
  (δ ^ finrank ℝ V)⁻¹ * b.normed volume (-(δ⁻¹ • z))

theorem contDiff_kern : ContDiff ℝ ∞ (kern b δ) :=
  contDiff_const.mul ((b.contDiff_normed (n := ⊤)).comp (by fun_prop))

/-- Contraction towards the ball of the bump `b` followed by averaging over the centre. For `x ∈ K`
this is the average of `F ((1 - δ) x + δ h)` over `h`, see `smoothing_eq`; it is written with a
kernel in order to be smooth on all of `V`. -/
noncomputable def smoothing (K : Set V) (δ : ℝ) (F : V → E) (x : V) : E :=
  ∫ y, kern b δ ((1 - δ) • x - y) • K.indicator F y

variable {b} in
theorem kern_eq_zero (hδ : 0 < δ) {y : V}
    (hy : y ∉ (fun h => dil δ h x) '' Metric.closedBall c b.rOut) :
    kern b δ ((1 - δ) • x - y) = 0 := by
  rw [kern, normed_eq_zero, mul_zero]
  refine fun hh => hy ⟨_, hh, ?_⟩
  simp only [dil, smul_neg, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  abel

variable {b} in
theorem isTest_kern (hc : Convex ℝ K) (hb : Metric.closedBall c b.rOut ⊆ interior K) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (hx : x ∈ K) : IsTest (interior K) fun y => kern b δ ((1 - δ) • x - y) := by
  have hS : IsCompact ((fun h => dil δ h x) '' Metric.closedBall c b.rOut) :=
    (isCompact_closedBall _ _).image (by unfold dil; fun_prop)
  refine ⟨(contDiff_kern b).comp (by fun_prop), HasCompactSupport.intro hS
    fun y hy => kern_eq_zero hδ hy, ?_⟩
  refine (closure_minimal (fun y hy => ?_) hS.isClosed).trans ?_
  · by_contra hn
    exact hy (kern_eq_zero hδ hn)
  · rintro _ ⟨h, hh, rfl⟩
    exact hc.combo_self_interior_mem_interior hx (hb hh) (by linarith) hδ (by ring)

theorem hasCompactSupport_kern (hδ : 0 < δ) : HasCompactSupport (kern b δ) := by
  have hS : IsCompact ((fun h : V => -(δ • h)) '' Metric.closedBall c b.rOut) :=
    (isCompact_closedBall _ _).image (by fun_prop)
  refine HasCompactSupport.intro hS fun z hz => ?_
  rw [kern, normed_eq_zero, mul_zero]
  exact fun hh => hz ⟨_, hh, by simp [smul_smul, hδ.ne']⟩

variable {b} in
theorem smoothing_eq (hc : Convex ℝ K) (hb : Metric.closedBall c b.rOut ⊆ interior K) (hδ : 0 < δ)
    (h1 : δ ≤ 1) (hx : x ∈ K) (F : V → E) :
    smoothing b K δ F x = ∫ h, F (dil δ h x) ∂bumpLaw b := by
  have e1 : ∫ h, F (dil δ h x) ∂bumpLaw b =
      ∫ h, b.normed volume (δ⁻¹ • δ • h) • K.indicator F ((1 - δ) • x + δ • h) := by
    rw [integral_bumpLaw]
    refine integral_congr_ae (.of_forall fun h => ?_)
    simp only [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    by_cases hh : h ∈ Metric.closedBall c b.rOut
    · have hm : (1 - δ) • x + δ • h ∈ K := dil_mem hc hδ.le h1 (interior_subset (hb hh)) hx
      rw [indicator_of_mem hm, dil]
    · rw [normed_eq_zero b hh, zero_smul, zero_smul]
  rw [e1, Measure.integral_comp_smul volume
    (fun z => b.normed volume (δ⁻¹ • z) • K.indicator F ((1 - δ) • x + z)) δ,
    abs_of_nonneg (by positivity), smoothing, ← integral_add_left_eq_self _ ((1 - δ) • x),
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [kern, sub_add_cancel_left, smul_neg, neg_neg, smul_smul]

omit [NormedSpace ℝ E] in
theorem integrable_indicator (hm : MeasurableSet K) (h0 : volume K ≠ 0) (ht : volume K ≠ ⊤)
    {F : V → E} (hF : MemLp F 2 (Body.vol K)) : Integrable (K.indicator F) := by
  have : IsProbabilityMeasure (Body.vol K) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 ht
  rw [integrable_indicator_iff hm]
  exact (integrable_smul_measure (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)).1
    (hF.integrable (by norm_num))

theorem integral_vol (hm : MeasurableSet K) (F : V → E) :
    ∫ x, F x ∂Body.vol K = (volume K)⁻¹.toReal • ∫ x, K.indicator F x := by
  rw [Body.vol, ProbabilityTheory.cond, integral_smul_measure, integral_indicator hm]

theorem smoothing_eq_conv (f : V → ℝ) : smoothing b K δ f =
    fun x => (K.indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kern b δ) ((1 - δ) • x) := by
  ext x
  simp only [smoothing, convolution_def, ContinuousLinearMap.mul_apply', smul_eq_mul, mul_comm]

theorem contDiff_smoothing (hδ : 0 < δ) {f : V → ℝ} (hf : Integrable (K.indicator f)) :
    ContDiff ℝ ∞ (smoothing b K δ f) := by
  rw [smoothing_eq_conv]
  exact ((hasCompactSupport_kern b hδ).contDiff_convolution_right (n := ⊤) _
    hf.locallyIntegrable (contDiff_kern b)).comp (contDiff_const_smul _)

theorem fderiv_smoothing (hδ : 0 < δ) {f : V → ℝ} (hf : Integrable (K.indicator f)) (x w : V) :
    fderiv ℝ (smoothing b K δ f) x w =
      (1 - δ) * ∫ y, K.indicator f y * fderiv ℝ (kern b δ) ((1 - δ) • x - y) w := by
  have hk1 : ContDiff ℝ 1 (kern b δ) := (contDiff_kern b).of_le (by simp)
  have hcs := hasCompactSupport_kern b hδ
  have h1 := hcs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hf.locallyIntegrable hk1 ((1 - δ) • x)
  have h0 : HasFDerivAt (fun x : V => (1 - δ) • x) ((1 - δ) • ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).const_smul (1 - δ)
  have h2 := HasFDerivAt.comp x h1 h0
  have e : smoothing b K δ f = (K.indicator f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] kern b δ) ∘
      fun x => (1 - δ) • x := smoothing_eq_conv b f
  have hex := (hcs.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR V) hf.locallyIntegrable
    (hk1.continuous_fderiv one_ne_zero) ((1 - δ) • x)
  rw [e, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, smul_eq_mul]
  congr 1
  rw [convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

variable {b} in
/-- **The gradient of the smoothing.** The weak equation is used once for each `x`, with the kernel
as test function. -/
theorem gradient_smoothing (hm : MeasurableSet K) (h0 : volume K ≠ 0) (ht : volume K ≠ ⊤)
    (hc : Convex ℝ K) (hb : Metric.closedBall c b.rOut ⊆ interior K) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (hx : x ∈ K) {f : V → ℝ} {G : V → V} (h : Body.HasWeakGrad K f G) :
    gradient (smoothing b K δ f) x = (1 - δ) • smoothing b K δ G x := by
  have hT := isTest_kern hc hb hδ h1 hx
  have hf := integrable_indicator hm h0 ht h.memLp
  have hG := integrable_indicator hm h0 ht h.memLp_grad
  refine ext_inner_right ℝ fun w => ?_
  have e0 : ⟪gradient (smoothing b K δ f) x, w⟫ = fderiv ℝ (smoothing b K δ f) x w :=
    InnerProductSpace.toDual_symm_apply
  rw [e0, fderiv_smoothing b hδ hf, real_inner_smul_left]
  congr 1
  have hi : Integrable fun y => kern b δ ((1 - δ) • x - y) • K.indicator G y := by
    obtain ⟨B, hB⟩ := hT.hasCompactSupport.exists_bound_of_continuous hT.contDiff.continuous
    exact hG.bdd_smul B hT.contDiff.continuous.aestronglyMeasurable (.of_forall hB)
  have hd (y : V) : fderiv ℝ (fun y => kern b δ ((1 - δ) • x - y)) y w =
      -fderiv ℝ (kern b δ) ((1 - δ) • x - y) w := by
    have h2 := ((contDiff_kern b (δ := δ)).differentiable (by simp)
      ((1 - δ) • x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub ((1 - δ) • x))
    have h3 : fderiv ℝ (fun y => kern b δ ((1 - δ) • x - y)) y = _ := h2.fderiv
    rw [h3]; simp
  have key := h.integral_eq _ hT.contDiff hT.hasCompactSupport hT.tsupport_subset w
  have hv : (volume K)⁻¹.toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 ht, ENNReal.inv_ne_top.2 h0⟩
  rw [integral_vol hm, integral_vol hm, ← smul_neg] at key
  have key := smul_right_injective ℝ hv key
  rw [smoothing, real_inner_comm, ← integral_inner hi, ← neg_inj, ← integral_neg]
  refine Eq.trans ?_ (key.trans ?_)
  · refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ K <;> simp [hy, hd]
  · congr 1
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ K <;> simp [hy, real_inner_smul_right, real_inner_comm]

end Smoothing

end ReflectedFiber.Neumann
