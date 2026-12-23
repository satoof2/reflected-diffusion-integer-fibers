module

public import ReflectedFiber.NeumannSobolev.Smoothing

/-!
# Smooth functions are dense in `H¹(K)`

The smoothing of `F` differs from `F` in `L²(K)` by at most the supremum over `h ∈ K` of the norms of
`F ∘ dil δ h - F`. Applied to `f` and to its weak gradient this gives density without any boundary
condition: `exists_smooth_approx` and `smoothDense`, the statement `Contract.SmoothDense`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ReflectedFiber.Neumann

section Density

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : V} {b : ContDiffBump c} {K : Set V} {δ : ℝ}

theorem aestronglyMeasurable_smoothing (hK : IsCompact K) (hc : Convex ℝ K)
    (hb : Metric.closedBall c b.rOut ⊆ interior K) (hδ : 0 < δ) (h1 : δ ≤ 1) {F : V → E}
    (hF : StronglyMeasurable F) : AEStronglyMeasurable (smoothing b K δ F) (Body.vol K) := by
  have hj : StronglyMeasurable fun a : V × V => F (dil δ a.2 a.1) :=
    hF.comp_measurable (by unfold dil; fun_prop)
  refine (hj.integral_prod_right' (ν := bumpLaw b)).aestronglyMeasurable.congr ?_
  filter_upwards [Body.ae_mem_vol hK] with x hx using (smoothing_eq hc hb hδ h1 hx F).symm

/-- Smoothing moves `F` in `L²` by no more than the contractions of which it is an average. -/
theorem eLpNorm_smoothing_sub_le [CompleteSpace E] (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hb : Metric.closedBall c b.rOut ⊆ interior K) (hδ : 0 < δ) (h1 : δ ≤ 1) {F : V → E}
    (hF : StronglyMeasurable F) {M : ℝ≥0∞}
    (hM : ∀ h ∈ K, eLpNorm (fun x => F (dil δ h x) - F x) 2 (Body.vol K) ≤ M) :
    eLpNorm (fun x => smoothing b K δ F x - F x) 2 (Body.vol K) ≤ M := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hj : StronglyMeasurable fun a : V × V => F (dil δ a.2 a.1) - F a.1 :=
    (hF.comp_measurable (by unfold dil; fun_prop)).sub (hF.comp_measurable measurable_fst)
  have hsec (x : V) : StronglyMeasurable fun h => F (dil δ h x) - F x :=
    hj.comp_measurable (measurable_const.prodMk measurable_id)
  have hsec' (h : V) : StronglyMeasurable fun x => F (dil δ h x) - F x :=
    hj.comp_measurable (measurable_id.prodMk measurable_const)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  have hs : AEStronglyMeasurable (fun x => smoothing b K δ F x - F x) (Body.vol K) :=
    (aestronglyMeasurable_smoothing hK hc hb hδ h1 hF).sub hF.aestronglyMeasurable
  rw [eLpNorm_sq hs]
  have key : ∀ᵐ x ∂Body.vol K, ‖smoothing b K δ F x - F x‖ₑ ^ 2 ≤
      ∫⁻ h, ‖F (dil δ h x) - F x‖ₑ ^ 2 ∂bumpLaw b := by
    filter_upwards [Body.ae_mem_vol hK] with x hx
    rw [smoothing_eq hc hb hδ h1 hx]
    by_cases hfin : ∫⁻ h, ‖F (dil δ h x) - F x‖ₑ ^ 2 ∂bumpLaw b = ⊤
    · rw [hfin]; exact le_top
    · have hu : MemLp (fun h => F (dil δ h x) - F x) 2 (bumpLaw b) := by
        change eLpNorm _ 2 _ < ⊤
        refine lt_top_iff_ne_top.2 fun h => hfin ?_
        rw [← eLpNorm_sq (hsec x).aestronglyMeasurable, h]
        simp
      have hint : Integrable (fun h => F (dil δ h x)) (bumpLaw b) := by
        refine ((hu.integrable (by norm_num)).add (integrable_const (F x))).congr ?_
        exact .of_forall fun h => sub_add_cancel _ _
      have e : ∫ h, F (dil δ h x) ∂bumpLaw b - F x =
          ∫ h, (F (dil δ h x) - F x) ∂bumpLaw b := by
        rw [integral_sub hint (integrable_const _)]; simp
      rw [e]
      exact enorm_integral_sq_le _
  refine (lintegral_mono_ae key).trans ?_
  have hmeas : Measurable fun a : V × V => ‖F (dil δ a.2 a.1) - F a.1‖ₑ ^ 2 :=
    hj.eNorm.pow_const 2
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc _ ≤ ∫⁻ _, M ^ 2 ∂bumpLaw b := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_bumpLaw b] with h hh
        rw [← eLpNorm_sq (hsec' h).aestronglyMeasurable]
        gcongr
        exact hM h (interior_subset (hb hh))
    _ = M ^ 2 := by simp

theorem hasWeakGrad_congr {f f' : V → ℝ} {G G' : V → V} (h : Body.HasWeakGrad K f G)
    (hf : f =ᵐ[Body.vol K] f') (hG : G =ᵐ[Body.vol K] G') : Body.HasWeakGrad K f' G' where
  memLp := (memLp_congr_ae hf).1 h.memLp
  memLp_grad := (memLp_congr_ae hG).1 h.memLp_grad
  integral_eq φ h1 h2 h3 w := by
    have e1 : ∫ x, f' x * fderiv ℝ φ x w ∂Body.vol K = ∫ x, f x * fderiv ℝ φ x w ∂Body.vol K :=
      integral_congr_ae (hf.mono fun x hx => by simp only [hx])
    have e2 : ∫ x, φ x * ⟪G' x, w⟫ ∂Body.vol K = ∫ x, φ x * ⟪G x, w⟫ ∂Body.vol K :=
      integral_congr_ae (hG.mono fun x hx => by simp only [hx])
    rw [e1, e2, h.integral_eq φ h1 h2 h3 w]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A nonempty open set contains the closed support ball of a bump. -/
theorem exists_bump {U : Set V} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ (c : V) (b : ContDiffBump c), Metric.closedBall c b.rOut ⊆ U := by
  obtain ⟨c, hc⟩ := hn
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc)
  exact ⟨c, ⟨r / 2, r, half_pos hr, half_lt_self hr⟩, h⟩

/-- **Smooth functions on `V` are dense in `H¹(K)`**, in terms of `L²` norms. -/
theorem exists_smooth_approx (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {f : V → ℝ} {G : V → V} (h : Body.HasWeakGrad K f G) {η : ℝ} (hη : 0 < η) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧
      eLpNorm (fun x => g x - f x) 2 (Body.vol K) ≤ ENNReal.ofReal η ∧
      eLpNorm (fun x => gradient g x - G x) 2 (Body.vol K) ≤ ENNReal.ofReal η := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hv0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hi).ne'
  have hvt : volume K ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨c, b, hb⟩ := exists_bump isOpen_interior hi
  have hfm := h.memLp.aestronglyMeasurable
  have hGm := h.memLp_grad.aestronglyMeasurable
  set f' := hfm.mk f
  set G' := hGm.mk G
  have h' : Body.HasWeakGrad K f' G' := hasWeakGrad_congr h hfm.ae_eq_mk hGm.ae_eq_mk
  obtain ⟨δ₁, p1, q1, H1⟩ := exists_dil_close hK hc hi h'.memLp hη
  obtain ⟨δ₂, p2, q2, H2⟩ := exists_dil_close hK hc hi h'.memLp_grad (half_pos hη)
  set N := (eLpNorm G' 2 (Body.vol K)).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hNe : eLpNorm G' 2 (Body.vol K) = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal h'.memLp_grad.eLpNorm_ne_top).symm
  set δ := min (min δ₁ δ₂) (η / 2 / (N + 1))
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ * N ≤ η / 2 := by
    have h3 : δ ≤ η / 2 / (N + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have E1 := eLpNorm_smoothing_sub_le hK hc hi hb hδ hδ1 hfm.stronglyMeasurable_mk
    (H1 δ hδ.le d1)
  have E2 := eLpNorm_smoothing_sub_le hK hc hi hb hδ hδ1 hGm.stronglyMeasurable_mk
    (H2 δ hδ.le d2)
  refine ⟨smoothing b K δ f',
    contDiff_smoothing b hδ (integrable_indicator hK.measurableSet hv0 hvt h'.memLp), ?_, ?_⟩
  · refine (eLpNorm_congr_ae ?_).trans_le E1
    filter_upwards [hfm.ae_eq_mk] with x hx
    rw [hx]
  · have e : (fun x => gradient (smoothing b K δ f') x - G x) =ᵐ[Body.vol K]
        (1 - δ) • (fun x => smoothing b K δ G' x - G' x) - δ • G' := by
      filter_upwards [hGm.ae_eq_mk, Body.ae_mem_vol hK] with x hx hxK
      rw [hx, gradient_smoothing hK.measurableSet hv0 hvt hc hb hδ hδ1 hxK h']
      simp only [Pi.sub_apply, Pi.smul_apply]
      module
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, hNe]
    have a1 : ‖1 - δ‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by linarith), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have a2 : ‖δ‖ₑ * ENNReal.ofReal N ≤ ENNReal.ofReal (η / 2) := by
      rw [← ofReal_norm, Real.norm_of_nonneg hδ.le, ← ENNReal.ofReal_mul hδ.le]
      exact ENNReal.ofReal_le_ofReal d3
    calc _ ≤ 1 * ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          add_le_add (mul_le_mul' a1 E2) a2
      _ = ENNReal.ofReal η := by
          rw [one_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

omit [NormedSpace ℝ E] in
theorem integral_sq_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → E}
    {η : ℝ} (hη : 0 ≤ η) (h : eLpNorm F 2 μ ≤ ENNReal.ofReal η) : ∫ x, ‖F x‖ ^ 2 ∂μ ≤ η ^ 2 := by
  have hF : MemLp F 2 μ := h.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_sq hF,
    ENNReal.ofReal_pow hη]
  gcongr

/-- **`Contract.SmoothDense`** for every compact convex body. -/
theorem smoothDense (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Contract.SmoothDense K := by
  intro f G h ε hε
  have hη : 0 < min 1 (ε / 3) := by positivity
  obtain ⟨g, hg, h1, h2⟩ := exists_smooth_approx hK hc hi h hη
  refine ⟨g, hg, ?_⟩
  have h3 := integral_sq_le_of_eLpNorm_le hη.le h1
  have h4 := integral_sq_le_of_eLpNorm_le hη.le h2
  simp only [Real.norm_eq_abs, sq_abs] at h3
  have h5 : min 1 (ε / 3) ^ 2 ≤ ε / 3 := by
    nlinarith [min_le_left 1 (ε / 3), min_le_right 1 (ε / 3)]
  linarith

end Density

end ReflectedFiber.Neumann
