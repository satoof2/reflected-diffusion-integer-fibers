module

public import ReflectedFiber.Neumann
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Contractions of a convex body

`dil δ h x = (1 - δ) x + δ h` maps a convex body `K` into itself when `h ∈ K`. It is bounded on
`L²(K)` uniformly for `δ ≤ 1 / 2`, tends to the identity strongly as `δ → 0`, uniformly in `h`, and
for a `C¹` function `g` the norm of `g ∘ dil δ h - g` is at most a multiple of `δ ‖∇g‖`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ReflectedFiber.Neumann

/-! ### Squares of `L²` norms -/

section Squares

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {F : α → E}

theorem eLpNorm_sq (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hF
  simpa using this

theorem ofReal_integral_sq (hF : MemLp F 2 μ) :
    ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂μ) = eLpNorm F 2 μ ^ 2 := by
  have hF' : MemLp F (2 : ℕ) μ := by exact_mod_cast hF
  rw [eLpNorm_sq hF.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hF'.integrable_norm_pow two_ne_zero)
    (.of_forall fun _ => by positivity)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Jensen's inequality for the square. No measurability or integrability is needed. -/
theorem enorm_integral_sq_le [NormedSpace ℝ E] [IsProbabilityMeasure μ] (F : α → E) :
    ‖∫ x, F x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · rw [← eLpNorm_sq hF]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm F).trans ?_
    rw [← eLpNorm_one_eq_lintegral_eNorm hF]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  · rw [integral_non_aestronglyMeasurable hF]
    simp

end Squares

section Dilation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The contraction with ratio `1 - δ` towards the point `h`. -/
def dil (δ : ℝ) (h x : V) : V := (1 - δ) • x + δ • h

@[fun_prop]
theorem continuous_dil : Continuous fun a : ℝ × V × V => dil a.1 a.2.1 a.2.2 := by
  unfold dil; fun_prop

variable {K : Set V} {δ : ℝ} {h x : V}

theorem dil_mem (hc : Convex ℝ K) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hh : h ∈ K) (hx : x ∈ K) :
    dil δ h x ∈ K := hc hx hh (by linarith) h0 (by ring)

theorem norm_dil_sub_le (hK : Bornology.IsBounded K) (h0 : 0 ≤ δ) (hh : h ∈ K) (hx : x ∈ K) :
    ‖dil δ h x - x‖ ≤ δ * Metric.diam K := by
  have : dil δ h x - x = δ • (h - x) := by unfold dil; module
  rw [this, norm_smul, Real.norm_of_nonneg h0, ← dist_eq_norm]
  gcongr
  exact Metric.dist_le_diam_of_mem hK hh hx

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A contraction with ratio at least `1 / 2` towards a point of `K` increases normalized volume by
a factor `2 ^ d` at most. -/
theorem map_dil_le (hK : MeasurableSet K) (hc : Convex ℝ K) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hh : h ∈ K) :
    (Body.vol K).map (dil δ h) ≤ (2 : ℝ≥0∞) ^ finrank ℝ V • Body.vol K := by
  have hm : Measurable (dil δ h) := by unfold dil; fun_prop
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm hs, smul_apply, Body.vol, ProbabilityTheory.cond_apply hK,
    ProbabilityTheory.cond_apply hK, smul_eq_mul, mul_left_comm]
  gcongr
  have h2 : K ∩ dil δ h ⁻¹' s ⊆ ((1 - δ) • ·) ⁻¹' ((· + δ • h) ⁻¹' (K ∩ s)) :=
    fun x hx => ⟨dil_mem hc h0 (by linarith) hh hx.1, hx.2⟩
  refine (measure_mono h2).trans ?_
  rw [Measure.addHaar_preimage_smul _ (by linarith), measure_preimage_add_right]
  gcongr
  have h3 : (0 : ℝ) < 1 - δ := by linarith
  rw [abs_of_nonneg (by positivity), ← inv_pow, ENNReal.ofReal_pow (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_le_comm₀ h3 (by norm_num)]
  linarith

variable (V) in
/-- The bound `2 ^ (d / 2)` for the norm of the composition with a contraction on `L²`. -/
noncomputable def dilC : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ finrank ℝ V) ^ (1 / 2 : ℝ)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem dilC_sq : dilC V ^ 2 = 2 ^ finrank ℝ V := by
  rw [dilC, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem dilC_ne_top : dilC V ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top (by simp))

variable {E : Type*} [NormedAddCommGroup E] {F : V → E}

theorem aestronglyMeasurable_comp_dil (hK : MeasurableSet K) (hc : Convex ℝ K) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) (hh : h ∈ K) (hF : AEStronglyMeasurable F (Body.vol K)) :
    AEStronglyMeasurable (fun x => F (dil δ h x)) (Body.vol K) := by
  have hm : Measurable (dil δ h) := by unfold dil; fun_prop
  exact ((hF.smul_measure _).mono_measure (map_dil_le hK hc h0 h1 hh)).comp_aemeasurable
    hm.aemeasurable

theorem eLpNorm_comp_dil_le (hK : MeasurableSet K) (hc : Convex ℝ K) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 2) (hh : h ∈ K) (hF : AEStronglyMeasurable F (Body.vol K)) :
    eLpNorm (fun x => F (dil δ h x)) 2 (Body.vol K) ≤ dilC V * eLpNorm F 2 (Body.vol K) := by
  have hm : Measurable (dil δ h) := by unfold dil; fun_prop
  have hle := map_dil_le hK hc h0 h1 hh
  have h2 := eLpNorm_map_measure (p := 2) ((hF.smul_measure _).mono_measure hle) hm.aemeasurable
  refine h2.symm.le.trans ((eLpNorm_mono_measure _ hle).trans ?_)
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num), smul_eq_mul, dilC]
  norm_num

/-- **Continuity of contractions in `L²`**, uniformly in the centre. -/
theorem exists_dil_close (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    [NormedSpace ℝ E] (hF : MemLp F 2 (Body.vol K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ h ∈ K,
      eLpNorm (fun x => F (dil δ h x) - F x) 2 (Body.vol K) ≤ ENNReal.ofReal ε := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hM : dilC V + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨dilC_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨g, -, hFg, hg, hgL⟩ := hF.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
    (ε := ENNReal.ofReal (ε / 2) / (dilC V + 1))
    (ENNReal.div_ne_zero.2 ⟨by simpa using hε, hM⟩)
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
  have hD : 0 ≤ Metric.diam K := Metric.diam_nonneg
  refine ⟨min (1 / 2) (r / (Metric.diam K + 1)), by positivity, min_le_left _ _,
    fun δ h0 h1 h hh => ?_⟩
  have h2 : δ ≤ 1 / 2 := h1.trans (min_le_left _ _)
  have h3 : δ * Metric.diam K ≤ r := by
    have := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hm := hK.measurableSet
  have hs := hF.sub hgL
  have hsT := aestronglyMeasurable_comp_dil hm hc h0 h2 hh hs.aestronglyMeasurable
  have hgT := aestronglyMeasurable_comp_dil hm hc h0 h2 hh hgL.aestronglyMeasurable
  have e : (fun x => F (dil δ h x) - F x) =
      ((fun x => (F - g) (dil δ h x)) + (fun x => g (dil δ h x) - g x)) - (F - g) := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
  have hmid : eLpNorm (fun x => g (dil δ h x) - g x) 2 (Body.vol K) ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_le_of_ae_bound (C := ε / 2) (hgT.sub hgL.aestronglyMeasurable) ?_).trans (by simp)
    filter_upwards [Body.ae_mem_vol hK] with x hx
    change ‖g (dil δ h x) - g x‖ ≤ _
    rw [← dist_eq_norm]
    refine hgr _ (dil_mem hc h0 (by linarith) hh hx) _ hx ?_
    rw [dist_eq_norm]
    exact (norm_dil_sub_le hK.isBounded h0 hh hx).trans h3
  rw [e]
  calc _ ≤ eLpNorm (fun x => (F - g) (dil δ h x)) 2 (Body.vol K) +
        eLpNorm (fun x => g (dil δ h x) - g x) 2 (Body.vol K) + eLpNorm (F - g) 2 (Body.vol K) :=
        (eLpNorm_sub_le (by norm_num)).trans
          (by gcongr; exact eLpNorm_add_le (by norm_num))
    _ ≤ dilC V * eLpNorm (F - g) 2 (Body.vol K) + ENNReal.ofReal (ε / 2) +
        eLpNorm (F - g) 2 (Body.vol K) := by
        gcongr
        exact eLpNorm_comp_dil_le hm hc h0 h2 hh hs.aestronglyMeasurable
    _ = (dilC V + 1) * eLpNorm (F - g) 2 (Body.vol K) + ENNReal.ofReal (ε / 2) := by ring
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        gcongr
        exact (mul_le_mul_right hFg _).trans (ENNReal.mul_div_le)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The difference along a contraction is controlled by the gradient: integrate along segments. -/
theorem eLpNorm_dil_sub_le_of_contDiff (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {g : V → ℝ} (hg : ContDiff ℝ 1 g) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hh : h ∈ K) :
    eLpNorm (fun x => g (dil δ h x) - g x) 2 (Body.vol K) ≤
      ENNReal.ofReal (δ * Metric.diam K) * dilC V * eLpNorm (gradient g) 2 (Body.vol K) := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hG : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hP : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hd : Continuous fun a : V × ℝ => dil (a.2 * δ) h a.1 := by unfold dil; fun_prop
  have hs : Continuous (fun x => g (dil δ h x) - g x) := by
    unfold dil; exact (hg.continuous.comp (by fun_prop)).sub hg.continuous
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_sq hs.aestronglyMeasurable]
  have key : ∀ᵐ x ∂Body.vol K, ‖g (dil δ h x) - g x‖ₑ ^ 2 ≤
      ∫⁻ s in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (δ * Metric.diam K) ^ 2 * ‖gradient g (dil (s * δ) h x)‖ₑ ^ 2 := by
    filter_upwards [Body.ae_mem_vol hK] with x hx
    have hder (s : ℝ) : HasDerivAt (fun s : ℝ => g (dil (s * δ) h x))
        ⟪gradient g (dil (s * δ) h x), δ • (h - x)⟫ s := by
      have h3 : HasDerivAt (fun s : ℝ => dil (s * δ) h x) (δ • (h - x)) s := by
        have : (fun s : ℝ => dil (s * δ) h x) = fun s => x + s • δ • (h - x) := by
          ext s; unfold dil; module
        rw [this]
        simpa using ((hasDerivAt_id s).smul_const (δ • (h - x))).const_add x
      have h4 := (hg.differentiable one_ne_zero (dil (s * δ) h x)).hasFDerivAt.comp_hasDerivAt s h3
      have h5 : ⟪gradient g (dil (s * δ) h x), δ • (h - x)⟫ =
          fderiv ℝ g (dil (s * δ) h x) (δ • (h - x)) := InnerProductSpace.toDual_symm_apply
      rw [h5]
      exact h4
    have hcont : Continuous fun s : ℝ => ⟪gradient g (dil (s * δ) h x), δ • (h - x)⟫ := by
      refine (hG.comp ?_).inner continuous_const
      exact hd.comp (continuous_const.prodMk continuous_id)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hder s) (hcont.intervalIntegrable _ _)
    have e0 : dil (0 * δ) h x = x := by unfold dil; module
    rw [one_mul, e0, intervalIntegral.integral_of_le zero_le_one] at hint
    rw [← hint]
    refine (enorm_integral_sq_le _).trans (lintegral_mono fun s => ?_)
    rw [← mul_pow]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((norm_inner_le_norm _ _).trans ?_)
    rw [mul_comm, norm_smul, Real.norm_of_nonneg h0, ← dist_eq_norm]
    gcongr
    exact Metric.dist_le_diam_of_mem hK.isBounded hh hx
  refine (lintegral_mono_ae key).trans ?_
  have hmeas : Measurable fun a : V × ℝ =>
      ENNReal.ofReal (δ * Metric.diam K) ^ 2 * ‖gradient g (dil (a.2 * δ) h a.1)‖ₑ ^ 2 := by
    have := (hG.comp hd).measurable
    fun_prop
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (δ * Metric.diam K) ^ 2 *
      ‖gradient g (dil (s * δ) h x)‖ₑ ^ 2 ∂Body.vol K ≤
      (ENNReal.ofReal (δ * Metric.diam K) * dilC V * eLpNorm (gradient g) 2 (Body.vol K)) ^ 2 := by
    intro s hs
    have hsδ : s * δ ≤ 1 / 2 := by nlinarith [hs.2]
    have hc1 : Continuous fun x => gradient g (dil (s * δ) h x) :=
      hG.comp (hd.comp (continuous_id.prodMk continuous_const))
    rw [lintegral_const_mul _ (by have := hc1.measurable; fun_prop),
      ← eLpNorm_sq hc1.aestronglyMeasurable, mul_assoc, mul_pow]
    gcongr
    exact eLpNorm_comp_dil_le hK.measurableSet hc (mul_nonneg hs.1.le h0) hsδ hh
      hG.aestronglyMeasurable
  refine (setLIntegral_mono' measurableSet_Ioc hb).trans ?_
  simp

end Dilation

end ReflectedFiber.Neumann
