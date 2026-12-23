module

public import ReflectedFiber.NeumannSobolev.Density

/-!
# The Poincaré inequality on a convex body

By density the bound of `Dilation` for differences along contractions holds on `H¹(K)`. The two
halves of the segment from `x` to `y` are contractions with ratio `1 / 2`; integration over `x` and
`y` gives `poincare` with the constant `2 ^ (d - 1) (diam K) ²`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ReflectedFiber.Neumann

section Poincare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {δ : ℝ} {f : V → ℝ} {G : V → V}

/-- For `f ∈ H¹(K)` a contraction moves `f` in `L²` by a multiple of `δ ‖∇f‖`. -/
theorem eLpNorm_dil_sub_le (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : Body.HasWeakGrad K f G) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) {p : V} (hp : p ∈ K) :
    eLpNorm (fun x => f (dil δ p x) - f x) 2 (Body.vol K) ≤
      ENNReal.ofReal (δ * Metric.diam K) * dilC V * eLpNorm G 2 (Body.vol K) := by
  have := Body.isProbabilityMeasure_vol hK hi
  set A := ENNReal.ofReal (δ * Metric.diam K) * dilC V
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top dilC_ne_top
  have hC : A + dilC V + 1 ≠ ⊤ := by finiteness [dilC_ne_top (V := V)]
  have hlim : Tendsto (fun η : ℝ => (A + dilC V + 1) * ENNReal.ofReal η +
      A * eLpNorm G 2 (Body.vol K)) (𝓝[>] 0) (𝓝 (A * eLpNorm G 2 (Body.vol K))) := by
    have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (ENNReal.Tendsto.const_mul h2 (.inr hC)).add_const (A * eLpNorm G 2 (Body.vol K))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨g, hg, e1, e2⟩ := exists_smooth_approx hK hc hi h hη
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hum : AEStronglyMeasurable (fun x => g x - f x) (Body.vol K) :=
    hg.continuous.aestronglyMeasurable.sub h.memLp.aestronglyMeasurable
  have e : (fun x => f (dil δ p x) - f x) = ((fun x => g (dil δ p x) - g x) -
      fun x => (fun x => g x - f x) (dil δ p x)) + fun x => g x - f x := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have eG : gradient g = (fun x => gradient g x - G x) + G := by ext x; simp
  have hgG : eLpNorm (gradient g) 2 (Body.vol K) ≤
      ENNReal.ofReal η + eLpNorm G 2 (Body.vol K) := by
    rw [eG]
    exact (eLpNorm_add_le (by norm_num)).trans (by gcongr)
  rw [e]
  calc _ ≤ eLpNorm (fun x => g (dil δ p x) - g x) 2 (Body.vol K) +
        eLpNorm (fun x => (fun x => g x - f x) (dil δ p x)) 2 (Body.vol K) +
        eLpNorm (fun x => g x - f x) 2 (Body.vol K) :=
        (eLpNorm_add_le (by norm_num)).trans
          (by gcongr; exact eLpNorm_sub_le (by norm_num))
    _ ≤ A * (ENNReal.ofReal η + eLpNorm G 2 (Body.vol K)) + dilC V * ENNReal.ofReal η +
        ENNReal.ofReal η := by
        gcongr
        · exact (eLpNorm_dil_sub_le_of_contDiff hK hc hi hg1 h0 h1 hp).trans (by gcongr)
        · exact (eLpNorm_comp_dil_le hK.measurableSet hc h0 h1 hp hum).trans (by gcongr)
    _ = _ := by ring

theorem lintegral_variance {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (2 * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) =
      ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂μ ∂μ := by
  set m := ∫ y, f y ∂μ
  have hu : MemLp (fun x => f x - m) 2 μ := hf.sub (memLp_const m)
  have hui := hu.integrable (by norm_num)
  have hsq : Integrable (fun x => (f x - m) ^ 2) μ := hu.integrable_sq
  have hz : ∫ x, (f x - m) ∂μ = 0 := by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _)]; simp [m]
  set S := ∫ x, (f x - m) ^ 2 ∂μ
  have h1 (x : α) : ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂μ = ENNReal.ofReal ((f x - m) ^ 2 + S) := by
    have hd : MemLp (fun y => f x - f y) 2 μ := (memLp_const (f x)).sub hf
    rw [← eLpNorm_sq hd.aestronglyMeasurable, ← ofReal_integral_sq hd]
    congr 1
    have e : (fun y => ‖f x - f y‖ ^ 2) =
        fun y => (f x - m) ^ 2 - 2 * (f x - m) * (f y - m) + (f y - m) ^ 2 := by
      ext y; rw [Real.norm_eq_abs, sq_abs]; ring
    have i1 : Integrable (fun y => 2 * (f x - m) * (f y - m)) μ := hui.const_mul _
    have i2 : Integrable (fun y => (f x - m) ^ 2 - 2 * (f x - m) * (f y - m)) μ :=
      (integrable_const _).sub i1
    rw [e, integral_add i2 hsq, integral_sub (integrable_const _) i1, integral_const_mul, hz]
    simp [S]
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  simp only [h1]
  have i3 : Integrable (fun x => (f x - m) ^ 2 + S) μ := hsq.add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun _ => by positivity), integral_add hsq (integrable_const _)]
  congr 1
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem lintegral_symm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {u v : α → α → ℝ≥0∞} {R : ℝ≥0∞} (hu : Measurable fun a : α × α => u a.1 a.2)
    (hR : ∀ᵐ y ∂μ, ∫⁻ x, u x y ∂μ ≤ R) (hv : ∀ x y, v x y ≤ 2 * u x y + 2 * u y x) :
    ∫⁻ x, ∫⁻ y, v x y ∂μ ∂μ ≤ 4 * R := by
  have h1 : ∫⁻ y, ∫⁻ x, u x y ∂μ ∂μ ≤ R := (lintegral_mono_ae hR).trans (by simp)
  have h2 : ∫⁻ x, ∫⁻ y, u x y ∂μ ∂μ ≤ R := by
    rwa [lintegral_lintegral_swap (f := u) hu.aemeasurable]
  have m1 (x : α) : Measurable fun y => 2 * u x y :=
    (hu.comp (measurable_const.prodMk measurable_id)).const_mul 2
  have m2 : Measurable fun x => ∫⁻ y, u x y ∂μ := hu.lintegral_prod_right'
  calc _ ≤ ∫⁻ x, ∫⁻ y, (2 * u x y + 2 * u y x) ∂μ ∂μ :=
        lintegral_mono fun x => lintegral_mono fun y => hv x y
    _ = 2 * ∫⁻ x, ∫⁻ y, u x y ∂μ ∂μ + 2 * ∫⁻ x, ∫⁻ y, u y x ∂μ ∂μ := by
        rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
          ← lintegral_add_left (m2.const_mul 2)]
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left (m1 x), lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * R + 2 * R := by gcongr
    _ = 4 * R := by ring

/-- **Poincaré inequality** on a convex body, with the mean for normalized volume. The two halves of
the segment from `x` to `y` are contractions with ratio `1 / 2`. -/
theorem poincare (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : Body.HasWeakGrad K f G) :
    ∫ x, (f x - ∫ y, f y ∂Body.vol K) ^ 2 ∂Body.vol K ≤
      2 ^ finrank ℝ V / 2 * Metric.diam K ^ 2 * ∫ x, ‖G x‖ ^ 2 ∂Body.vol K := by
  have := Body.isProbabilityMeasure_vol hK hi
  -- a strongly measurable representative
  wlog hf : StronglyMeasurable f generalizing f
  · have hfm := h.memLp.aestronglyMeasurable
    have h2 := this (hasWeakGrad_congr h hfm.ae_eq_mk .rfl) hfm.stronglyMeasurable_mk
    rw [← integral_congr_ae hfm.ae_eq_mk] at h2
    refine (integral_congr_ae ?_).trans_le h2
    filter_upwards [hfm.ae_eq_mk] with x hx
    rw [hx]
  have hD : 0 ≤ Metric.diam K := Metric.diam_nonneg
  have hI : 0 ≤ ∫ x, ‖G x‖ ^ 2 ∂Body.vol K := integral_nonneg fun _ => by positivity
  set R := (ENNReal.ofReal (1 / 2 * Metric.diam K) * dilC V * eLpNorm G 2 (Body.vol K)) ^ 2
    with hR
  have hj : Measurable fun a : V × V => ‖f (dil (1 / 2) a.2 a.1) - f a.1‖ₑ ^ 2 :=
    ((hf.comp_measurable (by unfold dil; fun_prop)).sub
      (hf.comp_measurable measurable_fst)).eNorm.pow_const 2
  have hhalf : ∀ᵐ y ∂Body.vol K, ∫⁻ x, ‖f (dil (1 / 2) y x) - f x‖ₑ ^ 2 ∂Body.vol K ≤ R := by
    filter_upwards [Body.ae_mem_vol hK] with y hy
    have hd : Measurable (dil (1 / 2) y) := by unfold dil; fun_prop
    have hs : AEStronglyMeasurable (fun x => f (dil (1 / 2) y x) - f x) (Body.vol K) :=
      ((hf.comp_measurable hd).sub hf).aestronglyMeasurable
    rw [← eLpNorm_sq hs]
    exact pow_le_pow_left' (eLpNorm_dil_sub_le hK hc hi h (by norm_num) le_rfl hy) 2
  have hpt (x y : V) : ‖f x - f y‖ₑ ^ 2 ≤ 2 * ‖f (dil (1 / 2) y x) - f x‖ₑ ^ 2 +
      2 * ‖f (dil (1 / 2) x y) - f y‖ₑ ^ 2 := by
    have hs : dil (1 / 2) x y = dil (1 / 2) y x := by unfold dil; module
    rw [hs, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f (dil (1 / 2) y x) - f x + (f (dil (1 / 2) y x) - f y))]
  have hdouble : ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂Body.vol K ∂Body.vol K ≤ 4 * R :=
    lintegral_symm_le hj hhalf hpt
  rw [← lintegral_variance h.memLp] at hdouble
  have hR' : 4 * R = ENNReal.ofReal
      (2 ^ finrank ℝ V * Metric.diam K ^ 2 * ∫ x, ‖G x‖ ^ 2 ∂Body.vol K) := by
    rw [hR, mul_pow, mul_pow, dilC_sq, ← ofReal_integral_sq h.memLp_grad,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hR', ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdouble
  linarith

/-- Functions in `H¹(K)` with vanishing gradient are constant. -/
theorem ae_eq_const_of_grad_eq_zero (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : Body.HasWeakGrad K f G) (hG : G =ᵐ[Body.vol K] 0) :
    f =ᵐ[Body.vol K] fun _ => ∫ y, f y ∂Body.vol K := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hz : ∫ x, ‖G x‖ ^ 2 ∂Body.vol K = 0 :=
    integral_eq_zero_of_ae (hG.mono fun x hx => by simp [hx])
  have hp := poincare hK hc hi h
  rw [hz, mul_zero] at hp
  have hu : MemLp (fun x => f x - ∫ y, f y ∂Body.vol K) 2 (Body.vol K) :=
    h.memLp.sub (memLp_const _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu.integrable_sq).1
    (hp.antisymm (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [h1] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

end Poincare

end ReflectedFiber.Neumann
