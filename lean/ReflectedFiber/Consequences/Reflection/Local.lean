module

public import ReflectedFiber.Consequences.Reflection.Cutoff
public import ReflectedFiber.Consequences.Reflection.Green
public import ReflectedFiber.Consequences.Reflection.SmallTime
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local covariance and direction of reflection of the process

`q` is any heat kernel of `div (C ∇)` on `K` with conormal reflection, that is the transition density
of the reflected process. Time is the time of this kernel; there is no factor `1 / 2` in the
generator, so the covariance per unit time is `2 C`.

* `tendsto_interior`: `(P_t f x - f x) / t → div (C ∇ f) x` at interior points, for smooth `f`.
* `tendsto_secondMoment`: `E_x ⟪X_t - x, v⟫ ⟪X_t - x, w⟫ / t → 2 ⟪C v, w⟫` at interior points;
  `tendsto_mean_interior`: there is no drift.
* `tendsto_face`: the first limit at a point of a smooth face, for smooth `f` whose derivative in the
  direction `C n` vanishes on the face near the point.
* `tendsto_mean_sub`, `tendsto_normal_atTop`, `tendsto_direction`: from a point `x₀` of a smooth face
  the mean displacement is `a_t C n + o(t)` with `a_t / t → +∞`, and its direction tends to that of
  `C n`. So the push at the face is infinitely stronger than any drift and points along `+ C n`, with
  `n` the **inward** normal.

These are limits of integrals against `q`. No stochastic differential equation, local time or
Skorokhod decomposition is constructed.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Reflection

open Body Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Smooth functions in the domain of the reflected generator -/

variable [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
  {x x₀ n : V} {f : V → ℝ}

theorem isGenPair_of_interior (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfK : tsupport f ⊆ interior K) :
    IsGenPair K C f (generator C f) := by
  refine ⟨∇ f, hasWeakGrad_of_contDiff hK hi hf, fun v Gv hv => ?_⟩
  have h := integral_inner_of_interior hK hi (contDiff_flux hf C)
    (hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_flux_subset f C))
    ((tsupport_flux_subset f C).trans hfK) hv
  simpa only [form, generator, mul_comm] using h

theorem isGenPair_of_face (hK : IsCompact K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (hn : ‖n‖ = 1) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfK : tsupport f ⊆ faceNhd K x₀ n)
    (hfn : ∀ y, ⟪n, y - x₀⟫ = 0 → fderiv ℝ f y (C n) = 0) :
    IsGenPair K C f (generator C f) := by
  refine ⟨∇ f, hasWeakGrad_of_contDiff hK hi hf, fun v Gv hv => ?_⟩
  have h := integral_inner_of_face hK hi hn (contDiff_flux hf C)
    (hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_flux_subset f C))
    ((tsupport_flux_subset f C).trans hfK)
    (fun y hy => (inner_flux hC.symm f y n).trans (hfn y hy)) hv
  simpa only [form, generator, mul_comm] using h

/-- **The generator in the interior**, for the transition density itself. -/
theorem tendsto_interior (hK : IsCompact K) (hc : Convex ℝ K) (hC : IsPosDef C)
    (hq : IsHeatKernel K C q) (hp : KernelProperties K q) (hx : x ∈ interior K)
    (hf : ContDiff ℝ ∞ f) :
    Tendsto (fun t => (heatOp K q t f x - f x) / t) (𝓝[>] 0) (𝓝 (generator C f x)) := by
  have hi : (interior K).Nonempty := ⟨x, hx⟩
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχs : tsupport χ ⊆ interior K := χ.tsupport_eq.trans_subset hrK
  have hfχ : ContDiff ℝ ∞ fun y => f y * χ y := hf.mul hχ
  have h := tendsto_heatOp_local hK hc hi hC hq hp hf.continuous.continuousOn
    hχ.continuous.continuousOn (fun y _ => χ.le_one)
    (continuous_generator hfχ C).continuousOn (continuous_generator hχ C).continuousOn
    (isGenPair_of_interior hK hi hfχ χ.hasCompactSupport.mul_left
      ((tsupport_mul_subset_right).trans hχs))
    (isGenPair_of_interior hK hi hχ χ.hasCompactSupport hχs) (interior_subset hx)
    χ.eventuallyEq_one.self_of_nhds (generator_one χ.eventuallyEq_one C)
  rwa [generator_congr (g := f) (χ.eventuallyEq_one.mono fun y hy => by simp [hy]) C] at h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem IsSmoothFace.conormal_pos (h : IsSmoothFace K x₀ n) (hC : IsPosDef C) : 0 < ⟪n, C n⟫ := by
  rw [real_inner_comm]
  refine hC.pos n fun h0 => ?_
  have := h.norm_eq_one
  simp [h0] at this

/-- **The generator at a smooth face**, for the transition density itself. The function `f` has to
satisfy the conormal condition on the face near `x₀`. -/
theorem tendsto_face (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hq : IsHeatKernel K C q) (hp : KernelProperties K q)
    (h : IsSmoothFace K x₀ n) (hf : ContDiff ℝ ∞ f)
    (hfn : ∀ᶠ y in 𝓝 x₀, ⟪n, y - x₀⟫ = 0 → fderiv ℝ f y (C n) = 0) :
    Tendsto (fun t => (heatOp K q t f x₀ - f x₀) / t) (𝓝[>] 0) (𝓝 (generator C f x₀)) := by
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1, hχe, hχn⟩ := exists_cutoff (h.conormal_pos hC)
    (inter_mem ((isOpen_faceNhd K x₀ n).mem_nhds h.mem_faceNhd) hfn)
  have hfχ : ContDiff ℝ ∞ fun y => f y * χ y := hf.mul hχ
  have hn' (y : V) (hy : ⟪n, y - x₀⟫ = 0) : fderiv ℝ (fun y => f y * χ y) y (C n) = 0 := by
    rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hχ.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul, hχn y hy, mul_zero, zero_add]
    by_cases hyU : y ∈ tsupport χ
    · rw [(hχU hyU).2 hy, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hyU, zero_mul]
  have hsub : tsupport χ ⊆ faceNhd K x₀ n := hχU.trans inter_subset_left
  have l := tendsto_heatOp_local hK hc hi hC hq hp hf.continuous.continuousOn
    hχ.continuous.continuousOn (fun y _ => hχ1 y)
    (continuous_generator hfχ C).continuousOn (continuous_generator hχ C).continuousOn
    (isGenPair_of_face hK hi hC h.norm_eq_one hfχ hχc.mul_left
      ((tsupport_mul_subset_right).trans hsub) hn')
    (isGenPair_of_face hK hi hC h.norm_eq_one hχ hχc hsub hχn) h.mem hχe.self_of_nhds
    (generator_one hχe C)
  rwa [generator_congr (g := f) (hχe.mono fun y hy => by simp [hy]) C] at l

/-! ### Moments of the displacement -/

/-- The mean displacement `E_x (X_t - x)`. -/
noncomputable def mean (K : Set V) (q : ℝ → V → V → ℝ) (t : ℝ) (x : V) : V :=
  ∫ y, q t x y • (y - x) ∂vol K

theorem inner_mean (hK : IsCompact K) (hi : (interior K).Nonempty) (hq : IsHeatKernel K C q)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ K) (v : V) :
    ⟪mean K q t x, v⟫ = heatOp K q t (fun y => ⟪y - x, v⟫) x := by
  have hc : ContinuousOn (fun y => q t x y • (y - x)) K :=
    (hq.continuousOn_section ht hx).smul (by fun_prop)
  have := isProbabilityMeasure_vol hK hi
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (fun y => q t x y • (y - x)) (vol K) :=
    (hc.aestronglyMeasurable hK.measurableSet).mono_ac Measure.smul_absolutelyContinuous
  have hint : Integrable (fun y => q t x y • (y - x)) (vol K) :=
    Integrable.of_bound hm B ((ae_mem_vol hK).mono hB)
  rw [mean, real_inner_comm, ← integral_inner hint, heatOp]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [inner_smul_right, real_inner_comm]

omit [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_of_inner {ι : Type*} {l : Filter ι} {F : ι → V} {a : V}
    (h : ∀ v, Tendsto (fun i => ⟪F i, v⟫) l (𝓝 ⟪a, v⟫)) : Tendsto F l (𝓝 a) := by
  let b := stdOrthonormalBasis ℝ V
  have e (w : V) : w = ∑ i, ⟪w, b i⟫ • b i := by
    conv_lhs => rw [← b.sum_repr' w]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [e a, funext fun i => e (F i)]
  exact tendsto_finsetSum _ fun i _ => (h (b i)).smul_const _

/-- **The covariance per unit time in the interior is `2 C`.** -/
theorem tendsto_secondMoment (hK : IsCompact K) (hc : Convex ℝ K) (hC : IsPosDef C)
    (hq : IsHeatKernel K C q) (hp : KernelProperties K q) (hx : x ∈ interior K) (v w : V) :
    Tendsto (fun t => heatOp K q t (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) x / t) (𝓝[>] 0)
      (𝓝 (2 * ⟪C v, w⟫)) := by
  have h := tendsto_interior hK hc hC hq hp hx (f := fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫)
    (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).mul
      ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const))
  rw [generator_const_mul, hC.symm w v, real_inner_comm (C v), ← two_mul] at h
  simpa using h

/-- **There is no drift in the interior.** -/
theorem tendsto_mean_interior (hK : IsCompact K) (hc : Convex ℝ K) (hC : IsPosDef C)
    (hq : IsHeatKernel K C q) (hp : KernelProperties K q) (hx : x ∈ interior K) :
    Tendsto (fun t => t⁻¹ • mean K q t x) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_inner fun v => ?_
  have h := tendsto_interior hK hc hC hq hp hx (f := fun y => ⟪y - x, v⟫)
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  rw [generator_inner] at h
  rw [inner_zero_left]
  refine h.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  simp only
  rw [real_inner_smul_left, inner_mean hK ⟨x, hx⟩ hq ht (interior_subset hx), sub_self,
    inner_zero_left, sub_zero, div_eq_inv_mul]

section Face

variable (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
  (hq : IsHeatKernel K C q) (hp : KernelProperties K q) (h : IsSmoothFace K x₀ n)
include hK hc hi hC hq hp h

/-- Up to `o(t)`, the mean displacement from a point of a smooth face is a multiple of `C n`. -/
theorem tendsto_mean_sub :
    Tendsto (fun t => t⁻¹ • (mean K q t x₀ - (⟪n, mean K q t x₀⟫ / ⟪n, C n⟫) • C n)) (𝓝[>] 0)
      (𝓝 0) := by
  have hκ := h.conormal_pos hC
  refine tendsto_of_inner fun v => ?_
  let v' := v - (⟪C n, v⟫ / ⟪n, C n⟫) • n
  have hd (y w : V) : fderiv ℝ (fun y => ⟪y - x₀, v'⟫) y w = ⟪w, v'⟫ := by
    rw [fderiv_inner_apply ℝ (by fun_prop) (differentiableAt_const _)]
    simp [fderiv_sub_const]
  have l := tendsto_face hK hc hi hC hq hp h (f := fun y => ⟪y - x₀, v'⟫)
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const) (.of_forall fun y _ => by
      rw [hd, inner_sub_right, inner_smul_right, real_inner_comm n, div_mul_cancel₀ _ hκ.ne',
        sub_self])
  rw [generator_inner] at l
  rw [inner_zero_left]
  refine l.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  simp only
  rw [← inner_mean hK hi hq ht h.mem, sub_self, inner_zero_left, sub_zero, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, inner_sub_right, inner_smul_right,
    real_inner_comm n (mean K q t x₀)]
  field_simp

/-- The inward component of the mean displacement from a smooth face exceeds every multiple of the
time. -/
theorem tendsto_normal_atTop :
    Tendsto (fun t => ⟪n, mean K q t x₀⟫ / t) (𝓝[>] 0) atTop := by
  have hκ := h.conormal_pos hC
  let φ : V → ℝ := fun y => ⟪y - x₀, n⟫
  have hφ : ContDiff ℝ ∞ φ := (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  have hφn (y : V) : φ y = ⟪n, y - x₀⟫ := real_inner_comm _ _
  refine tendsto_atTop.2 fun M => ?_
  -- a cutoff supported where the height is at most `R`
  obtain ⟨R, hR, hRM⟩ : ∃ R : ℝ, 0 < R ∧ M < 2 * ⟪n, C n⟫ / R := by
    refine ⟨2 * ⟪n, C n⟫ / (|M| + 1), by positivity, ?_⟩
    rw [div_div_cancel₀ (by positivity)]
    linarith [le_abs_self M]
  have hU : {y | |φ y| < R} ∈ 𝓝 x₀ :=
    (isOpen_lt hφ.continuous.abs continuous_const).mem_nhds (by simpa [φ] using hR)
  obtain ⟨χ, hχ, -, hχU, hχ0, hχ1, hχe, hχn⟩ := exists_cutoff hκ hU
  let f : V → ℝ := fun y => φ y * φ y * χ y
  have hf : ContDiff ℝ ∞ f := (hφ.mul hφ).mul hχ
  have l := tendsto_face hK hc hi hC hq hp h hf (.of_forall fun y hy => by
    have hy : φ y = 0 := (hφn y).trans hy
    rw [fderiv_fun_mul ((hφ.mul hφ).differentiable (by simp) y) (hχ.differentiable (by simp) y),
      fderiv_fun_mul (hφ.differentiable (by simp) y) (hφ.differentiable (by simp) y)]
    simp [hy])
  have e0 : f x₀ = 0 := by simp [f, φ]
  have e1 : generator C f x₀ = 2 * ⟪n, C n⟫ := by
    rw [generator_congr (g := fun y => ⟪y - x₀, n⟫ * ⟪y - x₀, n⟫)
      (hχe.mono fun y hy => by simp [f, φ, hy]) C, generator_const_mul, real_inner_comm n]
    ring
  rw [e0, e1] at l
  have l' := l.div_const R
  filter_upwards [l'.eventually (lt_mem_nhds hRM), self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  refine ht.le.trans ?_
  rw [sub_zero, div_right_comm, real_inner_comm, inner_mean hK hi hq ht0 h.mem]
  refine div_le_div_of_nonneg_right ?_ ht0.le
  rw [div_le_iff₀ hR, heatOp, heatOp, ← integral_mul_const]
  refine integral_mono_ae (integrable_heatOp hK hi hq ht0 h.mem hf.continuous.continuousOn)
    ((integrable_heatOp hK hi hq ht0 h.mem hφ.continuous.continuousOn).mul_const R) ?_
  filter_upwards [ae_mem_vol hK] with y hy
  have h1 : 0 ≤ φ y := (hφn y).symm ▸ h.nonneg_of_mem hc hy
  have h2 : f y ≤ φ y * R := by
    by_cases hyU : y ∈ tsupport χ
    · have h3 : φ y ≤ R := (le_abs_self _).trans (hχU hyU).le
      calc φ y * φ y * χ y ≤ φ y * φ y * 1 := by gcongr; exact hχ1 y
        _ ≤ φ y * R := by rw [mul_one]; gcongr
    · simp only [f]
      rw [image_eq_zero_of_notMem_tsupport hyU, mul_zero]
      positivity
  calc q t x₀ y * f y ≤ q t x₀ y * (φ y * R) := by
        gcongr; exact (hp.pos t ht0 x₀ h.mem y hy).le
    _ = _ := by simp only [φ]; ring

/-- **The process is reflected in the direction `C n`.** Started at a point of a smooth face with
inward unit normal `n`, the direction of the mean displacement tends to the direction of `C n` as the
time tends to zero. -/
theorem tendsto_direction :
    Tendsto (fun t => ‖mean K q t x₀‖⁻¹ • mean K q t x₀) (𝓝[>] 0) (𝓝 (‖C n‖⁻¹ • C n)) := by
  have hκ := h.conormal_pos hC
  have hN : C n ≠ 0 := fun h0 => by simp [h0] at hκ
  have h1 := tendsto_mean_sub hK hc hi hC hq hp h
  have h2 : Tendsto (fun t => ⟪n, mean K q t x₀⟫ / t / ⟪n, C n⟫) (𝓝[>] 0) atTop :=
    (tendsto_normal_atTop hK hc hi hC hq hp h).atTop_div_const hκ
  have h3 := (h2.inv_tendsto_atTop.smul h1).const_add (C n)
  rw [smul_zero, add_zero] at h3
  have h4 : ContinuousAt (fun w : V => ‖w‖⁻¹ • w) (C n) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hN)).smul continuousAt_id
  refine (h4.tendsto.comp h3).congr' ?_
  filter_upwards [h2.eventually_gt_atTop 0, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  let a := ⟪n, mean K q t x₀⟫ / t / ⟪n, C n⟫
  have ha : 0 < a := ht
  have e : C n + (fun t => ⟪n, mean K q t x₀⟫ / t / ⟪n, C n⟫)⁻¹ t •
      t⁻¹ • (mean K q t x₀ - (⟪n, mean K q t x₀⟫ / ⟪n, C n⟫) • C n) =
      (a⁻¹ * t⁻¹) • mean K q t x₀ := by
    have : ⟪n, mean K q t x₀⟫ / ⟪n, C n⟫ = t * a := by simp only [a]; field_simp
    rw [this, Pi.inv_apply, smul_smul, smul_sub, smul_smul]
    have h5 : a⁻¹ * t⁻¹ * (t * a) = 1 := by field_simp
    change C n + ((a⁻¹ * t⁻¹) • mean K q t x₀ - (a⁻¹ * t⁻¹ * (t * a)) • C n) = _
    rw [h5, one_smul]
    abel
  have hs : 0 < a⁻¹ * t⁻¹ := by positivity
  simp only [Function.comp_apply]
  rw [e, norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul]
  congr 1
  field_simp

end Face

end ReflectedFiber.Reflection
