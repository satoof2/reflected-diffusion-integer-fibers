module

public import ReflectedFiber.Contracts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dilation of the limiting problem

"Which scale should be used?" in `paper/consequences.tex`, for the reflected diffusion on a body.
The map `x ↦ a • x` sends `a⁻¹ • K` onto `K` and normalized volume to normalized volume. Pulling
back along it multiplies weak gradients by `a`, hence the form and the eigenvalues by `a²`, and
divides times by `a²`. The coefficient `C` does not change.

The transport of the heat kernel and of the spectrum holds for every set `K`. Compactness,
convexity, nonempty interior and positive definiteness are used only in `bodyScaling`, where an
arbitrary second heat kernel has to agree with the transported one.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal Pointwise

namespace ReflectedFiber.Scaling

open Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem smul_inv_smul_set {a : ℝ} (ha : a ≠ 0) (K : Set V) : (a⁻¹)⁻¹ • a⁻¹ • K = K := by
  rw [smul_smul, inv_mul_cancel₀ (inv_ne_zero ha), one_smul]

theorem mem_inv_smul {a : ℝ} (ha : a ≠ 0) {K : Set V} {x : V} : x ∈ a⁻¹ • K ↔ a • x ∈ K :=
  mem_inv_smul_set_iff₀ ha K x

theorem inv_smul_mem (a : ℝ) {K : Set V} {x : V} (hx : x ∈ K) :
    a⁻¹ • x ∈ a⁻¹ • K := smul_mem_smul_set hx

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {K : Set V} {C : V →L[ℝ] V} {a : ℝ}

/-- The dilation preserves normalized volume. Nothing is required of `K`. -/
theorem measurePreserving (ha : a ≠ 0) (K : Set V) :
    MeasurePreserving (fun x : V => a • x) (vol (a⁻¹ • K)) (vol K) := by
  have he : MeasurableEmbedding (fun x : V => a • x) :=
    (Homeomorph.smulOfNeZero a ha).measurableEmbedding
  refine ⟨he.measurable, ?_⟩
  have hs : a⁻¹ • K = (fun x : V => a • x) ⁻¹' K := by ext x; exact mem_inv_smul ha
  have hc : ENNReal.ofReal |(a ^ finrank ℝ V)⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (pow_ne_zero _ ha)))).ne'
  rw [vol, vol, ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.map_smul _ he.measurable.aemeasurable, hs,
    ← he.restrict_map, Measure.map_addHaar_smul _ ha, Measure.restrict_smul, smul_smul,
    Measure.addHaar_preimage_smul _ ha, ENNReal.mul_inv (.inl hc) (.inl ENNReal.ofReal_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]

theorem integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ha : a ≠ 0)
    (f : V → E) : ∫ x, f (a • x) ∂vol (a⁻¹ • K) = ∫ x, f x ∂vol K :=
  (measurePreserving ha K).integral_comp
    (Homeomorph.smulOfNeZero a ha).measurableEmbedding f

/-- The chain rule for weak gradients. -/
theorem hasWeakGrad_smul (ha : a ≠ 0) {f : V → ℝ} {G : V → V} (h : HasWeakGrad K f G) :
    HasWeakGrad (a⁻¹ • K) (fun x => f (a • x)) (fun x => a • G (a • x)) := by
  refine ⟨h.memLp.comp_measurePreserving (measurePreserving ha K),
    (h.memLp_grad.comp_measurePreserving (measurePreserving ha K)).const_smul a,
    fun φ h1 h2 h3 w => ?_⟩
  set ψ : V → ℝ := fun x => φ (a⁻¹ • x) with hψ
  have hφ (x : V) : φ x = ψ (a • x) := by simp [hψ, smul_smul, ha]
  have hd (x : V) : fderiv ℝ φ x w = a * fderiv ℝ ψ (a • x) w := by
    have := fderiv_comp_smul (𝕜 := ℝ) (f := φ) (x := a • x) a⁻¹
    rw [hψ, this, smul_smul, inv_mul_cancel₀ ha, one_smul]
    simp [ha]
  have hsupp : tsupport ψ ⊆ interior K := fun x hx => by
    have := h3 (tsupport_comp_subset_preimage φ (f := fun x : V => a⁻¹ • x) (by fun_prop) hx)
    rw [interior_smul₀ (inv_ne_zero ha)] at this
    exact (smul_mem_smul_set_iff₀ (inv_ne_zero ha) _ _).1 this
  have key := h.integral_eq ψ (h1.comp (contDiff_const_smul _)) (h2.comp_smul (inv_ne_zero ha))
    hsupp w
  calc ∫ x, f (a • x) * fderiv ℝ φ x w ∂vol (a⁻¹ • K)
      = ∫ x, f (a • x) * (a * fderiv ℝ ψ (a • x) w) ∂vol (a⁻¹ • K) := by simp only [hd]
    _ = ∫ x, a * (f x * fderiv ℝ ψ x w) ∂vol K := by
        rw [integral_smul ha fun y => f y * (a * fderiv ℝ ψ y w)]
        exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)
    _ = -∫ x, ψ x * ⟪a • G x, w⟫ ∂vol K := by
        rw [integral_const_mul, key, mul_neg, ← integral_const_mul]
        simp only [real_inner_smul_left, mul_left_comm]
    _ = -∫ x, φ x * ⟪a • G (a • x), w⟫ ∂vol (a⁻¹ • K) := by
        rw [← integral_smul ha fun y => ψ y * ⟪a • G y, w⟫]
        simp only [hφ]

/-- The inverse of `hasWeakGrad_smul`. -/
theorem hasWeakGrad_inv_smul (ha : a ≠ 0) {f : V → ℝ} {G : V → V}
    (h : HasWeakGrad (a⁻¹ • K) f G) :
    HasWeakGrad K (fun x => f (a⁻¹ • x)) (fun x => a⁻¹ • G (a⁻¹ • x)) := by
  have := hasWeakGrad_smul (inv_ne_zero ha) h
  rwa [smul_inv_smul_set ha] at this

/-- The form is multiplied by `a²`: one factor `a` for each gradient. -/
theorem form_smul (ha : a ≠ 0) (G G' : V → V) :
    form (a⁻¹ • K) C (fun x => a • G (a • x)) G' =
      a ^ 2 * form K C G (fun x => a⁻¹ • G' (a⁻¹ • x)) := by
  rw [form, form, ← integral_const_mul,
    ← integral_smul ha fun y => a ^ 2 * ⟪C (G y), a⁻¹ • G' (a⁻¹ • y)⟫]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_smul,
    inv_mul_cancel₀ ha, one_smul]
  field_simp

/-- The heat kernel of the dilated body: `(t, x, y) ↦ q (a² t) (a x) (a y)`. It is a density
relative to normalized volume, so no Jacobian appears. -/
def scaledKernel (a : ℝ) (q : ℝ → V → V → ℝ) : ℝ → V → V → ℝ :=
  fun t x y => q (a ^ 2 * t) (a • x) (a • y)

theorem heatOp_smul (ha : a ≠ 0) (q : ℝ → V → V → ℝ) (t : ℝ) (f : V → ℝ) (x : V) :
    heatOp (a⁻¹ • K) (scaledKernel a q) t f x =
      heatOp K q (a ^ 2 * t) (fun y => f (a⁻¹ • y)) (a • x) := by
  rw [heatOp, heatOp, ← integral_smul ha fun y => q (a ^ 2 * t) (a • x) y * f (a⁻¹ • y)]
  simp only [scaledKernel, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- Dilation carries a heat kernel of `(K, C)` to one of `(a⁻¹ K, C)`, with the same coefficient. -/
theorem isHeatKernel_smul (ha : 0 < a) {q : ℝ → V → V → ℝ} (h : IsHeatKernel K C q) :
    IsHeatKernel (a⁻¹ • K) C (scaledKernel a q) := by
  have ha0 := ha.ne'
  have ha2 : 0 < a ^ 2 := by positivity
  have hf' {f : V → ℝ} (hf : ContinuousOn f (a⁻¹ • K)) : ContinuousOn (fun y => f (a⁻¹ • y)) K :=
    hf.comp (by fun_prop) fun x hx => inv_smul_mem a hx
  refine ⟨?_, fun f hf => ?_, fun f hf => ?_⟩
  · refine h.continuousOn.comp (f := fun b : ℝ × V × V => (a ^ 2 * b.1, a • b.2.1, a • b.2.2))
      (by fun_prop) fun b hb => ⟨mul_pos ha2 hb.1, ?_, ?_⟩
    · exact (mem_inv_smul ha0).1 hb.2.1
    · exact (mem_inv_smul ha0).1 hb.2.2
  · obtain ⟨G, hG, hd⟩ := h.weak _ (hf' hf)
    refine ⟨fun t x => a • G (a ^ 2 * t) (a • x), fun t ht => ?_, fun v Gv hv t ht => ?_⟩
    · have e : heatOp (a⁻¹ • K) (scaledKernel a q) t f =
          fun x => heatOp K q (a ^ 2 * t) (fun y => f (a⁻¹ • y)) (a • x) :=
        funext (heatOp_smul ha0 q t f)
      rw [e]
      exact hasWeakGrad_smul ha0 (hG _ (mul_pos ha2 ht))
    · have e (s : ℝ) : ∫ x, heatOp (a⁻¹ • K) (scaledKernel a q) s f x * v x ∂vol (a⁻¹ • K) =
          ∫ x, heatOp K q (a ^ 2 * s) (fun y => f (a⁻¹ • y)) x * v (a⁻¹ • x) ∂vol K := by
        rw [← integral_smul ha0 fun y =>
          heatOp K q (a ^ 2 * s) (fun y => f (a⁻¹ • y)) y * v (a⁻¹ • y)]
        simp only [heatOp_smul ha0, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      simp only [e]
      have h1 := hd _ _ (hasWeakGrad_inv_smul ha0 hv) (a ^ 2 * t) (mul_pos ha2 ht)
      have h2 := h1.comp t ((hasDerivAt_id t).const_mul (a ^ 2))
      refine h2.congr_deriv ?_
      rw [form_smul ha0]
      ring
  · have ht : Tendsto (fun t : ℝ => a ^ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => a ^ 2 * t) (𝓝 0) (𝓝 (a ^ 2 * 0)) :=
          (continuous_const_mul (a ^ 2)).tendsto 0
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha2 ht
    refine ((h.initial _ (hf' hf)).comp ht).congr fun t => ?_
    rw [Function.comp_apply, ← integral_smul ha0 fun y =>
      (heatOp K q (a ^ 2 * t) (fun y => f (a⁻¹ • y)) y - f (a⁻¹ • y)) ^ 2]
    simp only [heatOp_smul ha0, smul_smul, inv_mul_cancel₀ ha0, one_smul]

theorem tv_smul (ha : a ≠ 0) (q : ℝ → V → V → ℝ) (t : ℝ) (x : V) :
    tv (a⁻¹ • K) (scaledKernel a q) t x = tv K q (a ^ 2 * t) (a • x) := by
  rw [tv, tv, ← integral_smul ha fun y => |q (a ^ 2 * t) (a • x) y - 1|]
  rfl

theorem worstTV_smul (ha : a ≠ 0) (q : ℝ → V → V → ℝ) (t : ℝ) :
    worstTV (a⁻¹ • K) (scaledKernel a q) t = worstTV K q (a ^ 2 * t) := by
  let e : (a⁻¹ • K : Set V) ≃ K :=
    { toFun := fun x => ⟨a • (x : V), (mem_inv_smul ha).1 x.2⟩
      invFun := fun x => ⟨a⁻¹ • (x : V), inv_smul_mem a x.2⟩
      left_inv := fun x => by simp [smul_smul, ha]
      right_inv := fun x => by simp [smul_smul, ha] }
  rw [worstTV, worstTV]
  exact e.iSup_congr fun x => (tv_smul ha q t x).symm

/-- Rescaling the time by `a²` divides the first passage time by `a²`. -/
theorem sInf_scaled (ha : 0 < a) (d : ℝ → ℝ) (ε : ℝ) :
    sInf {t | 0 < t ∧ d (a ^ 2 * t) ≤ ε} = sInf {t | 0 < t ∧ d t ≤ ε} / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hs : {t | 0 < t ∧ d (a ^ 2 * t) ≤ ε} = (a ^ 2)⁻¹ • {t | 0 < t ∧ d t ≤ ε} := by
    ext t
    rw [mem_inv_smul_set_iff₀ ha2.ne']
    simp only [mem_ofPred_eq, smul_eq_mul, mul_pos_iff_of_pos_left ha2]
  rw [hs, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul, inv_mul_eq_div]

/-- **Times are divided by `a²`**, for the transported kernel and every accuracy. -/
theorem mixTime_smul (ha : 0 < a) (q : ℝ → V → V → ℝ) (ε : ℝ) :
    mixTime (a⁻¹ • K) (scaledKernel a q) ε = mixTime K q ε / a ^ 2 := by
  simp only [mixTime, worstTV_smul ha.ne']
  exact sInf_scaled ha _ ε

/-- The same for the mixing time from a fixed start `x`, which moves to `a⁻¹ x`. -/
theorem mixTimeFrom_smul (ha : 0 < a) (q : ℝ → V → V → ℝ) (x : V) (ε : ℝ) :
    mixTimeFrom (a⁻¹ • K) (scaledKernel a q) (a⁻¹ • x) ε = mixTimeFrom K q x ε / a ^ 2 := by
  simp only [mixTimeFrom, tv_smul ha.ne', smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  exact sInf_scaled ha (fun t => tv K q t x) ε

/-- **Eigenvalues are multiplied by `a²`.** Nothing is required of `K` and `C`. -/
theorem isSpectrum_smul (ha : 0 < a) {β : ℕ → ℝ} {u : ℕ → V → ℝ} (h : IsSpectrum K C β u) :
    IsSpectrum (a⁻¹ • K) C (fun i => a ^ 2 * β i) fun i x => u i (a • x) := by
  have ha0 := ha.ne'
  have ha2 : 0 < a ^ 2 := by positivity
  refine ⟨h.mono.const_mul ha2.le, h.tendsto.const_mul_atTop ha2, fun i => ?_, fun i => ?_,
    fun i j => ?_, fun f hf h0 => ?_⟩
  · exact (h.continuousOn i).comp (by fun_prop) fun x hx => (mem_inv_smul ha0).1 hx
  · obtain ⟨G, hG, hv⟩ := h.eigen i
    refine ⟨fun x => a • G (a • x), hasWeakGrad_smul ha0 hG, fun v Gv h' => ?_⟩
    rw [form_smul ha0, hv _ _ (hasWeakGrad_inv_smul ha0 h'),
      ← integral_smul ha0 fun y => u i y * v (a⁻¹ • y)]
    simp only [smul_smul, inv_mul_cancel₀ ha0, one_smul, mul_assoc]
  · exact (integral_smul ha0 fun y => u i y * u j y).trans (h.orthonormal i j)
  · have hp := measurePreserving (inv_ne_zero ha0) (a⁻¹ • K)
    rw [smul_inv_smul_set ha0] at hp
    have h1 := h.complete (fun x => f (a⁻¹ • x)) (hf.comp_measurePreserving hp) fun i => by
      rw [← h0 i, ← integral_smul ha0 fun y => f (a⁻¹ • y) * u i y]
      simp only [smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have h2 := (measurePreserving ha0 K).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with x hx
    simpa [smul_smul, ha0] using hx

/-! ### Uniqueness of the second kernel -/

/-- On a convex body the mixing time does not depend on the choice of the heat kernel. -/
theorem mixTime_congr (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) {q q' : ℝ → V → V → ℝ} (h : IsHeatKernel K C q) (h' : IsHeatKernel K C q')
    (ε : ℝ) : mixTime K q ε = mixTime K q' ε := by
  have key (t : ℝ) (ht : 0 < t) : worstTV K q t = worstTV K q' t := by
    refine iSup_congr fun x => ?_
    rw [tv, tv]
    congr 1
    refine integral_congr_ae ((ae_mem_vol hK).mono fun y hy => ?_)
    simp only [h.eq hK hc hi hC h' ht x.2 hy]
  rw [mixTime, mixTime]
  congr 1
  ext t
  exact and_congr_right fun ht => by rw [key t ht]

/-- **Change of scale for the limiting problem**: `Contract.BodyScaling` for a compact convex body
with nonempty interior and a symmetric positive definite coefficient. Without conditions on `K` a
heat kernel is not determined at points of `K` that carry no volume, and the comparison of two
arbitrary kernels is not justified. -/
theorem bodyScaling (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) : Contract.BodyScaling K C := by
  intro a ha
  refine ⟨fun q q' hq hq' ε _ _ => ?_, fun β u h => isSpectrum_smul ha h⟩
  have ha0 := inv_ne_zero ha.ne'
  rw [← mixTime_smul ha, mixTime_congr (hK.smul a⁻¹) (hc.smul a⁻¹) ?_ hC hq'
    (isHeatKernel_smul ha hq)]
  rw [interior_smul₀ ha0]
  exact hi.smul_set

end ReflectedFiber.Scaling
