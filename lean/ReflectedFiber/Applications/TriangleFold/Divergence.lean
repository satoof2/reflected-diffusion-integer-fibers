module

public import ReflectedFiber.Applications.TriangleFold.Geometry
public import ReflectedFiber.NeumannSobolev.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import ReflectedFiber.Applications.TriangleFold.Torus

/-!
# Integration by parts on the triangle

`div_tri`: for a `C¹` vector field on the plane whose normal component vanishes on the three edges
of the triangle, integration by parts against every element of `H¹(tri)` has no boundary term.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

theorem integral_triP {f : P → ℝ} (hf : Continuous f) :
    ∫ p in triP, f p = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..(1 - a), f (a, b) := by
  have hi : IntegrableOn f triP := hf.continuousOn.integrableOn_compact isCompact_triP
  have hm : MeasurableSet triP := isClosed_triP.measurableSet
  rw [← integral_indicator hm]
  have hi' : Integrable (triP.indicator f) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff hm).2 hi
  refine (integral_prod _ hi').trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ha, intervalIntegral.integral_of_le (by linarith [ha.2]),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun b => ?_)
    dsimp only
    by_cases hb : b ∈ Icc (0 : ℝ) (1 - a)
    · rw [indicator_of_mem hb, indicator_of_mem]
      exact ⟨ha.1, hb.1, by linarith [hb.2]⟩
    · rw [indicator_of_notMem hb, indicator_of_notMem]
      rintro ⟨-, h2, h3⟩
      dsimp only at h2 h3
      exact hb ⟨h2, by linarith⟩
  · rw [indicator_of_notMem ha]
    refine integral_eq_zero_of_ae (.of_forall fun b => ?_)
    refine indicator_of_notMem ?_ _
    rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    exact ha ⟨h1, by linarith⟩

theorem integral_triP_swap (f : P → ℝ) :
    ∫ p in triP, f p = ∫ p in triP, f (p.2, p.1) := by
  have h : MeasurePreserving (MeasurableEquiv.prodComm : P ≃ᵐ P) volume volume :=
    Measure.measurePreserving_swap
  rw [← h.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f triP]
  have e : (MeasurableEquiv.prodComm : P ≃ᵐ P) ⁻¹' triP = triP := by
    ext p
    change (0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.2 + p.1 ≤ 1) ↔ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1)
    rw [add_comm p.2]
    tauto
  rw [e]
  rfl

theorem integral_deriv_snd {z : P → ℝ} (hz : ContDiff ℝ 1 z) :
    ∫ p in triP, fderiv ℝ z p (0, 1) = ∫ a in (0 : ℝ)..1, (z (a, 1 - a) - z (a, 0)) := by
  have hc : Continuous fun p => fderiv ℝ z p (0, 1) :=
    (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [integral_triP hc]
  refine intervalIntegral.integral_congr fun a _ => ?_
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun b => z (a, b)) (fun b _ => ?_)
    ((hc.comp (by fun_prop : Continuous fun b : ℝ => (a, b))).intervalIntegrable _ _)
  exact ((hz.differentiable one_ne_zero (a, b)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)))

theorem integral_deriv_fst {z : P → ℝ} (hz : ContDiff ℝ 1 z) :
    ∫ p in triP, fderiv ℝ z p (1, 0) = ∫ b in (0 : ℝ)..1, (z (1 - b, b) - z (0, b)) := by
  have hc : Continuous fun p => fderiv ℝ z p (1, 0) :=
    (hz.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : Continuous fun p : P => fderiv ℝ z (p.2, p.1) (1, 0) :=
    hc.comp (continuous_snd.prodMk continuous_fst)
  rw [integral_triP_swap, integral_triP hc']
  refine intervalIntegral.integral_congr fun b _ => ?_
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun a => z (a, b)) (fun a _ => ?_)
    ((hc.comp (by fun_prop : Continuous fun a : ℝ => (a, b))).intervalIntegrable _ _)
  exact ((hz.differentiable one_ne_zero (a, b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)))

/-- A `C¹` field tangent to the edges has divergence of mean zero. -/
theorem integral_div_eq_zero {z₁ z₂ : P → ℝ} (h₁ : ContDiff ℝ 1 z₁) (h₂ : ContDiff ℝ 1 z₂)
    (w₁ : ∀ b, z₁ (0, b) = 0) (w₂ : ∀ a, z₂ (a, 0) = 0)
    (w₃ : ∀ a, z₁ (a, 1 - a) + z₂ (a, 1 - a) = 0) :
    ∫ p in triP, (fderiv ℝ z₁ p (1, 0) + fderiv ℝ z₂ p (0, 1)) = 0 := by
  have c₁ : Continuous fun p => fderiv ℝ z₁ p (1, 0) :=
    (h₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c₂ : Continuous fun p => fderiv ℝ z₂ p (0, 1) :=
    (h₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [integral_add (c₁.continuousOn.integrableOn_compact isCompact_triP)
    (c₂.continuousOn.integrableOn_compact isCompact_triP), integral_deriv_fst h₁,
    integral_deriv_snd h₂]
  simp only [w₁, w₂, sub_zero]
  have h : ∫ b in (0 : ℝ)..1, z₁ (1 - b, b) = ∫ a in (0 : ℝ)..1, z₁ (a, 1 - a) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun a => z₁ (a, 1 - a)) (1 : ℝ)
    simpa using this
  have k₁ : Continuous fun a : ℝ => z₁ (a, 1 - a) := h₁.continuous.comp (by fun_prop)
  have k₂ : Continuous fun a : ℝ => z₂ (a, 1 - a) := h₂.continuous.comp (by fun_prop)
  rw [h, ← intervalIntegral.integral_add (k₁.intervalIntegrable _ _) (k₂.intervalIntegrable _ _)]
  simp [w₃]

/-- Identities that are linear and `H¹`-bounded extend from smooth functions to `H¹(tri)`. -/
theorem extend_smooth {Z : V → V} {Y : V → ℝ} (hZ : Continuous Z) (hY : Continuous Y)
    (h : ∀ g : V → ℝ, ContDiff ℝ ∞ g →
      ∫ x, ⟪Z x, gradient g x⟫ ∂Body.vol tri + ∫ x, Y x * g x ∂Body.vol tri = 0)
    {v : V → ℝ} {Gv : V → V} (hv : Body.HasWeakGrad tri v Gv) :
    ∫ x, ⟪Z x, Gv x⟫ ∂Body.vol tri + ∫ x, Y x * v x ∂Body.vol tri = 0 := by
  have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
  obtain ⟨B₁, hB₁⟩ := isCompact_tri.exists_bound_of_continuousOn hZ.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_tri.exists_bound_of_continuousOn hY.continuousOn
  set B := max B₁ B₂
  have hB : 0 ≤ B := (norm_nonneg _).trans ((hB₁ 0 zero_mem_tri).trans (le_max_left _ _))
  have hZ2 : MemLp Z 2 (Body.vol tri) :=
    MemLp.of_bound hZ.aestronglyMeasurable B₁ ((Body.ae_mem_vol isCompact_tri).mono hB₁)
  have hY2 : MemLp Y 2 (Body.vol tri) :=
    MemLp.of_bound hY.aestronglyMeasurable B₂ ((Body.ae_mem_vol isCompact_tri).mono hB₂)
  have bound : ∀ η > 0, |∫ x, ⟪Z x, Gv x⟫ ∂Body.vol tri + ∫ x, Y x * v x ∂Body.vol tri| ≤
      2 * B * η := by
    intro η hη
    obtain ⟨g, hg, hgε⟩ := Neumann.smoothDense isCompact_tri convex_tri nonempty_interior_tri
      v Gv hv (η ^ 2) (by positivity)
    have hg1 : MemLp g 2 (Body.vol tri) :=
      Body.memLp_of_continuousOn isCompact_tri nonempty_interior_tri hg.continuous.continuousOn 2
    have hgc : Continuous (gradient g) :=
      (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hg.continuous_fderiv (by simp))
    obtain ⟨B₃, hB₃⟩ := isCompact_tri.exists_bound_of_continuousOn hgc.continuousOn
    have hg2 : MemLp (gradient g) 2 (Body.vol tri) :=
      MemLp.of_bound hgc.aestronglyMeasurable B₃ ((Body.ae_mem_vol isCompact_tri).mono hB₃)
    have i1 := Body.integrable_inner_of_memLp hZ2 hv.memLp_grad
    have i2 := Body.integrable_inner_of_memLp hZ2 hg2
    have i3 : Integrable (fun x => Y x * v x) (Body.vol tri) := hY2.integrable_mul hv.memLp
    have i4 : Integrable (fun x => Y x * g x) (Body.vol tri) := hY2.integrable_mul hg1
    have d1 := (hg1.sub hv.memLp).integrable_sq
    have d2 : Integrable (fun x => ‖gradient g x - Gv x‖ ^ 2) (Body.vol tri) :=
      (hg2.sub hv.memLp_grad).integrable_norm_pow two_ne_zero
    simp only [Pi.sub_apply] at d1
    have e : ∫ x, ⟪Z x, Gv x⟫ ∂Body.vol tri + ∫ x, Y x * v x ∂Body.vol tri =
        ∫ x, ((⟪Z x, Gv x⟫ - ⟪Z x, gradient g x⟫) + (Y x * v x - Y x * g x)) ∂Body.vol tri := by
      have s1 := integral_add (i1.sub i2) (i3.sub i4)
      simp only [Pi.sub_apply] at s1
      rw [s1, integral_sub i1 i2, integral_sub i3 i4]
      linarith [h g hg]
    rw [e, ← Real.norm_eq_abs]
    have hint : Integrable (fun x => B * (η + ((g x - v x) ^ 2 + ‖gradient g x - Gv x‖ ^ 2) / η))
        (Body.vol tri) := ((integrable_const η).add ((d1.add d2).div_const η)).const_mul B
    refine (norm_integral_le_of_norm_le hint ?_).trans ?_
    · filter_upwards [Body.ae_mem_vol isCompact_tri] with x hx
      rw [← inner_sub_right, ← mul_sub]
      have a1 : ‖⟪Z x, Gv x - gradient g x⟫‖ ≤ B * ‖gradient g x - Gv x‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right ((hB₁ x hx).trans (le_max_left _ _)) (norm_nonneg _)
      have a2 : ‖Y x * (v x - g x)‖ ≤ B * |g x - v x| := by
        rw [norm_mul, ← norm_sub_rev (g x), ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hB₂ x hx).trans (le_max_right _ _)) (norm_nonneg _)
      refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hB
      set s := ‖gradient g x - Gv x‖
      rw [← sq_abs (g x - v x)]
      set r := |g x - v x|
      have a3 : s + r ≤ η + (r ^ 2 + s ^ 2) / η := by
        rw [← sub_nonneg]
        have : η + (r ^ 2 + s ^ 2) / η - (s + r) =
            ((s - η / 2) ^ 2 + (r - η / 2) ^ 2 + η ^ 2 / 2) / η := by
          field_simp; ring
        rw [this]
        positivity
      exact a3
    · have s2 := integral_add (integrable_const η) ((d1.add d2).div_const η)
      simp only [Pi.add_apply] at s2
      rw [integral_const_mul, s2, integral_div, integral_add d1 d2]
      have a4 : (∫ x, (g x - v x) ^ 2 ∂Body.vol tri +
          ∫ x, ‖gradient g x - Gv x‖ ^ 2 ∂Body.vol tri) / η ≤ η := by
        rw [div_le_iff₀ hη, ← sq]; exact hgε.le
      rw [show 2 * B * η = B * (η + η) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hB
      simpa using a4
  by_contra hne
  have hpos := abs_pos.2 hne
  set A := |∫ x, ⟪Z x, Gv x⟫ ∂Body.vol tri + ∫ x, Y x * v x ∂Body.vol tri|
  have h1 := bound (A / (4 * (B + 1))) (by positivity)
  have h2 : 2 * B * (A / (4 * (B + 1))) < A := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Integration by parts on the triangle against `H¹`.** The field `(z₁, z₂)` is tangent to the
three edges, so there is no boundary term, whatever the trace of `v`. -/
theorem div_tri {z₁ z₂ : P → ℝ} (h₁ : ContDiff ℝ 1 z₁) (h₂ : ContDiff ℝ 1 z₂)
    (w₁ : ∀ b, z₁ (0, b) = 0) (w₂ : ∀ a, z₂ (a, 0) = 0)
    (w₃ : ∀ a, z₁ (a, 1 - a) + z₂ (a, 1 - a) = 0)
    {v : V → ℝ} {Gv : V → V} (hv : Body.HasWeakGrad tri v Gv) :
    ∫ x, ⟪embed (z₁ (embed.symm x), z₂ (embed.symm x)), Gv x⟫ ∂Body.vol tri +
      ∫ x, (fderiv ℝ z₁ (embed.symm x) (1, 0) + fderiv ℝ z₂ (embed.symm x) (0, 1)) * v x
        ∂Body.vol tri = 0 := by
  have c₁ : Continuous fun p => fderiv ℝ z₁ p (1, 0) :=
    (h₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c₂ : Continuous fun p => fderiv ℝ z₂ p (0, 1) :=
    (h₂.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine extend_smooth
    (Z := fun x => embed (z₁ (embed.symm x), z₂ (embed.symm x)))
    (Y := fun x => fderiv ℝ z₁ (embed.symm x) (1, 0) + fderiv ℝ z₂ (embed.symm x) (0, 1))
    (embed.continuous.comp ((h₁.continuous.comp embed.symm.continuous).prodMk
      (h₂.continuous.comp embed.symm.continuous)))
    ((c₁.comp embed.symm.continuous).add (c₂.comp embed.symm.continuous)) (fun g hg => ?_) hv
  rw [integral_vol_tri, integral_vol_tri, ← smul_add]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  set ψ : P → ℝ := fun p => g (embed p) with hψ
  have hψc : ContDiff ℝ 1 ψ := (hg.of_le (by simp)).comp embed.contDiff
  have hgrad (p : P) : ⟪embed (z₁ p, z₂ p), gradient g (embed p)⟫ =
      z₁ p * fderiv ℝ ψ p (1, 0) + z₂ p * fderiv ℝ ψ p (0, 1) := by
    have hd : HasFDerivAt ψ ((fderiv ℝ g (embed p)).comp (embed : P →L[ℝ] V)) p :=
      ((hg.differentiable (by simp) (embed p)).hasFDerivAt).comp p embed.hasFDerivAt
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hd.fderiv]
    have e : ((z₁ p, z₂ p) : P) = z₁ p • ((1 : ℝ), (0 : ℝ)) + z₂ p • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl
  have hprod {z : P → ℝ} (hz : ContDiff ℝ 1 z) (p w : P) :
      fderiv ℝ (fun p => ψ p * z p) p w = ψ p * fderiv ℝ z p w + z p * fderiv ℝ ψ p w := by
    rw [fderiv_fun_mul (hψc.differentiable one_ne_zero p) (hz.differentiable one_ne_zero p)]
    simp
  have key := integral_div_eq_zero (hψc.mul h₁) (hψc.mul h₂) (fun b => by simp [w₁])
    (fun a => by simp [w₂]) (fun a => by rw [← mul_add, w₃, mul_zero])
  have hψ' (w : P) : Continuous fun p => fderiv ℝ ψ p w :=
    (hψc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp only [hgrad]
  rw [← integral_add]
  · rw [smul_eq_zero]
    right
    refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) key
    dsimp only
    rw [hprod h₁, hprod h₂]
    ring
  · exact ((h₁.continuous.mul (hψ' _)).add (h₂.continuous.mul (hψ' _))).continuousOn.integrableOn_compact
      isCompact_triP
  · exact ((c₁.add c₂).mul hψc.continuous).continuousOn.integrableOn_compact isCompact_triP

end ReflectedFiber.TriangleFold
