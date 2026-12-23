/- Poincare inequality on a polytope from vector fields missing one wall at a time. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapField
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set Real
open scoped ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {e : ι → E}

theorem pen_nonneg (n : ℝ) (y : E) : 0 ≤ pen e n y := Finset.prod_nonneg fun _ _ => logis_nonneg _

theorem pen_le_one (n : ℝ) (y : E) : pen e n y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => logis_nonneg _) fun _ _ => logis_le_one _

theorem pen_continuous (n : ℝ) : Continuous (pen e n) :=
  continuous_finsetProd _ fun c _ => (wall_contDiff n c).continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [Fintype ι] in
/-- Supporting hyperplanes are null. -/
theorem wall_ne_zero (c : ι) : ∀ᵐ y : E, wall e c y ≠ 0 := by
  let s : AffineSubspace ℝ E :=
    { carrier := {y | wall e c y = 0}
      smul_vsub_vadd_mem' := by
        intro t p q r hp hq hr
        simp only [mem_setOf_eq, wall, vsub_eq_sub, vadd_eq_add, inner_add_right,
          real_inner_smul_right, inner_sub_right] at hp hq hr ⊢
        linear_combination t * hp - t * hq + hr }
  have hs : s ≠ ⊤ := by
    intro h
    have h0 : (0 : E) ∈ s := by rw [h]; trivial
    have h1 : wall e c 0 = 0 := h0
    simp [wall] at h1
  exact measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_affineSubspace volume s hs)

/-- The penalised densities converge to the indicator of the polytope. -/
theorem pen_tendsto {K : Set E} (hKe : K = {y | ∀ c, 0 ≤ wall e c y}) :
    ∀ᵐ y : E, Tendsto (fun n => pen e n y) atTop (𝓝 (K.indicator (fun _ => 1) y)) := by
  classical
  filter_upwards [ae_all_iff.mpr fun c => wall_ne_zero (e := e) c] with y hy
  by_cases hK : y ∈ K
  · rw [indicator_of_mem hK]
    rw [hKe] at hK
    have h : Tendsto (fun n => ∏ c, logis (n * wall e c y)) atTop (𝓝 (∏ _c : ι, (1 : ℝ))) :=
      tendsto_finsetProd _ fun c _ => tendsto_logis_atTop.comp
        (tendsto_id.atTop_mul_const (lt_of_le_of_ne (hK c) (hy c).symm))
    rw [Finset.prod_const_one] at h
    exact h
  · rw [indicator_of_notMem hK]
    have hK' : ∃ c, wall e c y < 0 := by
      by_contra hn
      push Not at hn
      exact hK (by rw [hKe]; exact hn)
    obtain ⟨c, hc⟩ := hK'
    have h : Tendsto (fun n => logis (n * wall e c y)) atTop (𝓝 0) :=
      tendsto_logis_atBot.comp (tendsto_id.atTop_mul_const_of_neg hc)
    refine squeeze_zero (fun n => pen_nonneg n y) (fun n => ?_) h
    rw [pen, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    exact mul_le_of_le_one_right (logis_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => logis_nonneg _) fun _ _ => logis_le_one _)

theorem tendsto_full {K : Set E} (hK : IsCompact K) (hKe : K = {y | ∀ c, 0 ≤ wall e c y})
    {g : E → ℝ} (hg : Integrable g) :
    Tendsto (fun n => ∫ x, pen e n x * g x) atTop (𝓝 (∫ x in K, g x)) := by
  rw [← integral_indicator hK.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun n => (pen_continuous n).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    hg.norm ?_
  · rw [norm_mul, norm_eq_abs, abs_of_nonneg (pen_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pen_le_one n x)
  · filter_upwards [pen_tendsto hKe] with x hx
    have h := hx.mul_const (g x)
    convert h using 2
    by_cases hxK : x ∈ K <;> simp [hxK]

theorem tendsto_restrict {K : Set E} (hK : IsCompact K) (hKe : K = {y | ∀ c, 0 ≤ wall e c y})
    {g : E → ℝ} (hg : IntegrableOn g K) :
    Tendsto (fun n => ∫ x in K, pen e n x * g x) atTop (𝓝 (∫ x in K, g x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun n => (pen_continuous n).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    hg.norm ?_
  · rw [norm_mul, norm_eq_abs, abs_of_nonneg (pen_nonneg n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pen_le_one n x)
  · filter_upwards [ae_restrict_of_ae (pen_tendsto hKe), ae_restrict_mem hK.measurableSet]
      with x hx hxK
    have h := hx.mul_const (g x)
    rwa [indicator_of_mem hxK, one_mul] at h

/-- Limit of the weighted estimates, for test functions and without division. -/
theorem polytope_test (hP : Parseval e) {K : Set E} (hK : IsCompact K)
    (hKe : K = {y | ∀ c, 0 ≤ wall e c y}) {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ᶠ n : ℝ in atTop, ∀ o, Hardy (pen e n) (curv e n o) C) {φ : E → ℝ} (hφ : IsTest φ) :
    (∫ x in K, φ x ^ 2) * volume.real K - (∫ x in K, φ x) ^ 2 ≤
      volume.real K * ((1 + C) * ∫ x in K, ‖∇ φ x‖ ^ 2) := by
  have hφc := hφ.1.continuous
  have hgc := continuous_grad hφ.1
  have : IsFiniteMeasure (volume.restrict K : Measure E) := ⟨by simpa using hK.measure_lt_top⟩
  have i1 : IntegrableOn (fun x => φ x ^ 2) K := (hφc.pow 2).continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn φ K := hφc.continuousOn.integrableOn_compact hK
  have i3 : IntegrableOn (fun _ : E => (1 : ℝ)) K := integrable_const 1
  have hgn : Continuous fun x => ‖∇ φ x‖ ^ 2 := by fun_prop
  have i4 : Integrable fun x => ‖∇ φ x‖ ^ 2 := hgn.integrable_of_hasCompactSupport
    (hφ.grad_support.comp_left (g := fun v : E => ‖v‖ ^ 2) (by simp))
  have t1 := tendsto_restrict hK hKe i1
  have t2 := tendsto_restrict hK hKe i2
  have t3 := tendsto_restrict hK hKe i3
  have t4 := tendsto_full hK hKe i4
  have h1 : ∫ _x in K, (1 : ℝ) = volume.real K := by simp
  rw [h1] at t3
  refine le_of_tendsto_of_tendsto ((t1.mul t3).sub (t2.pow 2)) (t3.mul (t4.const_mul (1 + C))) ?_
  filter_upwards [hH, eventually_ge_atTop 0] with n hn hn0
  have hρ := pen_density hP hn0
  obtain ⟨c, hc, hle⟩ := exists_const_poincare hρ (pen_hessian hP hn0) hC hn hφ
  rw [hρ.integral_eq, hρ.integral_eq] at hle
  have hint : Integrable fun x => pen e n x * (φ x - c) ^ 2 := by
    have h2 := hc.integrable_sq
    rw [wm, integrable_withDensity_iff_integrable_smul' hρ.measurable (by simp)] at h2
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (pen_nonneg n x)]
  have hsub := setIntegral_le_integral (s := K) hint
    (Eventually.of_forall fun x => mul_nonneg (pen_nonneg n x) (sq_nonneg _))
  have j {g : E → ℝ} (hg : Continuous g) : IntegrableOn (fun x => pen e n x * g x) K :=
    ((pen_continuous n).mul hg).continuousOn.integrableOn_compact hK
  have hexp : ∫ x in K, pen e n x * (φ x - c) ^ 2 =
      (∫ x in K, pen e n x * φ x ^ 2) - 2 * c * (∫ x in K, pen e n x * φ x) +
        c ^ 2 * ∫ x in K, pen e n x * 1 := by
    have j1 : IntegrableOn (fun x => pen e n x * φ x ^ 2) K := j (hφc.pow 2)
    have j2 : IntegrableOn (fun x => pen e n x * φ x ^ 2 - 2 * c * (pen e n x * φ x)) K :=
      j1.sub ((j hφc).const_mul (2 * c))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub j1 ((j hφc).const_mul _),
      ← integral_add j2 ((j continuous_const).const_mul _)]
    congr 1
    funext x
    ring
  have hD : 0 ≤ ∫ x in K, pen e n x * 1 := integral_nonneg fun x => by
    rw [mul_one]; exact pen_nonneg n x
  have hfin := mul_le_mul_of_nonneg_left (hsub.trans hle) hD
  rw [hexp] at hfin
  change _ - _ ≤ _
  nlinarith [sq_nonneg (c * (∫ x in K, pen e n x * 1) - ∫ x in K, pen e n x * φ x)]

/-- **Poincare inequality on a polytope.** It suffices to have, for each wall, a vector field
with divergence bounded below that points inwards at all the other walls. -/
theorem polytope_poincare (hP : Parseval e) {K : Set E} (hK : IsCompact K)
    (hKe : K = {y | ∀ c, 0 ≤ wall e c y}) {c0 M : ℝ} (hc0 : 0 < c0) (hM : 0 ≤ M)
    (hX : ∀ o : ι, ∃ X : E → E, ContDiff ℝ 1 X ∧ (∀ y ∈ K, c0 ≤ dv e X y) ∧
      (∀ y ∈ K, ‖X y‖ ≤ M) ∧ ∀ y ∈ K, ∀ c, c ≠ o → wall e c y = 0 → 0 ≤ ⟪X y, e c⟫)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in K, f x ^ 2) * volume.real K - (∫ x in K, f x) ^ 2 ≤ volume.real K *
      ((1 + 2 / (c0 / 4) * max 1 (2 * (M + 2) ^ 2 / (c0 / 4))) * ∫ x in K, ‖∇ f x‖ ^ 2) := by
  have hH : ∀ᶠ n : ℝ in atTop, ∀ o, Hardy (pen e n) (curv e n o)
      (2 / (c0 / 4) * max 1 (2 * (M + 2) ^ 2 / (c0 / 4))) := by
    refine eventually_all.mpr fun o => ?_
    obtain ⟨X, h0, h1, h2, h3⟩ := hX o
    exact eventually_hardy hP hK hKe hc0 hM o h0 h1 h2 h3
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨χ, hχ, hr, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (Metric.isOpen_ball (x := (0 : E)) (ε := R)) hK.isClosed hR
  have hχ1 : ContDiff ℝ 1 χ := hχ
  have hφ : IsTest fun x => χ x * f x := by
    refine ⟨hχ1.mul hf, HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx => ?_⟩
    have : χ x = 0 := by
      by_contra hn
      have h2 : x ∈ Function.support χ := hn
      rw [hsupp] at h2
      exact hx (Metric.ball_subset_closedBall h2)
    rw [this, zero_mul]
  have hval (x : E) (hx : x ∈ K) : χ x * f x = f x := by rw [(hone x).mp hx, one_mul]
  have hgrad (x : E) (hx : x ∈ K) : ∇ (fun x => χ x * f x) x = ∇ f x := by
    have hx1 := (hone x).mp hx
    have hmax : IsLocalMax χ x := Eventually.of_forall fun z => by
      rw [hx1]; exact (hr (mem_range_self z)).2
    have h1 := (hχ1.differentiable (by norm_num) x).hasFDerivAt
    rw [IsLocalMax.fderiv_eq_zero hmax] at h1
    have h2 : HasFDerivAt (fun x => χ x * f x) _ x :=
      h1.mul (hf.differentiable (by norm_num) x).hasFDerivAt
    rw [gradient, gradient, h2.fderiv, hx1, one_smul, smul_zero, add_zero]
  have h := polytope_test hP hK hKe (by positivity) hH hφ
  have e1 : ∫ x in K, (χ x * f x) ^ 2 = ∫ x in K, f x ^ 2 :=
    setIntegral_congr_fun hK.measurableSet fun x hx => congrArg (· ^ 2) (hval x hx)
  have e2 : ∫ x in K, χ x * f x = ∫ x in K, f x := setIntegral_congr_fun hK.measurableSet hval
  have e3 : ∫ x in K, ‖∇ (fun x => χ x * f x) x‖ ^ 2 = ∫ x in K, ‖∇ f x‖ ^ 2 :=
    setIntegral_congr_fun hK.measurableSet fun x hx => congrArg (‖·‖ ^ 2) (hgrad x hx)
  rwa [e1, e2, e3] at h

end ReflectedFiber.SquareReflection.Weighted
