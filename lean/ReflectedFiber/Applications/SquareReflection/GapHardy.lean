/- Hardy inequalities from vector fields. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapBochner
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Divergence computed in a Parseval frame. -/
def dv (e : ι → E) (F : E → E) (x : E) : ℝ := ∑ c, ⟪e c, fderiv ℝ F x (e c)⟫

/-- The frame identity. -/
def Parseval (e : ι → E) : Prop := ∀ w, ∑ c, ⟪e c, w⟫ • e c = w

theorem Parseval.sum_inner {e : ι → E} (h : Parseval e) (v w : E) :
    ∑ c, ⟪e c, v⟫ * ⟪e c, w⟫ = ⟪v, w⟫ := by
  conv_rhs => rw [← h v]
  rw [_root_.sum_inner]
  simp_rw [real_inner_smul_left]

theorem Parseval.norm_le {e : ι → E} (h : Parseval e) (c : ι) : ‖e c‖ ≤ 1 := by
  have h1 := h.sum_inner (e c) (e c)
  have h2 : ⟪e c, e c⟫ * ⟪e c, e c⟫ ≤ ∑ i, ⟪e i, e c⟫ * ⟪e i, e c⟫ :=
    Finset.single_le_sum (f := fun i => ⟪e i, e c⟫ * ⟪e i, e c⟫)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ c)
  rw [h1, real_inner_self_eq_norm_sq] at h2
  by_contra hn
  push Not at hn
  have h3 : 1 < ‖e c‖ ^ 2 := one_lt_pow₀ hn two_ne_zero
  nlinarith

theorem dv_smul [CompleteSpace E] (e : ι → E) (hP : Parseval e) {w : E → ℝ} {F : E → E} {g x : E}
    (hw : HasGradientAt w g x) (hF : DifferentiableAt ℝ F x) :
    dv e (fun y => w y • F y) x = w x * dv e F x + ⟪g, F x⟫ := by
  have h : HasFDerivAt (fun y => w y • F y) _ x := hw.hasFDerivAt.smul hF.hasFDerivAt
  rw [dv, h.fderiv, ← hP.sum_inner, dv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (e c) g]

theorem dv_add (e : ι → E) {F G : E → E} {x : E} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    dv e (fun y => F y + G y) x = dv e F x + dv e G x := by
  rw [dv, dv, dv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [HasFDerivAt.fderiv (f := fun y => F y + G y) (hF.hasFDerivAt.add hG.hasFDerivAt), _root_.add_apply, inner_add_right]

theorem dv_continuous (e : ι → E) {F : E → E} (hF : ContDiff ℝ 1 F) : Continuous (dv e F) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.inner ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The divergence theorem for compactly supported fields. -/
theorem integral_dv (e : ι → E) {F : E → E} (hF : ContDiff ℝ 1 F) (hs : HasCompactSupport F) :
    ∫ x, dv e F x = 0 := by
  have hc (c : ι) : Continuous fun x => fderiv ℝ F x (e c) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsc (c : ι) : HasCompactSupport fun x => fderiv ℝ F x (e c) :=
    (hs.fderiv (𝕜 := ℝ)).comp_left (g := fun A : E →L[ℝ] E => A (e c)) rfl
  have hi (c : ι) : Integrable fun x => fderiv ℝ F x (e c) :=
    (hc c).integrable_of_hasCompactSupport (hsc c)
  unfold dv
  rw [integral_finsetSum _ fun c _ => (hi c).const_inner (e c)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_inner (hi c)]
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure E))
    (f := fun _ => (1 : ℝ)) (g := F) (v := e c) (by simp) (by simpa using hi c)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hs)
    (fun x _ => differentiableAt_const _) (fun x _ => hF.differentiable (by norm_num) x)
  simp only [one_smul, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_smul,
    integral_zero, neg_zero] at h
  rw [h, inner_zero_right]

/-- A field whose weighted divergence is positive, up to a potential, gives a Hardy inequality. -/
theorem hardy_of_field {e : ι → E} (hP : Parseval e) {ρ : E → ℝ} {b : E → E} {L : ℝ}
    (hρ : Density ρ b L) {q : E → ℝ} (hq : Continuous q) {F : E → E} (hF : ContDiff ℝ 1 F)
    {a M : ℝ} (ha : 0 < a) (hM : ∀ x, ‖F x‖ ≤ M)
    (h : ∀ x, a ≤ dv e F x - ⟪F x, b x⟫ + q x) (hq0 : ∀ x, 0 ≤ q x) :
    Hardy ρ q (2 / a * max 1 (2 * M ^ 2 / a)) := by
  intro φ hφ
  have hρc := hρ.smooth.continuous
  have hφc := hφ.1.continuous
  have hgc := continuous_grad hφ.1
  have hbc := hρ.cont
  have hFc := hF.continuous
  have hdc := dv_continuous e hF
  have hw : ContDiff ℝ 1 fun x => ρ x * φ x ^ 2 := hρ.smooth.mul (hφ.1.pow 2)
  have hsupp : HasCompactSupport fun x => (ρ x * φ x ^ 2) • F x := by
    have h2 : HasCompactSupport fun x => φ x ^ 2 :=
      hφ.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact (h2.mul_left (f := ρ)).smul_right
  have hgrad (x : E) : HasGradientAt (fun x => ρ x * φ x ^ 2)
      ((2 * ρ x * φ x) • ∇ φ x - (ρ x * φ x ^ 2) • b x) x := by
    have h1 := (hρ.grad x).hasFDerivAt
    have h2 := (hφ.differentiable x).hasGradientAt.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.mul (h2.pow 2)).congr_fderiv ?_
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, inner_neg_left, real_inner_smul_left, inner_sub_left]
    norm_num
    ring
  have hz : ∫ x, dv e (fun x => (ρ x * φ x ^ 2) • F x) x = 0 := integral_dv e (hw.smul hF) hsupp
  have hform (x : E) : dv e (fun x => (ρ x * φ x ^ 2) • F x) x =
      ρ x * (φ x ^ 2 * (dv e F x - ⟪F x, b x⟫) + 2 * φ x * ⟪∇ φ x, F x⟫) := by
    rw [dv_smul e hP (hgrad x) (hF.differentiable (by norm_num) x), inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_comm (F x) (b x)]
    ring
  simp_rw [hform] at hz
  have hint {g : E → ℝ} (hg : Continuous g) (hz : ∀ x, φ x = 0 → ∇ φ x = 0 → g x = 0) :
      Integrable fun x => ρ x * g x := by
    refine (hρc.mul hg).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := tsupport φ ∪ tsupport (∇ φ))
      (hφ.2.isCompact.union hφ.grad_support.isCompact) fun x hx => ?_
    rw [mem_union, not_or] at hx
    change ρ x * g x = 0
    rw [hz x (image_eq_zero_of_notMem_tsupport hx.1) (image_eq_zero_of_notMem_tsupport hx.2),
      mul_zero]
  have i1 := hint (g := fun x => φ x ^ 2) (by fun_prop) (fun x h _ => by simp [h])
  have i2 := hint (g := fun x => ‖∇ φ x‖ ^ 2) (by fun_prop) (fun x _ h => by simp [h])
  have i3 := hint (g := fun x => q x * φ x ^ 2) (by fun_prop) (fun x h _ => by simp [h])
  have i4 := hint (g := fun x => φ x ^ 2 * (dv e F x - ⟪F x, b x⟫) + 2 * φ x * ⟪∇ φ x, F x⟫)
    (by fun_prop) (fun x h _ => by simp [h])
  simp_rw [hρ.integral_eq]
  have hpt (x : E) : a / 2 * (ρ x * φ x ^ 2) ≤
      ρ x * (φ x ^ 2 * (dv e F x - ⟪F x, b x⟫) + 2 * φ x * ⟪∇ φ x, F x⟫) +
        ρ x * (q x * φ x ^ 2) + 2 * M ^ 2 / a * (ρ x * ‖∇ φ x‖ ^ 2) := by
    have h1 := h x
    have h2 : |⟪∇ φ x, F x⟫| ≤ ‖∇ φ x‖ * M :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact hM x)
    have h3 : -(2 * φ x * ⟪∇ φ x, F x⟫) ≤ a / 2 * φ x ^ 2 + 2 * M ^ 2 / a * ‖∇ φ x‖ ^ 2 := by
      have h4 : -(2 * φ x * ⟪∇ φ x, F x⟫) ≤ 2 * |φ x| * (‖∇ φ x‖ * M) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        gcongr
      have h5 : 0 ≤ (a * |φ x| - 2 * M * ‖∇ φ x‖) ^ 2 / (2 * a) := by positivity
      have h6 : (a * |φ x| - 2 * M * ‖∇ φ x‖) ^ 2 / (2 * a) =
          a / 2 * φ x ^ 2 + 2 * M ^ 2 / a * ‖∇ φ x‖ ^ 2 - 2 * |φ x| * (‖∇ φ x‖ * M) := by
        rw [← sq_abs (φ x)]
        field_simp
        ring
      linarith
    have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (φ x))
    have h8 : a / 2 * φ x ^ 2 ≤ (φ x ^ 2 * (dv e F x - ⟪F x, b x⟫) + 2 * φ x * ⟪∇ φ x, F x⟫) +
        q x * φ x ^ 2 + 2 * M ^ 2 / a * ‖∇ φ x‖ ^ 2 := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (hρ.pos x).le
    linarith
  have hI := integral_mono (i1.const_mul (a / 2)) ((i4.add i3).add (i2.const_mul (2 * M ^ 2 / a)))
    hpt
  have e1 := integral_add (i4.add i3) (i2.const_mul (2 * M ^ 2 / a))
  have e2 := integral_add i4 i3
  rw [hz, zero_add] at e2
  rw [integral_const_mul] at hI e1
  replace hI := hI.trans (e1.trans (congrArg (· + _) e2)).le
  have p1 : 0 ≤ ∫ x, ρ x * ‖∇ φ x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hρ.pos x).le (sq_nonneg _)
  have p2 : 0 ≤ ∫ x, ρ x * (q x * φ x ^ 2) :=
    integral_nonneg fun x => mul_nonneg (hρ.pos x).le (mul_nonneg (hq0 x) (sq_nonneg _))
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left 1 (2 * M ^ 2 / a)) p2
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * M ^ 2 / a)) p1
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith

end ReflectedFiber.SquareReflection.Weighted
