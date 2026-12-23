/- Smooth log-concave densities that approximate the uniform law on a polytope. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapHardy
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set Real
open scoped ENNReal Topology RealInnerProductSpace Gradient

/-- The logistic function. -/
def logis (x : ℝ) : ℝ := (1 + exp (-x))⁻¹

theorem logis_def (x : ℝ) : logis x = (1 + exp (-x))⁻¹ := rfl

theorem logis_pos (x : ℝ) : 0 < logis x := by
  rw [logis_def]
  positivity

theorem logis_nonneg (x : ℝ) : 0 ≤ logis x := (logis_pos x).le

theorem logis_le_one (x : ℝ) : logis x ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [exp_pos (-x)])

theorem logis_zero : logis 0 = 1 / 2 := by norm_num [logis]

theorem logis_mul_rexp_neg (x : ℝ) : logis x * exp (-x) = logis (-x) := by
  rw [logis_def, logis_def, neg_neg, exp_neg]
  have := exp_pos x
  field_simp
  ring

theorem logis_neg (x : ℝ) : logis (-x) = 1 - logis x := by
  rw [← logis_mul_rexp_neg, logis_def]
  have := exp_pos (-x)
  field_simp
  ring

theorem logis_mono : Monotone logis := fun a b h => by
  rw [logis_def, logis_def]
  gcongr

theorem hasDerivAt_logis (x : ℝ) : HasDerivAt logis (logis x * (1 - logis x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + exp (-x)) (exp (-x) * -1) x :=
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
  have h2 := h1.inv (by positivity)
  refine h2.congr_deriv ?_
  rw [← logis_neg, ← logis_mul_rexp_neg, logis_def]
  have := exp_pos (-x)
  field_simp

theorem contDiff_logis {n : WithTop ℕ∞} : ContDiff ℝ n logis :=
  (contDiff_const.add contDiff_neg.exp).inv fun x => by positivity

theorem tendsto_logis_atTop : Tendsto logis atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (1 + exp (-x))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
    (tendsto_const_nhds.add (tendsto_exp_neg_atTop_nhds_zero)).inv₀ (by norm_num)
  rw [add_zero, inv_one] at h
  exact h

theorem tendsto_logis_atBot : Tendsto logis atBot (𝓝 0) := by
  have h := (tendsto_logis_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, logis_neg, sub_sub_cancel]

theorem sig_shift (s r : ℝ) : logis (s + r) ≤ exp |r| * logis s := by
  rw [logis_def, logis_def, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  have h1 : 1 ≤ exp |r| := one_le_exp (abs_nonneg r)
  have h2 : exp (-s) ≤ exp (-(s + r)) * exp |r| := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [le_abs_self r])
  linarith

theorem sig_tail (s : ℝ) : 1 - logis s ≤ exp (-s) := by
  rw [← logis_neg, ← logis_mul_rexp_neg]
  exact mul_le_of_le_one_left (exp_pos _).le (logis_le_one s)

theorem sig_curv_nonneg (s : ℝ) : 0 ≤ logis s * (1 - logis s) :=
  mul_nonneg (logis_nonneg s) (by linarith [logis_le_one s])

theorem sig_curv_le (s : ℝ) : logis s * (1 - logis s) ≤ 1 := by
  have := logis_nonneg s
  have := logis_le_one s
  nlinarith

theorem sig_lip (a b : ℝ) : |logis a - logis b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := logis)
    (f' := fun x => logis x * (1 - logis x)) (C := 1) (x := b) (y := a) (s := univ)
    (fun x _ => (hasDerivAt_logis x).hasDerivWithinAt)
    (fun x _ => by rw [norm_eq_abs, abs_of_nonneg (sig_curv_nonneg x)]; exact sig_curv_le x)
    (mem_univ _) (mem_univ _)
  simpa using h

theorem sig_curv_lip (a b : ℝ) :
    |logis a * (1 - logis a) - logis b * (1 - logis b)| ≤ |a - b| := by
  refine le_trans ?_ (sig_lip a b)
  rw [show logis a * (1 - logis a) - logis b * (1 - logis b) =
    (logis a - logis b) * (1 - logis a - logis b) by ring, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) <;>
    linarith [logis_nonneg a, logis_nonneg b, logis_le_one a, logis_le_one b]

theorem sig_taylor (s r : ℝ) :
    |logis (s + r) - logis s - logis s * (1 - logis s) * r| ≤ r ^ 2 := by
  have h := (convex_closedBall s |r|).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun x => logis x - logis s * (1 - logis s) * x)
    (f' := fun x => logis x * (1 - logis x) - logis s * (1 - logis s))
    (C := |r|) (x := s) (y := s + r)
    (fun x _ => ((hasDerivAt_logis x).sub
      (by simpa using (hasDerivAt_id x).const_mul (logis s * (1 - logis s)))).hasDerivWithinAt)
    (fun x hx => (sig_curv_lip x s).trans (by simpa [Real.dist_eq] using hx))
    (Metric.mem_closedBall_self (abs_nonneg r)) (by simp [Real.dist_eq])
  rw [add_sub_cancel_left, norm_eq_abs, norm_eq_abs, abs_mul_abs_self] at h
  rw [sq]
  convert h using 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {e : ι → E}

/-- The affine wall function. -/
def wall (e : ι → E) (c : ι) (y : E) : ℝ := 1 + ⟪e c, y⟫

/-- Product of logistic barriers. -/
def pen (e : ι → E) (n : ℝ) (y : E) : ℝ := ∏ c, logis (n * wall e c y)

/-- The normal reaction of one barrier. -/
def react (e : ι → E) (n : ℝ) (c : ι) (y : E) : ℝ := n * (1 - logis (n * wall e c y))

/-- The gradient of the barrier potential. -/
def drift (e : ι → E) (n : ℝ) (y : E) : E := ∑ c, (-react e n c y) • e c

/-- The diagonal second derivatives of the barrier potential. -/
def curv (e : ι → E) (n : ℝ) (c : ι) (y : E) : ℝ :=
  n ^ 2 * (logis (n * wall e c y) * (1 - logis (n * wall e c y)))

omit [Fintype ι] in
theorem wall_continuous (c : ι) : Continuous (wall e c) :=
  continuous_const.add (continuous_const.inner continuous_id)

omit [Fintype ι] in
theorem wall_add (c : ι) (y h : E) : wall e c (y + h) = wall e c y + ⟪e c, h⟫ := by
  rw [wall, wall, inner_add_right, add_assoc]

omit [Fintype ι] in
theorem react_nonneg {n : ℝ} (hn : 0 ≤ n) (c : ι) (y : E) : 0 ≤ react e n c y :=
  mul_nonneg hn (by linarith [logis_le_one (n * wall e c y)])

omit [Fintype ι] in
theorem react_le {n : ℝ} (hn : 0 ≤ n) (c : ι) (y : E) : react e n c y ≤ n :=
  mul_le_of_le_one_right hn (by linarith [logis_nonneg (n * wall e c y)])

omit [Fintype ι] in
theorem wall_hasFDerivAt (n : ℝ) (c : ι) (y : E) :
    HasFDerivAt (fun y => logis (n * wall e c y))
      ((logis (n * wall e c y) * (1 - logis (n * wall e c y)) * n) • innerSL ℝ (e c)) y := by
  have h1 : HasFDerivAt (fun y => n * wall e c y) (n • innerSL ℝ (e c)) y :=
    (((innerSL ℝ (e c)).hasFDerivAt).const_add 1).const_mul n
  have h2 := (hasDerivAt_logis (n * wall e c y)).comp_hasFDerivAt y h1
  rwa [smul_smul] at h2

omit [Fintype ι] in
theorem wall_contDiff (n : ℝ) (c : ι) : ContDiff ℝ 1 fun y => logis (n * wall e c y) :=
  contDiff_logis.comp
    (contDiff_const.mul (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)))

theorem pen_density [FiniteDimensional ℝ E] (hP : Parseval e) {n : ℝ} (hn : 0 ≤ n) :
    Density (pen e n) (drift e n) (Fintype.card ι * n) where
  pos y := Finset.prod_pos fun c _ => logis_pos _
  smooth := contDiff_prod fun c _ => wall_contDiff n c
  nonneg := by positivity
  shift y h := by
    have h1 : ∏ c : ι, logis (n * wall e c (y + h)) ≤
        ∏ c : ι, (exp (n * ‖h‖) * logis (n * wall e c y)) := by
      refine Finset.prod_le_prod₀ (fun c _ => logis_nonneg _) fun c _ => ?_
      rw [wall_add, mul_add]
      refine (sig_shift _ _).trans (mul_le_mul_of_nonneg_right ?_ (logis_nonneg _))
      rw [exp_le_exp, abs_mul, abs_of_nonneg hn]
      gcongr
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hP.norm_le c))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← exp_nat_mul,
      ← mul_assoc] at h1
    exact h1
  cont := continuous_finsetSum _ fun c _ => (Continuous.neg (continuous_const.mul
    (continuous_const.sub (wall_contDiff n c).continuous))).smul continuous_const
  grad y := by
    classical
    have h := HasFDerivAt.finsetProd (𝕜 := ℝ) (u := (Finset.univ : Finset ι)) (x := y)
      fun c (_ : c ∈ Finset.univ) => wall_hasFDerivAt (e := e) n c y
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext v
    rw [_root_.sum_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
      real_inner_smul_left, drift, _root_.sum_inner, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h2 := Finset.prod_erase_mul Finset.univ (fun c => logis (n * wall e c y))
      (Finset.mem_univ c)
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left, react, pen]
    rw [← h2]
    ring

theorem pen_hessian [FiniteDimensional ℝ E] (hP : Parseval e) {n : ℝ} (hn : 0 ≤ n) :
    Hessian (drift e n) e (curv e n) (n ^ 2) where
  parseval := hP
  cont c := continuous_const.mul ((wall_contDiff n c).continuous.mul
    (continuous_const.sub (wall_contDiff n c).continuous))
  le c x := by
    rw [norm_eq_abs, curv, abs_of_nonneg (mul_nonneg (sq_nonneg n) (sig_curv_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg n) (sig_curv_le _)
  bound v := by
    have hb (x : E) : ‖drift e n x‖ ≤ ∑ _c : ι, n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_smul, norm_neg, norm_eq_abs, abs_of_nonneg (react_nonneg hn c x)]
      exact (mul_le_of_le_one_right (react_nonneg hn c x) (hP.norm_le c)).trans (react_le hn c x)
    exact ⟨∑ _c : ι, n + ∑ _c : ι, n, fun x =>
      (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))⟩
  deriv i ε hε := by
    let A := ∑ _c : ι, n ^ 3
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < ε / (A + 1) by positivity))] with t h1 h2 x
    change 0 < t at h1
    change t < ε / (A + 1) at h2
    have hpt (c : ι) : ‖(t⁻¹ * (react e n c x - react e n c (x + t • e i)) -
        curv e n c x * ⟪e c, e i⟫) • e c‖ ≤ n ^ 3 * t := by
      have ht := sig_taylor (n * wall e c x) (n * (t * ⟪e c, e i⟫))
      have hi : |⟪e c, e i⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
        (mul_le_one₀ (hP.norm_le c) (norm_nonneg _) (hP.norm_le i))
      have hk : t⁻¹ * (react e n c x - react e n c (x + t • e i)) - curv e n c x * ⟪e c, e i⟫ =
          t⁻¹ * n * (logis (n * wall e c x + n * (t * ⟪e c, e i⟫)) - logis (n * wall e c x) -
            logis (n * wall e c x) * (1 - logis (n * wall e c x)) *
              (n * (t * ⟪e c, e i⟫))) := by
        rw [react, react, curv, wall_add, real_inner_smul_right, mul_add]
        field_simp
        ring
      rw [norm_smul, hk, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ t⁻¹ * n * (n * (t * ⟪e c, e i⟫)) ^ 2 * 1 := by
            gcongr
            exact hP.norm_le c
        _ = n ^ 3 * t * |⟪e c, e i⟫| ^ 2 := by
            rw [sq_abs]
            field_simp
        _ ≤ n ^ 3 * t * 1 := by
            gcongr
            exact pow_le_one₀ (abs_nonneg _) hi
        _ = _ := mul_one _
    have hsum : t⁻¹ • (drift e n (x + t • e i) - drift e n x) -
        ∑ c, (curv e n c x * ⟪e c, e i⟫) • e c =
        ∑ c, (t⁻¹ * (react e n c x - react e n c (x + t • e i)) -
          curv e n c x * ⟪e c, e i⟫) • e c := by
      rw [drift, drift, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      module
    rw [hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hpt c).trans ?_)
    rw [← Finset.sum_mul]
    change A * t ≤ ε
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith

end ReflectedFiber.SquareReflection.Weighted
