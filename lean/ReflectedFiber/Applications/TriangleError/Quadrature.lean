module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Field

/-!
# The periodic midpoint rule for the absolute value of a smooth function

`paper/triangle.tex`, paragraph "Quadrature".

* `trapezoid`: the error on one interval, with the kernel `(x - a) (b - x) / 2`.
* `midpoint_smooth`: for a periodic function the constant `1 / (16 R²)` can be subtracted from the
  kernel, and the error is at most `(1 / (16 R²)) ∫ |f''|`.
* `midpoint_abs`: the error for `|g|` is at most `(1 / (8 R²)) sup |g''|`.

The paper uses the distributional second derivative of `|g|`, whose singular part consists of the
jumps at the zeros. Here `|g|` is replaced by `√(g² + ε²)`. The jumps become the nonnegative term
`ε² g'² / (g² + ε²)^(3/2)`, its integral is bounded by `∫ |g''|` by periodicity in the same way, and
`ε` tends to zero at the end.
-/

@[expose] public section

open Finset MeasureTheory intervalIntegral

namespace ReflectedFiber.TriangleError

/-- The error of the trapezoidal rule on one interval. -/
theorem trapezoid {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (a b : ℝ) :
    ∫ x in a..b, (f x + (x - a) * (b - x) / 2 * f'' x) = (b - a) * (f a + f b) / 2 := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have key (x : ℝ) : HasDerivAt
      (fun x => (x - a) * (b - x) / 2 * f' x - ((a + b) / 2 - x) * f x)
      (f x + (x - a) * (b - x) / 2 * f'' x) x := by
    have e1 : HasDerivAt (fun x => (x - a) * (b - x) / 2)
        ((1 * (b - x) + (x - a) * (-1)) / 2) x :=
      (((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).const_sub b)).div_const 2
    have e2 : HasDerivAt (fun x => (a + b) / 2 - x) (-1) x := (hasDerivAt_id x).const_sub _
    exact ((e1.mul (h2 x)).sub (e2.mul (h1 x))).congr_deriv (by ring)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => key x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The midpoints of the grid of side `R`. -/
noncomputable def node (R : ℕ) (i : ℕ) : ℝ := (2 * i + 1) / (2 * R)

/-- The periodic midpoint rule for a smooth function. -/
theorem midpoint_smooth {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (hp : Function.Periodic f 1)
    (hp' : Function.Periodic f' 1) (hp'' : Function.Periodic f'' 1) {R : ℕ} (hR : 0 < R) :
    |(∫ x in (0 : ℝ)..1, f x) - (∑ i ∈ range R, f (node R i)) / R| ≤
      1 / (16 * R ^ 2) * ∫ x in (0 : ℝ)..1, |f'' x| := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hstep (i : ℕ) : node R (i + 1) - node R i = 1 / R := by
    simp only [node]; push_cast; field
  have hlast : node R R = node R 0 + 1 := by simp only [node]; push_cast; field
  have shift {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
      ∫ x in node R 0..node R R, g x = ∫ x in (0 : ℝ)..1, g x := by
    rw [hlast, hg.intervalIntegral_add_eq (node R 0) 0, zero_add]
  have split {g : ℝ → ℝ} (hg : Continuous g) :
      ∑ i ∈ range R, ∫ x in node R i..node R (i + 1), g x = ∫ x in node R 0..node R R, g x :=
    sum_integral_adjacent_intervals fun _ _ => hg.intervalIntegrable _ _
  -- the second derivative has mean zero
  have hzero : ∫ x in node R 0..node R R, f'' x = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => h2 x) (hc.intervalIntegrable _ _), hlast, hp',
      sub_self]
  -- the endpoint sums
  have hsum : ∑ i ∈ range R, (f (node R i) + f (node R (i + 1))) = 2 * ∑ i ∈ range R, f (node R i) := by
    have h := sum_range_succ (fun i => f (node R i)) R
    rw [sum_range_succ' (fun i => f (node R i)) R] at h
    rw [hlast, hp] at h
    rw [sum_add_distrib]
    linarith
  let K : ℕ → ℝ → ℝ := fun i x => (x - node R i) * (node R (i + 1) - x) / 2 - 1 / (16 * R ^ 2)
  have hK (i : ℕ) : ∫ x in node R i..node R (i + 1), K i x * f'' x =
      1 / R * (f (node R i) + f (node R (i + 1))) / 2 - (∫ x in node R i..node R (i + 1), f x) -
        1 / (16 * R ^ 2) * ∫ x in node R i..node R (i + 1), f'' x := by
    rw [← hstep i, ← trapezoid h1 h2 hc, ← intervalIntegral.integral_const_mul,
      ← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact integral_congr fun x _ => by simp only [K]; ring
  have herr : ∑ i ∈ range R, ∫ x in node R i..node R (i + 1), K i x * f'' x =
      (∑ i ∈ range R, f (node R i)) / R - ∫ x in (0 : ℝ)..1, f x := by
    simp only [hK, sum_sub_distrib, ← mul_sum, ← sum_div]
    rw [hsum, split hf, split hc, hzero, shift hp]
    ring
  have hbound (i : ℕ) : |∫ x in node R i..node R (i + 1), K i x * f'' x| ≤
      ∫ x in node R i..node R (i + 1), 1 / (16 * R ^ 2) * |f'' x| := by
    have hle : node R i ≤ node R (i + 1) := by
      have := hstep i
      have : 0 < 1 / (R : ℝ) := by positivity
      linarith
    refine (abs_integral_le_integral_abs hle).trans (integral_mono_on hle
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have e : node R (i + 1) = node R i + 1 / R := by linarith [hstep i]
    have e2 : 1 / (16 * (R : ℝ) ^ 2) = (1 / R) ^ 2 / 16 := by field
    have hx1 := hx.1
    have hx2 := hx.2
    simp only [K]
    rw [e] at hx2 ⊢
    rw [e2]
    generalize 1 / (R : ℝ) = d at *
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2)]
    · nlinarith [sq_nonneg (x - node R i - d / 2)]
  rw [abs_sub_comm, ← herr]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hbound i).trans_eq ?_)
  rw [split (by fun_prop), intervalIntegral.integral_const_mul, shift (g := fun x => |f'' x|) fun x => congrArg abs (hp'' x)]

/-- **The periodic midpoint rule for `|g|`.** The factor `2` in comparison with `midpoint_smooth` is
the contribution of the jumps of the derivative at the zeros of `g`. -/
theorem midpoint_abs {g g' g'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g' x) x)
    (h2 : ∀ x, HasDerivAt g' (g'' x) x) (hc : Continuous g'') (hp : Function.Periodic g 1)
    (hp' : Function.Periodic g' 1) (hp'' : Function.Periodic g'' 1) {M : ℝ}
    (hM : ∀ x, |g'' x| ≤ M) {R : ℕ} (hR : 0 < R) :
    |(∫ x in (0 : ℝ)..1, |g x|) - (∑ i ∈ range R, |g (node R i)|) / R| ≤ 1 / (8 * R ^ 2) * M := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hg : Continuous g := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨e, he, heδ⟩ : ∃ e : ℝ, 0 < e ∧ 2 * e = δ := ⟨δ / 2, by positivity, by ring⟩
  let r : ℝ → ℝ := fun x => √(g x ^ 2 + e ^ 2)
  have hpos (x : ℝ) : 0 < g x ^ 2 + e ^ 2 := by positivity
  have hr (x : ℝ) : 0 < r x := Real.sqrt_pos.2 (hpos x)
  have hr2 (x : ℝ) : r x ^ 2 = g x ^ 2 + e ^ 2 := Real.sq_sqrt (hpos x).le
  have hrc : Continuous r := by fun_prop
  let s : ℝ → ℝ := fun x => g x * g' x / r x
  let A : ℝ → ℝ := fun x => e ^ 2 * g' x ^ 2 / r x ^ 3
  let B : ℝ → ℝ := fun x => g x / r x * g'' x
  have d1 (x : ℝ) : HasDerivAt r (s x) x := by
    refine ((((h1 x).pow 2).add_const (e ^ 2)).sqrt (hpos x).ne').congr_deriv ?_
    change _ / (2 * r x) = g x * g' x / r x
    have h3 := (hr x).ne'
    field_simp
    push_cast
    ring
  have d2 (x : ℝ) : HasDerivAt s (A x + B x) x := by
    refine (((h1 x).mul (h2 x)).div (d1 x) (hr x).ne').congr_deriv ?_
    have h3 := (hr x).ne'
    simp only [A, B, s, Pi.mul_apply]
    field_simp
    rw [hr2]
    ring
  have hAc : Continuous A := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hr x) 3).ne'
  have hBc : Continuous B := (hg.div hrc fun x => (hr x).ne').mul hc
  have hA (x : ℝ) : 0 ≤ A x := by have := hr x; positivity
  have hB (x : ℝ) : |B x| ≤ M := by
    simp only [B]
    rw [abs_mul]
    have h3 : |g x / r x| ≤ 1 := by
      rw [abs_div, abs_of_pos (hr x), div_le_one (hr x)]
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg e])
    exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans (hM x)
  have pr : Function.Periodic r 1 := fun x => by simp only [r, hp x]
  have ps : Function.Periodic s 1 := fun x => by simp only [s, hp x, hp' x, pr x]
  have pA : Function.Periodic (fun x => A x + B x) 1 := fun x => by
    simp only [A, B, hp x, hp' x, hp'' x, pr x]
  have iB : |∫ x in (0 : ℝ)..1, B x| ≤ M := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M)
      (f := B) fun x _ => hB x
    simpa using this
  -- the smoothed jumps
  have iA : ∫ x in (0 : ℝ)..1, A x ≤ M := by
    have h3 : ∫ x in (0 : ℝ)..1, (A x + B x) = 0 := by
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => d2 x)
        ((hAc.add hBc).intervalIntegrable _ _)]
      have := ps 0
      rw [zero_add] at this
      rw [this, sub_self]
    rw [integral_add (hAc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _)] at h3
    linarith [(abs_le.1 iB).1]
  have iAB : ∫ x in (0 : ℝ)..1, |A x + B x| ≤ 2 * M := by
    calc _ ≤ ∫ x in (0 : ℝ)..1, (A x + M) := by
          refine integral_mono_on zero_le_one ((hAc.add hBc).abs.intervalIntegrable _ _)
            ((hAc.add continuous_const).intervalIntegrable _ _) fun x _ => ?_
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hA x)]; linarith [hB x])
      _ ≤ 2 * M := by
          rw [integral_add (hAc.intervalIntegrable _ _) intervalIntegrable_const]
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
          linarith
  have hmain := midpoint_smooth d1 d2 (hAc.add hBc) pr ps pA hR
  -- the smoothing changes both means by at most `e`
  have near (x : ℝ) : |(|g x| - r x)| ≤ e := by
    have h3 : |g x| ≤ r x := Real.abs_le_sqrt (by nlinarith [sq_nonneg e])
    have h4 : r x ≤ |g x| + e := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_abs (g x), abs_nonneg (g x)]
    rw [abs_le]; constructor <;> linarith
  have n1 : |(∫ x in (0 : ℝ)..1, |g x|) - ∫ x in (0 : ℝ)..1, r x| ≤ e := by
    rw [← integral_sub (hg.abs.intervalIntegrable _ _) (hrc.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := e)
      (f := fun x => |g x| - r x) fun x _ => near x
    simpa using this
  have n2 : |(∑ i ∈ range R, r (node R i)) / R - (∑ i ∈ range R, |g (node R i)|) / R| ≤ e := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hR', div_le_iff₀ hR']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
      (abs_sub_comm _ _).trans_le (near (node R i))).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hcomb : 1 / (16 * (R : ℝ) ^ 2) * ∫ x in (0 : ℝ)..1, |A x + B x| ≤ 1 / (8 * R ^ 2) * M := by
    refine (mul_le_mul_of_nonneg_left iAB (by positivity)).trans_eq ?_
    field
  rw [← heδ]
  rw [abs_le] at *
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, hmain.1, hmain.2]

end ReflectedFiber.TriangleError
