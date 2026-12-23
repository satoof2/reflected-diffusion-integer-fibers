module

public import ReflectedFiber.Applications.TriangleError.Tail
public import ReflectedFiber.Applications.TriangleError.Trigonometric
public import ReflectedFiber.Applications.TriangleCertificate

/-!
# Fourier tail and quadrature error for the triangle

Appendix "Numerical comparison for the triangle" of the paper (`paper/triangle.tex`, paragraphs
"Tail" and "Quadrature", and the total at the end of "Evaluation").

`distance t` is the integral of the appendix. By `worstTV_eq_distance` it is the worst TV distance
of the reflected diffusion on the triangle. `gridMean t` is the mean computed by the
certificate.

* `tail_error`: truncation to the 30 pairs changes the integral by at most `tailBound`, and
  `tailBound < 2.49 * 10^(-10)`.
* `quadrature_error`: the grid of side `65536` has error at most `2 * axisError 65536`, and this is
  less than `1.45 * 10^(-9)`.
* `analytic_error`: the sum of the two is less than `1.699 * 10^(-9)`.
* `total_lower`, `total_upper`: with the rounding error the distance differs from the printed
  fractions by less than `1.69916 * 10^(-9)`. `budget` compares this with the allowance
  `1.70 * 10^(-9)` and the threshold `1.75 * 10^(-9)` of the paper.
* `distance_lower`, `distance_upper`: the remaining distance from `1/4` at the two ends.

The two estimates hold for every `t > 0` with `exp (-2 π² t) ≤ 1/4`. `multiplier_lower` and
`multiplier_upper` verify this at the two ends.
-/

@[expose] public section

open Finset MeasureTheory
open ReflectedFiber.TriangleCertificate
open ReflectedFiber.TriangleFold (Index Half P tri speed)

namespace ReflectedFiber.TriangleError

noncomputable section

/-- The integral of the appendix. -/
def distance (t : ℝ) : ℝ := ∫ p in Set.Icc (0 : P) (1, 1), |series t p|

/-- The integral in the notation of TriangleFold. -/
theorem distance_eq (t : ℝ) : distance t = ∫ p in Set.Icc (0 : P) (1, 1),
    |∑' k : Half, Real.exp (-2 * Real.pi ^ 2 * t * TriangleFold.Q (k : Index).1 (k : Index).2) *
      Real.cos (2 * Real.pi * ((k : Index).1 * p.1 + (k : Index).2 * p.2))| := by
  simp only [distance, series, term, form_eq]

/-- The integral is the worst TV distance of the reflected diffusion on the triangle. -/
theorem worstTV_eq_distance {q : ℝ → TriangleFold.V → TriangleFold.V → ℝ} {t : ℝ}
    (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) : Body.worstTV tri q t = distance t :=
  (TriangleFold.worstTV_eq_half hq ht).trans (distance_eq t).symm

theorem continuous_series {t : ℝ} (ht : 0 < t) : Continuous (series t) := by
  refine continuous_tsum (fun k => ?_) ((TriangleFold.summable_mult ht).comp_injective
    (Subtype.val_injective (p := (· ∈ Half))))
    fun k p => abs_term_le t p k
  unfold term
  fun_prop

/-- **Truncation to the 30 pairs.** -/
theorem tail_error {t : ℝ} (ht : 0 < t) (hq : multiplier t ≤ 1 / 4) :
    |distance t - (∫ p in Set.Icc (0 : P) (1, 1), |truncated t p.1 p.2|)| ≤ tailBound := by
  have h1 : IntegrableOn (fun p => |series t p|) (Set.Icc (0 : P) (1, 1)) :=
    (continuous_series ht).abs.continuousOn.integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun p : P => |truncated t p.1 p.2|) (Set.Icc (0 : P) (1, 1)) :=
    (continuous_truncated t).abs.continuousOn.integrableOn_compact isCompact_Icc
  rw [distance, ← integral_sub h1 h2]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : P) (1, 1))
    (f := fun p => |series t p| - |truncated t p.1 p.2|) (C := tailBound)
    (by rw [TriangleFold.squareArea]; exact ENNReal.one_lt_top)
    fun p _ => (abs_abs_sub_abs_le _ _).trans (abs_series_sub_truncated ht hq p)
  rwa [measureReal_def, TriangleFold.squareArea, ENNReal.toReal_one, mul_one] at h

theorem gridMean_eq_node (t : ℝ) : gridMean t =
    (∑ i ∈ range 65536, ∑ j ∈ range 65536, |truncated t (node 65536 i) (node 65536 j)|) /
      ((65536 : ℕ) : ℝ) ^ 2 := by
  have h1 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have h2 : ((65536 : ℕ) : ℝ) = 2 ^ 16 := by norm_num
  have h3 (i : ℕ) : node 65536 i = (2 * i + 1) / 2 ^ 17 := by rw [node, h2]; norm_num
  simp only [h3]
  rw [gridMean, h1, h2]

/-- **The periodic midpoint rule on the grid of side `65536`.** -/
theorem quadrature_error {t : ℝ} (hq : multiplier t ≤ 1 / 4) :
    |(∫ p in Set.Icc (0 : P) (1, 1), |truncated t p.1 p.2|) - gridMean t| ≤
      2 * axisError 65536 := by
  rw [gridMean_eq_node]
  exact quadrature hq (by norm_num)

/-- The two analytic errors together. -/
theorem analytic_error {t : ℝ} (ht : 0 < t) (hq : multiplier t ≤ 1 / 4) :
    |distance t - gridMean t| < 1699 / 10 ^ 12 := by
  have h1 := tail_error ht hq
  have h2 := quadrature_error hq
  have h3 := tailBound_lt
  have h4 := axisError_lt
  have h5 := abs_sub_le (distance t) (∫ p in Set.Icc (0 : P) (1, 1), |truncated t p.1 p.2|)
    (gridMean t)
  have h6 : (249 / 10 ^ 12 + 145 / 10 ^ 11 : ℝ) = 1699 / 10 ^ 12 := by norm_num
  linarith

theorem tLower_pos : 0 < tLower := by norm_num [tLower]

theorem tUpper_pos : 0 < tUpper := by norm_num [tUpper]

theorem multiplier_lt {c : ℤ} {t : ℝ} (h : RNear 4 c (multiplier t)) (hc : c + 4 < 2 ^ 62) :
    multiplier t < 1 / 4 := by
  have h1 := (_root_.abs_le.1 h).1
  have h2 : (c : ℝ) + 4 < 2 ^ 62 := by exact_mod_cast hc
  have h3 : ((c : ℝ) + 4) / 2 ^ 64 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    exact h2.trans_eq (by norm_num)
  rw [add_div] at h3
  push_cast at h1
  linarith

theorem multiplier_lower : multiplier tLower < 1 / 4 := multiplier_lt qLower_near (by decide)

theorem multiplier_upper : multiplier tUpper < 1 / 4 := multiplier_lt qUpper_near (by decide)

/-- The analytic error at the lower end, in the form used by `TriangleCertificate.lower_sign`. -/
theorem analytic_lower : |distance tLower - gridMean tLower| ≤ 170 / 10 ^ 11 :=
  (analytic_error tLower_pos multiplier_lower.le).le.trans (by norm_num)

/-- The analytic error at the upper end, in the form used by `TriangleCertificate.upper_sign`. -/
theorem analytic_upper : |distance tUpper - gridMean tUpper| ≤ 170 / 10 ^ 11 :=
  (analytic_error tUpper_pos multiplier_upper.le).le.trans (by norm_num)

/-- The total of the three errors: tail, quadrature and rounding. -/
def totalError : ℚ := 249 / 10 ^ 12 + 145 / 10 ^ 11 + 16 / 10 ^ 14

/-- The total, what is left of the allowance `1.70 * 10^(-9)`, and what is left of the threshold
`1.75 * 10^(-9)`. -/
theorem budget : totalError = 169916 / 10 ^ 14 ∧ 170 / 10 ^ 11 - totalError = 84 / 10 ^ 14 ∧
    175 / 10 ^ 11 - totalError = 5084 / 10 ^ 14 := by
  norm_num [totalError]

theorem total_error {x y z : ℝ} (h1 : |x - y| < 1699 / 10 ^ 12) (h2 : |y - z| < 16 / 10 ^ 14) :
    |x - z| < (totalError : ℝ) := by
  have h3 := abs_sub_le x y z
  rw [budget.1]
  push_cast
  linarith

/-- **The printed fraction at the lower end**, with all errors. -/
theorem total_lower :
    |distance tLower - paperLower / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| < (totalError : ℝ) :=
  total_error (analytic_error tLower_pos multiplier_lower.le) gridMean_lower

/-- **The printed fraction at the upper end**, with all errors. -/
theorem total_upper :
    |distance tUpper - paperUpper / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| < (totalError : ℝ) :=
  total_error (analytic_error tUpper_pos multiplier_upper.le) gridMean_upper

/-- The margin that remains at the lower end. -/
theorem distance_lower : 128 / 10 ^ 11 < distance tLower - 1 / 4 := by
  have h := (abs_lt.1 total_lower).1
  rw [budget.1] at h
  have h2 : (128 / 10 ^ 11 : ℝ) + 1 / 4 + 169916 / 10 ^ 14 <
      paperLower / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2) := by
    norm_num [paperLower]
  push_cast at h
  linarith

/-- The margin that remains at the upper end. -/
theorem distance_upper : distance tUpper - 1 / 4 < -(134 / 10 ^ 12) := by
  have h := (abs_lt.1 total_upper).2
  rw [budget.1] at h
  have h2 : (paperUpper / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2) : ℝ) + 169916 / 10 ^ 14 <
      1 / 4 - 134 / 10 ^ 12 := by
    norm_num [paperUpper]
  push_cast at h
  linarith

end

end ReflectedFiber.TriangleError
