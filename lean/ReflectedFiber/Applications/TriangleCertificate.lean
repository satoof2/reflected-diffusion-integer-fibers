module

public import ReflectedFiber.Applications.TriangleCertificate.Symmetry
public import ReflectedFiber.Applications.TriangleCertificate.Lower
public import ReflectedFiber.Applications.TriangleCertificate.Upper

/-!
# The integer certificate for the triangle

Appendix "Numerical comparison for the triangle" of the paper (`paper/triangle.tex`, paragraph
"Evaluation", and `paper/certificate.tex`).

`truncated t u v` is the sum over the 30 retained frequencies and `gridMean t` the mean of its
absolute value over the midpoints of a grid of side `2^16`. At the two ends of the bracket:

* `gridMean_lower`, `gridMean_upper`: `gridMean t` differs from the fraction printed in the paper by
  less than `1.6 * 10^(-13)`. The two integers of the paper occur only in these statements. They are
  not used as input: the sum is recomputed by the kernel with error at most `2^(-43)` in each block.
* `lower_margin`, `upper_margin`: the difference from `1/4` exceeds `1.75 * 10^(-9)` with the signs
  `+` and `-`.
* `lower_sign`, `upper_sign`: any number within `1.70 * 10^(-9)` of `gridMean t` is on the same side
  of `1/4`. The Fourier tail and the quadrature error have to be bounded separately.

The recursion differs from `check_triangle.py` in the arithmetic only. The threshold `8 s / R` and
the four children are the same, but blocks of side `32` are summed at once, the scale is `2^64` and
the symmetries of the function are used.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-- The mean of `|truncated t|` over the midpoints of the periodic grid of side `2^16`. It is
irreducible because the unifier otherwise tries to evaluate the `2^32` terms. -/
@[irreducible] def gridMean (t : ℝ) : ℝ :=
  (∑ i ∈ range (2 ^ 16), ∑ j ∈ range (2 ^ 16),
    |truncated t ((2 * i + 1) / 2 ^ 17) ((2 * j + 1) / 2 ^ 17)|) / (2 ^ 16) ^ 2

theorem gridMean_eq (t : ℝ) : gridMean t = (∑ a ∈ range 16, ∑ b ∈ range 16,
    blockSum (multiplier t) 12 (center a) (center b)) / 4 ^ 16 := by
  have h := grid_eq fun m n => |wave (multiplier t) m n|
  simp only [blockSum]
  rw [← h, gridMean]
  refine congrArg₂ (· / ·) ?_ (by norm_num)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← truncated_grid]
    push_cast
    rfl

/-- The mean is known from the integer computed by the recursion. -/
theorem gridMean_near {c : ℤ} {t : ℝ} (hc : Admissible c t) :
    |(weighted c allJobs : ℝ) / (2 ^ 192 * 4 ^ 16) - gridMean t| ≤ 1 / 2 ^ 43 := by
  rw [gridMean_eq, ← div_div, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ 16),
    div_le_iff₀ (by positivity), mul_comm]
  exact total_near hc

theorem RNear.admissible {c : ℤ} {t : ℝ} (h : RNear 4 c (multiplier t)) (hc : c + 4 ≤ 2 ^ 62) :
    Admissible c t := by
  refine ⟨h, ?_⟩
  have h1 := (_root_.abs_le.1 h).1
  have h2 : (c : ℝ) + 4 ≤ 2 ^ 62 := by exact_mod_cast hc
  have h3 : ((c : ℝ) + 4) / 2 ^ 64 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact h2.trans_eq (by norm_num)
  rw [add_div] at h3
  push_cast at h1
  linarith

theorem lower_admissible : Admissible qLower tLower := qLower_near.admissible (by decide)

theorem upper_admissible : Admissible qUpper tUpper := qUpper_near.admissible (by decide)

theorem weighted_allJobs {c : ℤ} {s : ℕ → ℕ} (h : ∀ k < 10, weighted c (jobs k) = s k) :
    weighted c allJobs = ((List.range 10).map s).sum := by
  rw [allJobs, weighted_flatMap]
  exact congrArg List.sum (List.map_congr_left fun k hk => h k (List.mem_range.1 hk))

/-- The numerator printed for the lower end. -/
def paperLower : ℕ := 10737418367974227514483383466484827197183709612272452608

/-- The numerator printed for the upper end. -/
def paperUpper : ℕ := 10737418161252765826260158679644275431715161817481839312

theorem lower_integer : |(weighted qLower allJobs : ℝ) / (2 ^ 192 * 4 ^ 16) -
    paperLower / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| ≤ 2 / 10 ^ 15 := by
  rw [weighted_allJobs weightedLower, abs_le]
  norm_num [sumsLower, paperLower, List.range_succ]

theorem upper_integer : |(weighted qUpper allJobs : ℝ) / (2 ^ 192 * 4 ^ 16) -
    paperUpper / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| ≤ 2 / 10 ^ 15 := by
  rw [weighted_allJobs weightedUpper, abs_le]
  norm_num [sumsUpper, paperUpper, List.range_succ]

theorem error_budget {x y z : ℝ} (h1 : |x - y| ≤ 1 / 2 ^ 43) (h2 : |x - z| ≤ 2 / 10 ^ 15) :
    |y - z| < 16 / 10 ^ 14 := by
  have h3 := abs_sub_le y x z
  rw [abs_sub_comm y x] at h3
  refine h3.trans_lt ((add_le_add h1 h2).trans_lt ?_)
  norm_num

/-- The table entry at `t₀ = 71266462`, with the error bound of the paper. -/
theorem gridMean_lower :
    |gridMean tLower - paperLower / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| < 16 / 10 ^ 14 :=
  error_budget (gridMean_near lower_admissible) lower_integer

/-- The table entry at `t₀ = 71266463`, with the error bound of the paper. -/
theorem gridMean_upper :
    |gridMean tUpper - paperUpper / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| < 16 / 10 ^ 14 :=
  error_budget (gridMean_near upper_admissible) upper_integer

/-- The sign at the lower end. -/
theorem lower_margin : 175 / 10 ^ 11 < gridMean tLower - 1 / 4 := by
  have h := (abs_lt.1 gridMean_lower).1
  have h2 : (175 / 10 ^ 11 : ℝ) + 1 / 4 + 16 / 10 ^ 14 <
      paperLower / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2) := by
    norm_num [paperLower]
  linarith

/-- The sign at the upper end. -/
theorem upper_margin : gridMean tUpper - 1 / 4 < -(175 / 10 ^ 11) := by
  have h := (abs_lt.1 gridMean_upper).2
  have h2 : (paperUpper / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2) : ℝ) + 16 / 10 ^ 14 <
      1 / 4 - 175 / 10 ^ 11 := by
    norm_num [paperUpper]
  linarith

/-- An analytic error of `1.70 * 10^(-9)` does not change the sign at the lower end. -/
theorem lower_sign {x : ℝ} (h : |x - gridMean tLower| ≤ 170 / 10 ^ 11) : 1 / 4 < x := by
  have h1 := (abs_le.1 h).1
  have h2 := lower_margin
  have h3 : (170 / 10 ^ 11 : ℝ) < 175 / 10 ^ 11 := by norm_num
  linarith

/-- An analytic error of `1.70 * 10^(-9)` does not change the sign at the upper end. -/
theorem upper_sign {x : ℝ} (h : |x - gridMean tUpper| ≤ 170 / 10 ^ 11) : x < 1 / 4 := by
  have h1 := (abs_le.1 h).2
  have h2 := upper_margin
  have h3 : (170 / 10 ^ 11 : ℝ) < 175 / 10 ^ 11 := by norm_num
  linarith

end

end ReflectedFiber.TriangleCertificate
