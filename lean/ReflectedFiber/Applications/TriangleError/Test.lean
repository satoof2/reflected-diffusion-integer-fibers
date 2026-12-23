import ReflectedFiber.Applications.TriangleError
import ReflectedFiber.Applications.TriangleFold

/-!
# The statements of TriangleError, without auxiliary definitions

This file does not use the module system because `TriangleFold.Table` does not. The examples have no
hypotheses, so the estimates apply to the profile of the tables as it is defined in TriangleFold.
-/

open Finset MeasureTheory
open ReflectedFiber ReflectedFiber.TriangleError
open ReflectedFiber.TriangleFold (Index Half P)

/-- The integral of the appendix, written out. -/
noncomputable def testDistance (t : ℝ) : ℝ := ∫ p in Set.Icc (0 : ℝ × ℝ) (1, 1),
  |∑' k : {k : ℤ × ℤ // 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)},
    Real.exp (-2 * Real.pi ^ 2 * t * ((k.1.1 : ℝ) ^ 2 + k.1.1 * k.1.2 + (k.1.2 : ℝ) ^ 2)) *
      Real.cos (2 * Real.pi * (k.1.1 * p.1 + k.1.2 * p.2))|

/-- The truncated integral, written out. -/
noncomputable def testTruncated (t : ℝ) : ℝ := ∫ p in Set.Icc (0 : ℝ × ℝ) (1, 1),
  |∑ k ∈ (Icc (-4 : ℤ) 4 ×ˢ Icc (-4 : ℤ) 4).filter fun k =>
      (0 < k.2 ∨ k.2 = 0 ∧ 0 < k.1) ∧ k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 ≤ 16,
    Real.exp (-2 * Real.pi ^ 2 * t * ((k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 : ℤ) : ℝ)) *
      Real.cos (2 * Real.pi * (k.1 * p.1 + k.2 * p.2))|

theorem testDistance_eq (t : ℝ) : testDistance t = distance t := (distance_eq t).symm

theorem testTruncated_eq (t : ℝ) : testTruncated t =
    ∫ p in Set.Icc (0 : P) (1, 1), |TriangleCertificate.truncated t p.1 p.2| := by
  have h : ((Icc (-4 : ℤ) 4 ×ˢ Icc (-4 : ℤ) 4).filter fun k =>
      (0 < k.2 ∨ k.2 = 0 ∧ 0 < k.1) ∧ k.1 ^ 2 + k.1 * k.2 + k.2 ^ 2 ≤ 16) =
      TriangleCertificate.retained := by
    ext k
    rw [TriangleCertificate.retained, mem_filter, mem_filter]
    exact Iff.rfl
  rw [testTruncated, h]
  simp only [TriangleCertificate.truncated, TriangleCertificate.form]

theorem lower_eq : (0.071266462 : ℝ) = TriangleCertificate.tLower := by
  norm_num [TriangleCertificate.tLower]

theorem upper_eq : (0.071266463 : ℝ) = TriangleCertificate.tUpper := by
  norm_num [TriangleCertificate.tUpper]

/-- The profile of the tables in TriangleFold is the same integral. -/
theorem profile_eq (t : ℝ) : TriangleFold.profile t = distance t := by
  rw [TriangleFold.profile, distance_eq]

/-- The tail at the two ends. -/
example : |testDistance 0.071266462 - testTruncated 0.071266462| < 2.49e-10 := by
  rw [lower_eq, testDistance_eq, testTruncated_eq]
  exact ((tail_error tLower_pos multiplier_lower.le).trans_lt tailBound_lt).trans_eq (by norm_num)

example : |testDistance 0.071266463 - testTruncated 0.071266463| < 2.49e-10 := by
  rw [upper_eq, testDistance_eq, testTruncated_eq]
  exact ((tail_error tUpper_pos multiplier_upper.le).trans_lt tailBound_lt).trans_eq (by norm_num)

/-- The quadrature error at the two ends. -/
example : |testTruncated 0.071266462 - TriangleCertificate.gridMean 0.071266462| < 1.45e-9 := by
  rw [lower_eq, testTruncated_eq]
  exact ((quadrature_error multiplier_lower.le).trans_lt axisError_lt).trans_eq (by norm_num)

example : |testTruncated 0.071266463 - TriangleCertificate.gridMean 0.071266463| < 1.45e-9 := by
  rw [upper_eq, testTruncated_eq]
  exact ((quadrature_error multiplier_upper.le).trans_lt axisError_lt).trans_eq (by norm_num)

/-- The expressions of the paper. -/
example : tailBound = 40 * (1 / 4) ^ 19 + 20 * (1 / 4 : ℝ) ^ (75 / 4 : ℝ) * (1000 / 999) := rfl

example : 2 * axisError 65536 =
    4 * (2 * Real.pi) ^ 2 * (84124969 / 134217728) / (16 * 65536 ^ 2) := by
  rw [axisError]; push_cast; ring

/-- The hypotheses of the sign tests of TriangleCertificate are satisfied. -/
example : 1 / 4 < TriangleFold.profile TriangleCertificate.tLower := by
  rw [profile_eq]
  exact TriangleCertificate.lower_sign analytic_lower

example : TriangleFold.profile TriangleCertificate.tUpper < 1 / 4 := by
  rw [profile_eq]
  exact TriangleCertificate.upper_sign analytic_upper
