module

import ReflectedFiber.Applications.TriangleCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The statements of the triangle certificate, without auxiliary definitions

The examples have no hypotheses besides the analytic error in the last two, which belongs to the
Fourier tail and to the quadrature.
-/

open Finset ReflectedFiber.TriangleCertificate

/-- The grid mean of the truncated sum, written out. -/
noncomputable def testMean (t : ℝ) : ℝ :=
  (∑ i ∈ range 65536, ∑ j ∈ range 65536,
    |∑ p ∈ (Icc (-4 : ℤ) 4 ×ˢ Icc (-4 : ℤ) 4).filter fun p =>
        (0 < p.2 ∨ p.2 = 0 ∧ 0 < p.1) ∧ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 16,
      Real.exp (-2 * Real.pi ^ 2 * t * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)) *
        Real.cos (2 * Real.pi * (p.1 * ((2 * i + 1) / 131072) + p.2 * ((2 * j + 1) / 131072)))|) /
    65536 ^ 2

theorem testMean_eq (t : ℝ) : testMean t = gridMean t := by
  have h1 : (65536 : ℕ) = 2 ^ 16 := by norm_num
  have h2 : (65536 : ℝ) = 2 ^ 16 := by norm_num
  have h3 : (131072 : ℝ) = 2 ^ 17 := by norm_num
  rw [testMean, gridMean, h1, h2, h3]
  simp only [truncated, form, Int.cast_add, Int.cast_mul, Int.cast_pow]
  rfl

example : |testMean (0.071266462) -
    10737418367974227514483383466484827197183709612272452608 / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| <
      1.6e-13 := by
  have h := gridMean_lower
  rw [← testMean_eq, tLower, paperLower] at h
  norm_num at h ⊢
  exact h

example : |testMean (0.071266463) -
    10737418161252765826260158679644275431715161817481839312 / (10 ^ 14 * 10 ^ 32 * 65536 ^ 2)| <
      1.6e-13 := by
  have h := gridMean_upper
  rw [← testMean_eq, tUpper, paperUpper] at h
  norm_num at h ⊢
  exact h

example : 1.75e-9 < testMean 0.071266462 - 1 / 4 := by
  have h := lower_margin
  rw [← testMean_eq, tLower] at h
  norm_num at h ⊢
  exact h

example : testMean 0.071266463 - 1 / 4 < -1.75e-9 := by
  have h := upper_margin
  rw [← testMean_eq, tUpper] at h
  norm_num at h ⊢
  exact h

example : retained.card = 30 := card_retained

example (p : ℤ × ℤ) (hp : p ≠ 0) :
    Positive p ∧ ¬ Positive (-p) ∨ Positive (-p) ∧ ¬ Positive p := half_plane hp

example (d : ℝ) (h : |d - gridMean tLower| ≤ 1.7e-9) : 1 / 4 < d :=
  lower_sign (h.trans (by norm_num))

example (d : ℝ) (h : |d - gridMean tUpper| ≤ 1.7e-9) : d < 1 / 4 :=
  upper_sign (h.trans (by norm_num))
