module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Neumann heat kernel of the unit interval as a cosine series

* `cosKernel`: `1 + 2 ∑ exp (-π² l² t) cos (l π x) cos (l π y)`.
* `cosKernel_lipschitz`: a Lipschitz bound in the space variables, uniform over `t ≥ b`.
-/

@[expose] public section

open scoped Real

namespace ReflectedFiber.Dilation

/-- The Neumann heat kernel of `∂²` on `[0, 1]`. -/
noncomputable def cosKernel (t x y : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, Real.exp (-(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t)) *
    (Real.cos (((n : ℝ) + 1) * π * x) * Real.cos (((n : ℝ) + 1) * π * y))

/-! ### Regularity in the space variables -/

theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 := Real.abs_sin_le_one ((x + y) / 2)
  have h2 : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at h2
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), abs_nonneg (Real.sin ((x + y) / 2))]

private theorem term_le {b t : ℝ} (hb : 0 < b) (ht : b ≤ t) (n : ℕ) :
    Real.exp (-(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t)) ≤ Real.exp (-(π ^ 2 * b)) ^ (n + 1) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h3 : ((n : ℝ) + 1) * b ≤ ((n : ℝ) + 1) ^ 2 * t := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg π)]

private theorem summable_term {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Summable fun n : ℕ => Real.exp (-(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t)) *
      (Real.cos (((n : ℝ) + 1) * π * x) * Real.cos (((n : ℝ) + 1) * π * y)) := by
  have hr : Real.exp (-(π ^ 2 * t)) < 1 := Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith [mul_pos (pow_pos this 2) ht])
  refine Summable.of_norm_bounded
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos _).le hr)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le ?_).trans (term_le ht le_rfl n)
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)

private theorem prod_cos_le (a x y x' y' : ℝ) (ha : 0 ≤ a) :
    |Real.cos (a * x) * Real.cos (a * y) - Real.cos (a * x') * Real.cos (a * y')| ≤
      a * (|x - x'| + |y - y'|) := by
  have h1 := abs_cos_sub_cos_le (a * x) (a * x')
  have h2 := abs_cos_sub_cos_le (a * y) (a * y')
  rw [← mul_sub, abs_mul, abs_of_nonneg ha] at h1 h2
  rw [show Real.cos (a * x) * Real.cos (a * y) - Real.cos (a * x') * Real.cos (a * y') =
    (Real.cos (a * x) - Real.cos (a * x')) * Real.cos (a * y) +
      Real.cos (a * x') * (Real.cos (a * y) - Real.cos (a * y')) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1)
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2)

/-- The kernel is Lipschitz in the space variables, uniformly over `t ≥ b`. -/
theorem cosKernel_lipschitz {b : ℝ} (hb : 0 < b) : ∃ M : ℝ, 0 < M ∧ ∀ t ≥ b, ∀ x y x' y' : ℝ,
    |cosKernel t x y - cosKernel t x' y'| ≤ M * (|x - x'| + |y - y'|) := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r = Real.exp (-(π ^ 2 * b)) :=
    ⟨_, Real.exp_pos _, Real.exp_lt_one_iff.2 (by have := Real.pi_pos; nlinarith [mul_pos (pow_pos this 2) hb]), rfl⟩
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * r ^ (n + 1) := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0.le])
    refine ((summable_nat_add_iff 1).2 h1).congr fun n => ?_
    rw [pow_one, Nat.cast_add, Nat.cast_one]
  obtain ⟨A, hA⟩ := hsum
  have hA0 : 0 ≤ A := hA.nonneg fun n => by positivity
  have hpi := Real.pi_pos
  refine ⟨2 * (π * A) + 1, by positivity, fun t ht x y x' y' => ?_⟩
  have ht0 : 0 < t := hb.trans_le ht
  have hd0 : 0 ≤ |x - x'| + |y - y'| := by positivity
  have key (n : ℕ) : ‖Real.exp (-(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t)) *
        (Real.cos (((n : ℝ) + 1) * π * x) * Real.cos (((n : ℝ) + 1) * π * y)) -
      Real.exp (-(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t)) *
        (Real.cos (((n : ℝ) + 1) * π * x') * Real.cos (((n : ℝ) + 1) * π * y'))‖ ≤
      π * (|x - x'| + |y - y'|) * (((n : ℝ) + 1) * r ^ (n + 1)) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ r ^ (n + 1) * (((n : ℝ) + 1) * π * (|x - x'| + |y - y'|)) :=
          mul_le_mul (hr ▸ term_le hb ht n) (prod_cos_le _ _ _ _ _ (by positivity)) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have h4 := tsum_of_norm_bounded (hA.mul_left (π * (|x - x'| + |y - y'|))) key
  rw [(summable_term ht0 x y).tsum_sub (summable_term ht0 x' y'), Real.norm_eq_abs] at h4
  rw [cosKernel, cosKernel, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_two]
  calc _ ≤ 2 * (π * (|x - x'| + |y - y'|) * A) := mul_le_mul_of_nonneg_left h4 zero_le_two
    _ = 2 * (π * A) * (|x - x'| + |y - y'|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd0

end ReflectedFiber.Dilation
