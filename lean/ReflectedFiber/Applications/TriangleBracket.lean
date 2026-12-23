import ReflectedFiber.Applications.TriangleBracket.Walk
import ReflectedFiber.Applications.TriangleError

/-!
# The mixing time of the triangular tables: a numerical bracket

`paper/tables.tex`, Chapter "Which bounds improve for two-row tables?", the boxed bracket and the
sentence after it; `paper/special.tex`, end of Chapter "Folding the equilateral triangle";
`paper/triangle.tex`.

`tableTime n` is the worst-case mixing time at accuracy `1/4` of the walk on the `2 × 3` tables with
row sums `(n, 2n)` and column sums `(n, n, n)`; the total count is `N = 3n`.

* `profile_lower`, `profile_upper`: the limiting distance at the two ends is on opposite sides of
  `1/4`. The analytic error is that of TriangleError and the finite sum that of TriangleCertificate.
* `exists_threshold`: there is exactly one time at which the limiting distance is `1/4`, and it lies
  strictly between the two ends, because the distance decreases strictly.
* `bracket`: `T / N²` converges, and the limit is strictly between `0.071266462` and `0.071266463`.
* `eventually_bracket`: `0.641398158 < T / n² < 0.641398167` for all sufficiently large `n`.
* `particle_bracket`, `particle_eventually`: the same for the three-site particle chain.

No starting value of `n` is given, and nothing is said about the states that maximize the distance.
-/

noncomputable section

namespace ReflectedFiber.TriangleBracket

open Filter Topology
open TriangleCertificate (tLower tUpper lower_sign upper_sign)
open TriangleError (distance distance_eq analytic_lower analytic_upper tLower_pos tUpper_pos)
open TriangleFold (profile profile_strict table_mixing)

theorem profile_eq (t : ℝ) : profile t = distance t := (distance_eq t).symm

/-- The distance at the lower end is above `1/4`. -/
theorem profile_lower : 1 / 4 < profile tLower := by
  rw [profile_eq]
  exact lower_sign analytic_lower

/-- The distance at the upper end is below `1/4`. -/
theorem profile_upper : profile tUpper < 1 / 4 := by
  rw [profile_eq]
  exact upper_sign analytic_upper

/-- A time at which the limiting distance is `1/4` lies strictly between the two ends. -/
theorem mem_bracket {τ : ℝ} (h0 : 0 < τ) (h : profile τ = 1 / 4) :
    0.071266462 < τ ∧ τ < 0.071266463 := by
  have h1 := (profile_strict.1.lt_iff_gt h0 tLower_pos).1 (h.trans_lt profile_lower)
  have h2 := (profile_strict.1.lt_iff_gt tUpper_pos h0).1 (profile_upper.trans_eq h.symm)
  constructor
  · exact lt_of_eq_of_lt (by norm_num [tLower]) h1
  · exact h2.trans_eq (by norm_num [tUpper])

/-- **The limiting coefficient.** The mixing times divided by `N²` converge to the only time `τ` at
which the limiting distance is `1/4`, and `τ` is in the bracket. -/
theorem exists_threshold : ∃ τ : ℝ, (0.071266462 < τ ∧ τ < 0.071266463) ∧ profile τ = 1 / 4 ∧
    (∀ s, 0 < s → profile s = 1 / 4 → s = τ) ∧
    Tendsto (fun n : ℕ => (tableTime n : ℝ) / (3 * n : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨τ, h0, h1, h2, h3⟩ := table_mixing (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨τ, mem_bracket h0 h1, h1, h2, (tendsto_add_atTop_iff_nat 1).1 (h3.congr fun k => ?_)⟩
  have h : (TriangleFold.data.family.scale k : ℝ) = 3 * ((k + 1 : ℕ) : ℝ) := by
    rw [(TriangleFold.data_spec k).2.2]
    push_cast
    ring
  rw [h, mixTime_family]
  rfl

/-- **The boxed bracket**, `0.071266462 < lim T / N² < 0.071266463` with `N = 3n`. -/
theorem bracket : ∃ c : ℝ, 0.071266462 < c ∧ c < 0.071266463 ∧
    Tendsto (fun n : ℕ => (tableTime n : ℝ) / (3 * n : ℝ) ^ 2) atTop (𝓝 c) := by
  obtain ⟨τ, h, -, -, hτ⟩ := exists_threshold
  exact ⟨τ, h.1, h.2, hτ⟩

/-- The same bracket on the scale `n²`. The two ends are exactly nine times the ends of
`bracket`. -/
theorem bracket_sq : ∃ c : ℝ, 0.641398158 < c ∧ c < 0.641398167 ∧
    Tendsto (fun n : ℕ => (tableTime n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 c) := by
  obtain ⟨c, h1, h2, h3⟩ := bracket
  refine ⟨9 * c, by linarith, by linarith, (h3.const_mul 9).congr fun n => ?_⟩
  rw [mul_pow, ← mul_div_assoc, show (3 : ℝ) ^ 2 = 9 by norm_num]
  exact mul_div_mul_left _ _ (by norm_num)

/-- **The inequalities for the tables**, `0.641398158 < T / n² < 0.641398167` for all sufficiently
large `n`. -/
theorem eventually_bracket : ∀ᶠ n : ℕ in atTop,
    0.641398158 < (tableTime n : ℝ) / (n : ℝ) ^ 2 ∧
      (tableTime n : ℝ) / (n : ℝ) ^ 2 < 0.641398167 := by
  obtain ⟨c, h1, h2, h3⟩ := bracket_sq
  exact (h3.eventually_const_lt h1).and (h3.eventually_lt_const h2)

/-- The bracket for the three-site particle chain. -/
theorem particle_bracket : ∃ c : ℝ, 0.071266462 < c ∧ c < 0.071266463 ∧
    Tendsto (fun n : ℕ => (particleTime n : ℝ) / (3 * n : ℝ) ^ 2) atTop (𝓝 c) := by
  simpa only [particleTime_eq] using bracket

/-- The inequalities for the three-site particle chain. -/
theorem particle_eventually : ∀ᶠ n : ℕ in atTop,
    0.641398158 < (particleTime n : ℝ) / (n : ℝ) ^ 2 ∧
      (particleTime n : ℝ) / (n : ℝ) ^ 2 < 0.641398167 := by
  simpa only [particleTime_eq] using eventually_bracket

end ReflectedFiber.TriangleBracket
