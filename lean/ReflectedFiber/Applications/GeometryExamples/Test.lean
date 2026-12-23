import ReflectedFiber.Applications.GeometryExamples

/-!
# Tests for `ReflectedFiber.Applications.GeometryExamples`

Numerical instances, and the general theorems of Geometry and Compact applied to the same data.
-/

namespace ReflectedFiber.GeometryExamples.Test

open ReflectedFiber.Geometry (coordBall mem_coordBall coord_doubling local_replacement supAbs)

/-! ### Slack -/

example : ¬ (Slack.data.fiberGraph (Slack.rhs 1)).Preconnected := by
  rw [Slack.preconnected_iff]; omega

example : ¬ (Slack.data.fiberGraph (Slack.rhs 2)).Preconnected := by
  rw [Slack.preconnected_iff]; omega

example : (Slack.data.fiberGraph (Slack.rhs 3)).Preconnected := by
  rw [Slack.preconnected_iff]; omega

/-- The smallest start with nonnegative endpoints is not legal, although `(0, 1) + (1, -1) ≥ 0`. -/
example : ![0, 1] ∉ legalStarts Slack.data ![1, -1] := by
  rw [Slack.legalStarts_unit]; simp

/-- One extra unit is not enough, wherever it is added. -/
example : ![0, 2] ∉ legalStarts Slack.data ![1, -1] ∧
    ![1, 1] ∉ legalStarts Slack.data ![1, -1] := by
  rw [Slack.legalStarts_unit]; simp

/-- The local replacement of Geometry applies to this move list, with one constant for all
totals. `Slack.dist_eq_three` gives the lower bound `3` for it. -/
example : ∃ T : ℕ, 3 ≤ T ∧ ∀ (N : ℕ) (x y : Slack.data.fiber (Slack.rhs N)),
    supAbs (x.1 - y.1) ≤ 1 → (Slack.data.fiberGraph _).Reachable x y →
      ∃ w : (Slack.data.fiberGraph _).Walk x y, w.length ≤ T := by
  obtain ⟨T, -, h⟩ := local_replacement Slack.data 1
  refine ⟨T, ?_, fun N x y hxy hr => (h _ x y hxy hr).imp fun _ hw => hw.1⟩
  obtain ⟨w, hw, -⟩ := h _ (Slack.state 3 1 (by omega)) (Slack.state 3 2 (by omega)) (by decide)
    ((Slack.preconnected_iff 3).2 (by omega) _ _)
  rw [← Slack.dist_eq_three]
  exact (SimpleGraph.dist_le w).trans hw

/-! ### Corner -/

/-- `h = 2`, `n = 5`, `r = 3`: the short side is exhausted. -/
example : (coordBall (Corner.origin 2 5) 3).card = 12 := by
  rw [Corner.card_corner (Corner.isCorner_origin 2 5) (by norm_num)]
  norm_num

/-- The radius need not be an integer. -/
example : (coordBall (Corner.origin 2 5) (3 / 2)).card = 4 := by
  rw [Corner.card_corner (Corner.isCorner_origin 2 5) (by norm_num)]
  have : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [this]
  norm_num

/-- The corner opposite to the origin has the same volumes. -/
example (h n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (coordBall (⟨![h, 0, n, 0], Corner.mem_fiber.2 (by simp)⟩ : Corner.data.fiber (Corner.rhs h n))
      r).card = (coordBall (Corner.origin h n) r).card := by
  rw [Corner.card_corner (by simp [Corner.IsCorner]) hr,
    Corner.card_corner (Corner.isCorner_origin h n) hr]

/-- The restriction to corners matters: at the center of the `2 × 2` square the ball of radius one
has `9` points and not `4`. -/
example : (coordBall (⟨![1, 1, 1, 1], Corner.mem_fiber.2 (by decide)⟩ :
    Corner.data.fiber (Corner.rhs 2 2)) 1).card = 9 := by
  have h : coordBall (⟨![1, 1, 1, 1], Corner.mem_fiber.2 (by decide)⟩ :
      Corner.data.fiber (Corner.rhs 2 2)) 1 = Finset.univ := by
    ext y
    have hy := Corner.mem_fiber.1 y.2
    have := (Corner.supAbs_sub_le_iff (⟨![1, 1, 1, 1], Corner.mem_fiber.2 (by decide)⟩ :
      Corner.data.fiber (Corner.rhs 2 2)) y 1).2 (by simp [abs_le]; omega)
    simp only [mem_coordBall, Finset.mem_univ, iff_true]
    exact_mod_cast this
  rw [h, Finset.card_univ, ← Fintype.card_congr (Corner.stateEquiv 2 2)]
  simp

/-- The doubling theorem of Geometry covers all centers, with an unspecified constant. -/
example : ∃ C : ℕ, 1 ≤ C ∧ ∀ (h n : ℕ) (x : Corner.data.fiber (Corner.rhs h n)) (r : ℝ), 0 < r →
    (coordBall x (2 * r)).card ≤ C * (coordBall x r).card := by
  obtain ⟨C, hC, h⟩ := coord_doubling Corner.data
  exact ⟨C, hC, fun _ _ x r hr => h _ x r hr⟩

/-- A family with `1 ≪ h ≪ n`: `h = k + 1` and `n = (k + 1)²`. -/
example : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∀ r : ℝ, 1 ≤ r → r ≤ ((k + 1) ^ 2 : ℕ) →
    c * r ^ 2 ≤ (coordBall (Corner.origin (k + 1) ((k + 1) ^ 2)) r).card := by
  refine Corner.no_area_lower_bound (h := fun k => k + 1) (n := fun k => (k + 1) ^ 2)
    (fun k => by omega) (fun k => Nat.le_self_pow two_ne_zero _) ?_
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
  push_cast
  field_simp

/-! ### Spike -/

/-- `L = 1`: the energy is `p`. -/
example : Test.segFamily.energy 0 (Spike.spike 0) = 1 / 4 := by
  rw [Spike.energy_spike']; norm_num

/-- `L = 2`: the energy is `4 p`. -/
example : Test.segFamily.energy 1 (Spike.spike 1) = 1 := by
  rw [Spike.energy_spike']; norm_num

end ReflectedFiber.GeometryExamples.Test
