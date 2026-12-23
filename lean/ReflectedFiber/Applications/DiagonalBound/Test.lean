module

public import ReflectedFiber.Applications.DiagonalBound.Distance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `ReflectedFiber.Applications.DiagonalBound`

* `uneven`: unequal remaining margins, one of them zero, on a rectangular table; the distinguished
  rows are not the first ones.
* `trace_swap`: one proposal can lower the trace by two.
* `card_rectangles_two`: on `2 × 2` tables there is one listed move, and `p = 1 / 4`.
-/

public section

open Finset

namespace ReflectedFiber.DiagonalBound.Test

/-- `k = 2` and `B = 3` on a `5 × 4` table: the remaining rows have sums `3, 0, 0` and the remaining
columns `1, 2`. -/
def uneven : Diagonal 2 3 (![3, 2, 0, 2, 0] : Fin 5 → ℕ) (![2, 1, 2, 2] : Fin 4 → ℕ) where
  row := ⟨![1, 3], by decide⟩
  col := ⟨![0, 2], by decide⟩
  row_eq := by decide
  col_eq := by decide
  row_rest := by decide
  col_rest := by decide

theorem uneven_proposal : proposal 5 4 = 1 / 240 := by norm_num [proposal]

/-- The bound applies to `uneven` with no further hypothesis. -/
theorem uneven_bound (n j : ℕ) :
    1 - 2 / ((2 : ℕ) : ℝ) - 2 * ((2 : ℕ) + (3 : ℕ)) / ((2 : ℕ) : ℝ) ^ 2 *
      ((1 + proposal 5 4 * (2 : ℕ)) ^ j - 1) ≤
      (uneven.walk (by norm_num) (by norm_num)).worstTV n j :=
  uneven.worstTV_lower _ _ (by norm_num) n j

/-- A start with full diagonal exists for `uneven`. -/
theorem uneven_start : ∃ x : State (by norm_num) (by norm_num) (![3, 2, 0, 2, 0] : Fin 5 → ℕ)
    (![2, 1, 2, 2] : Fin 4 → ℕ), entry x.1 1 0 = 2 ∧ entry x.1 3 2 = 2 := by
  obtain ⟨x, hx, -⟩ := uneven.exists_start (hR := by norm_num) (hS := by norm_num)
  exact ⟨x, by simpa [uneven] using hx 0 0, by simpa [uneven] using hx 1 1⟩

/-- The rectangle that lowers the first two diagonal entries lowers the trace by two. -/
theorem trace_swap {k : ℕ} (hk : 2 ≤ k) :
    (square k).trace (rect ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩) = -2 := by
  have e (a b : Fin k) : (square k).cell a b = if a = b then 1 else 0 := by
    simp [Diagonal.cell, square, eq_comm]
  rw [Diagonal.trace_rect]
  simp only [e, Fin.mk.injEq]
  norm_num

/-- One listed move on `2 × 2` tables, and each sign has probability `1 / 4`. -/
theorem card_rectangles_two : (rectangles 2 2 le_rfl le_rfl).s = 1 ∧ proposal 2 2 = 1 / 4 := by
  refine ⟨?_, by norm_num [proposal]⟩
  have := four_mul_s (hR := le_refl 2) (hS := le_refl 2)
  omega

theorem square_proposal_three : proposal 3 3 = 1 / 36 := by norm_num [proposal]

end ReflectedFiber.DiagonalBound.Test
