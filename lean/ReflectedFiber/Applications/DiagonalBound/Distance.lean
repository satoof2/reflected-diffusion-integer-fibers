module

public import ReflectedFiber.Applications.DiagonalBound.Statistic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The distance bound for tables with a full diagonal

The boxed inequality of `paper/tables.tex`, chapter "A lower bound when the dimension grows", in the
notation of `Contracts`, and its solution for the number of steps. No mixing time occurs here.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.DiagonalBound

variable {R S k B : ℕ} {r : Fin R → ℕ} {c : Fin S → ℕ}

/-- The probability `p = 1 / (R (R - 1) S (S - 1))` of one signed proposal. -/
noncomputable def proposal (R S : ℕ) : ℝ := 1 / ((R : ℝ) * (R - 1) * S * (S - 1))

theorem proposal_pos (hR : 2 ≤ R) (hS : 2 ≤ S) : 0 < proposal R S := by
  rw [proposal, ← prob_rectangles (hR := hR) (hS := hS)]
  exact MoveData.prob_pos _

namespace Diagonal

section Walk

variable (h : Diagonal k B r c) (hR : 2 ≤ R) (hS : 2 ≤ S)
include h

theorem nonempty : ((rectangles R S hR hS).fiber (margins r c)).Nonempty :=
  let ⟨x, _⟩ := h.exists_start (hR := hR) (hS := hS)
  ⟨x.1, x.2⟩

/-- The unit rectangle walk on the tables with margins `r`, `c`. The family is constant, and the
index and the scale play no role. -/
noncomputable def walk : FiberFamily (rectangles R S hR hS) := family (h.nonempty hR hS)

/-- **The finite-size bound** from a start with full diagonal. -/
theorem tv_lower (hk : 0 < k) (n j : ℕ) (x : (h.walk hR hS).State n)
    (hx : ∀ i, entry x.1 (h.row i) (h.col i) = k) :
    1 - 2 / (k : ℝ) - 2 * (k + B) / k ^ 2 * ((1 + proposal R S * k) ^ j - 1) ≤
      (h.walk hR hS).tv n j x := by
  classical
  let _ : Fintype (State hR hS r c) := FiberFamily.instFintypeState (h.walk hR hS) n
  rw [proposal, ← prob_rectangles (hR := hR) (hS := hS)]
  exact h.tv_lower_aux hk (h.loss_eq_zero (x := x) hx) j

/-- **The finite-size bound** for the worst distance. -/
theorem worstTV_lower (hk : 0 < k) (n j : ℕ) :
    1 - 2 / (k : ℝ) - 2 * (k + B) / k ^ 2 * ((1 + proposal R S * k) ^ j - 1) ≤
      (h.walk hR hS).worstTV n j := by
  obtain ⟨x, hx, -⟩ := h.exists_start (hR := hR) (hS := hS)
  exact (h.tv_lower hR hS hk n j x fun i => by simpa using hx i i).trans
    (le_ciSup (f := fun y => (h.walk hR hS).tv n j y) (Set.finite_range _).bddAbove x)

end Walk

/-- The bound solved for the number of steps. -/
theorem log_div_log_le (hR : 2 ≤ R) (hS : 2 ≤ S) (hk : 0 < k) {ε : ℝ} (hε : ε < 1 - 2 / (k : ℝ)) {j : ℕ}
    (hj : 1 - 2 / (k : ℝ) - 2 * (k + B) / k ^ 2 * ((1 + proposal R S * k) ^ j - 1) ≤ ε) :
    Real.log (1 + (1 - ε - 2 / k) * k ^ 2 / (2 * (k + B))) / Real.log (1 + proposal R S * k) ≤ j := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hp : 0 < proposal R S * k := mul_pos (proposal_pos hR hS) hk0
  have hB : (0 : ℝ) < k + B := by positivity
  rw [div_le_iff₀ (Real.log_pos (by linarith)), ← Real.log_pow]
  have h1 : 0 < 1 - ε - 2 / (k : ℝ) := by linarith
  refine Real.log_le_log (by positivity) ?_
  have h2 : (1 - ε - 2 / (k : ℝ)) * k ^ 2 / (2 * (k + B)) ≤ (1 + proposal R S * k) ^ j - 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 1 - ε - 2 / (k : ℝ) ≤ 2 * (k + B) * ((1 + proposal R S * k) ^ j - 1) / k ^ 2 := by
      rw [mul_div_right_comm]
      linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  linarith

end Diagonal

/-! ### The square case `R = S = k` -/

/-- All margins equal to `k`, on `k` rows and columns. Then `B = 0`. -/
def square (k : ℕ) : Diagonal k 0 (fun _ : Fin k => k) (fun _ : Fin k => k) where
  row := .refl _
  col := .refl _
  row_eq _ := rfl
  col_eq _ := rfl
  row_rest := by simp
  col_rest := by simp

theorem proposal_square (k : ℕ) : proposal k k = 1 / ((k : ℝ) ^ 2 * (k - 1) ^ 2) := by
  rw [proposal]
  ring

end ReflectedFiber.DiagonalBound
