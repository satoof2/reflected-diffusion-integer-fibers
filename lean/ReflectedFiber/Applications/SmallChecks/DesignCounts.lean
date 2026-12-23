import ReflectedFiber.Applications.SmallChecks.Designs

/-!
# State counts of the balanced design check

The table of `paper/interval.tex`, "A lattice check for balanced designs", for `lam = 1, …, 8`. The
kernel evaluates `gridCount lam`, a test of all `(lam + 1) ^ 5` grid points. The file is separate
from `Designs` because the evaluation takes most of the time.
-/

namespace ReflectedFiber.SmallChecks

open FiberMix

/-- **The state counts of the table.** The value `0` at `lam = 1` means that no design exists, and
the program returns before it computes a width. -/
theorem card_states_values :
    (states 1).card = 0 ∧ (states 2).card = 10 ∧ (states 3).card = 16 ∧ (states 4).card = 51 ∧
      (states 5).card = 96 ∧ (states 6).card = 196 ∧ (states 7).card = 336 ∧
      (states 8).card = 581 := by
  simp only [card_states_eq_gridCount]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The same counts for the designs themselves. -/
theorem card_design_values :
    Nat.card (Walsh.Design 4 1) = 0 ∧ Nat.card (Walsh.Design 4 2) = 10 ∧
      Nat.card (Walsh.Design 4 3) = 16 ∧ Nat.card (Walsh.Design 4 4) = 51 ∧
      Nat.card (Walsh.Design 4 5) = 96 ∧ Nat.card (Walsh.Design 4 6) = 196 ∧
      Nat.card (Walsh.Design 4 7) = 336 ∧ Nat.card (Walsh.Design 4 8) = 581 := by
  have h := card_states_values
  simp only [card_states_eq] at h
  exact_mod_cast h

end ReflectedFiber.SmallChecks
