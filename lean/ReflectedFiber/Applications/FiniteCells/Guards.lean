import ReflectedFiber.Applications.FiniteCells.Tables

/-!
# The assertions of `check_cells.py`, evaluated by the ported program

These lines test the program on the complete range of the Python code. They are not used in proofs.
The proved statements are in `ReflectedFiber.Applications.FiniteCells.Test`.
-/

open ReflectedFiber.FiniteCells

#guard (List.range 32).all fun k =>
  let h : ℚ := k + 1
  decide (strip (k + 1) = some ((3 * h - 1) / (24 * h)))
#guard ([(2, 2), (2, 3), (3, 3), (3, 4)] : List (ℕ × ℕ)).all fun (M, N) =>
  decide (table M N 0 = some (1, 1 / (((M : ℚ) - 1) * ((N : ℚ) - 1))))
#guard ([(2, 2), (2, 3), (3, 3), (3, 4)] : List (ℕ × ℕ)).all fun (M, N) =>
  let K : ℚ := M * N
  let p : ℚ := 1 / ((M + 1) * M * ((N + 1) * N))
  decide (table M N 1 = some (M * N + 1, p * K * (2 * K + 5) / (2 * K + 1)))
#guard table 2 2 2 = some (34, 33 / 646)
#guard table 3 3 1 = some (10, 23 / 304)

-- A disconnected graph: the anchored matrix is singular, and the program still finds the minimum.
#guard minimum 2 [(0, 0, 1), (1, 1, 2)] = some (5 / 2)
