module

public import Mathlib.Data.Nat.Notation

/-!
# The list of blocks

The `256` blocks of side `2^12` form `72` orbits under the exchange of the coordinates and the
reflection of both. The entries are `(size of the orbit, a, b)`. The first list contains the orbits
on which the function has no zero, the others are grouped to limit the memory of one kernel check.
-/

@[expose] public section

namespace ReflectedFiber.TriangleCertificate

/-- Representatives of the orbits of blocks with the sizes of the orbits. -/
def jobs : ℕ → List (ℕ × ℕ × ℕ)
  | 0 =>
    [(2, 0, 0), (4, 0, 1), (4, 0, 2), (4, 0, 3), (4, 0, 4), (4, 0, 6), (4, 0, 7), (4, 0, 8),
     (4, 0, 9), (4, 0, 12), (4, 0, 13), (4, 0, 14), (2, 0, 15), (2, 1, 1), (4, 1, 2), (4, 1, 3),
     (4, 1, 4), (4, 1, 6), (4, 1, 7), (4, 1, 8), (4, 1, 9), (4, 1, 10), (4, 1, 13), (2, 1, 14),
     (2, 2, 2), (4, 2, 3), (4, 2, 4), (4, 2, 7), (4, 2, 8), (4, 2, 9), (4, 2, 10), (4, 2, 11),
     (2, 3, 3), (4, 3, 4), (4, 3, 7), (4, 3, 8), (4, 3, 9), (4, 3, 10), (4, 3, 11), (2, 3, 12),
     (2, 4, 4), (4, 4, 6), (4, 4, 7), (4, 4, 8), (4, 4, 9), (4, 4, 10), (2, 4, 11), (4, 5, 6),
     (4, 5, 7), (4, 5, 8), (4, 5, 9), (2, 5, 10), (2, 6, 6), (4, 6, 7), (4, 6, 8), (2, 6, 9),
     (2, 7, 7), (2, 7, 8)]
  | 1 => [(4, 0, 5)]
  | 2 => [(4, 0, 10), (4, 0, 11)]
  | 3 => [(4, 1, 5)]
  | 4 => [(4, 1, 11), (4, 1, 12)]
  | 5 => [(4, 2, 5), (4, 2, 6)]
  | 6 => [(4, 2, 12), (2, 2, 13)]
  | 7 => [(4, 3, 5), (4, 3, 6)]
  | 8 => [(4, 4, 5)]
  | 9 => [(2, 5, 5)]
  | _ => []

end ReflectedFiber.TriangleCertificate
