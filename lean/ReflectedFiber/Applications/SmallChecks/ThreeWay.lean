import ReflectedFiber.Applications.Multiplicity.Lists

/-!
# The binary three-way check of `check_small.py`: `three_way`

`paper/interval.tex`, "What makes a useful check", last paragraph, and `paper/special.tex`,
"Three-way tables and proposal multiplicity".

* `rawMoves`: for each of the three coordinates, exchange that coordinate in every unordered pair of
  cells which differ in it, form the direction, and replace it by its larger sign.
* `rawMoves_counts`: 36 entries, 12 distinct, one per sign pair.
* `count_rawMoves`, `image_rawMoves`: the generated set is the complete set `U_all 2 2 2` of
  Multiplicity, and each direction occurs exactly twice as often as in the three lists of Multiplicity. The factor
  two is the choice of the decreasing pair. It explains the division by two in the program.
* `contrast_action`: the action on each pair and triple contrast, with and without multiplicity.
-/

open Finset

namespace ReflectedFiber.SmallChecks

open Multiplicity

/-- The eight cells in the order of `itertools.product`. -/
def cells : List (Cell 2 2 2) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

theorem cells_complete : cells.Nodup ∧ ∀ q, q ∈ cells := by decide

/-- `itertools.combinations(l, 2)`. -/
def combos {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: l => l.map (fun y => (x, y)) ++ combos l

/-- Coordinate `r` of a cell. -/
def coordAt (r : Fin 3) (q : Cell 2 2 2) : Fin 2 := ![q.1, q.2.1, q.2.2] r

/-- The cell `i` with its coordinate `r` replaced by that of `j`. -/
def exchange (r : Fin 3) (i j : Cell 2 2 2) : Cell 2 2 2 :=
  (if r = 0 then j.1 else i.1, if r = 1 then j.2.1 else i.2.1, if r = 2 then j.2.2 else i.2.2)

/-- The change of the table when the pair `i, j` exchanges coordinate `r`. -/
def direction (r : Fin 3) (p : Cell 2 2 2 × Cell 2 2 2) : Cell 2 2 2 → ℤ := fun q =>
  (if q = p.1 ∨ q = p.2 then 1 else 0) -
    (if q = exchange r p.1 p.2 ∨ q = exchange r p.2 p.1 then 1 else 0)

/-- `max (g, -g)` in the lexicographic order: the first nonzero entry is made positive. -/
def larger (g : Cell 2 2 2 → ℤ) : Cell 2 2 2 → ℤ :=
  if (cells.map g).find? (· ≠ 0) = some (-1) then -g else g

/-- The entries of the counter `moves`, with repetitions. -/
def rawMoves : List (Cell 2 2 2 → ℤ) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun r =>
    ((((combos cells).filter fun p => coordAt r p.1 ≠ coordAt r p.2).map (direction r)).filter
      (· ≠ 0)).map larger

/-- The keys of the counter. -/
def moves : Finset (Cell 2 2 2 → ℤ) := rawMoves.toFinset

/-- 28 unordered pairs, 36 proposals, 12 directions, one from each sign pair. -/
theorem rawMoves_counts :
    (combos cells).length = 28 ∧ rawMoves.length = 36 ∧ moves.card = 12 ∧
      ∀ g ∈ moves, g ≠ 0 ∧ -g ∉ moves := by decide +kernel

/-- The contrast `(-1) ^ (sum of the chosen coordinates)`. -/
def contrast (axes : Finset (Fin 3)) (q : Cell 2 2 2) : ℤ :=
  (-1) ^ (∑ r ∈ axes, (coordAt r q : ℕ))

/-- **The action on contrasts.** Distinct directions act by `12` on all pair and triple contrasts.
With half of the multiplicities they act by `16` on pairs and by `24` on the triple. -/
theorem contrast_action :
    ∀ axes : Finset (Fin 3), 2 ≤ axes.card →
      (∀ q, ∑ g ∈ moves, (∑ c, g c * contrast axes c) * g q = 12 * contrast axes q) ∧
      ∀ q, ∑ g ∈ moves, (∑ c, g c * contrast axes c) * (rawMoves.count g / 2 : ℕ) * g q =
        8 * axes.card * contrast axes q := by decide +kernel

/-- The generated directions are all exchange directions of Multiplicity, up to sign. -/
theorem image_rawMoves : moves.image unsigned = U_all 2 2 2 := by decide +kernel

/-- Each direction is generated twice for every list of Multiplicity which contains it. -/
theorem count_rawMoves : ∀ g ∈ moves, rawMoves.count g = 2 * listMult 2 2 2 (unsigned g) := by
  decide +kernel

end ReflectedFiber.SmallChecks
