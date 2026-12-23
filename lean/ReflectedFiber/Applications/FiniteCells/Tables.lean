module

public import ReflectedFiber.Applications.FiniteCells.Certificate
public import ReflectedFiber.Applications.FiniteCells.Solver
public import ReflectedFiber.Applications.FiniteCells.UnitMargins
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tables with unit margins

The data of `table M N b` in `paper/check_cells.py`, as input for Theorem A. A table with `R = M + b`
rows and `S = N + b` columns is a vector in reading order. The moves are the rectangles, one
orientation for each pair of rows and pair of columns.

* `tableData`: the matrix of the margins and the rectangles. The hypotheses on moves are decidable.
* `tableLabels`, `restr_mem_tableLabels`: the set `Y`. It is the set of all nonnegative integer
  configurations on `H` with unit sums in the extra rows and columns.
* `table`: the rational computation of the Python code on these data.
* `HasSpeed`, `hasSpeed_of_check`: the minimum in Theorem A is `δ ‖v‖²` for all multiples `v` of the
  test matrix, and every subspace `V` that contains it.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells

/-- The pairs `i < k` below `R`. -/
def pairs (R : ℕ) : List (ℕ × ℕ) :=
  (List.range R).flatMap fun k => (List.range k).map fun i => (i, k)

/-- The rectangle with positive northwest and southeast cells. -/
def rect (r c : ℕ × ℕ) (p : ℕ × ℕ) : ℤ :=
  ((if p.1 = r.1 then 1 else 0) - if p.1 = r.2 then 1 else 0) *
    ((if p.2 = c.1 then 1 else 0) - if p.2 = c.2 then 1 else 0)

/-- A function of the cell as a vector in reading order. -/
def flat (R S : ℕ) (z : ℕ × ℕ → ℤ) (k : Fin (R * S)) : ℤ := z (k.1 / S, k.1 % S)

/-- All unsigned rectangles. -/
def rects (R S : ℕ) : List (Fin (R * S) → ℤ) :=
  (pairs R).flatMap fun r => (pairs S).map fun c => flat R S (rect r c)

/-- The row sums and the column sums. -/
def margins (R S : ℕ) : Matrix (Fin (R + S)) (Fin (R * S)) ℤ := fun i k =>
  if i.1 < R then (if k.1 / S = i.1 then 1 else 0) else if k.1 % S = i.1 - R then 1 else 0

/-- The hypotheses of Chapter 4 on the list of moves. -/
def validMoves (R S : ℕ) : Bool :=
  decide (rects R S ≠ []) && (decide (rects R S).Nodup && (rects R S).all fun g =>
    decide (g ≠ 0) && (decide ((margins R S).mulVec g = 0) && decide (-g ∉ rects R S)))

theorem validMoves_iff {R S : ℕ} : validMoves R S = true ↔ rects R S ≠ [] ∧ (rects R S).Nodup ∧
    ∀ g ∈ rects R S, g ≠ 0 ∧ (margins R S).mulVec g = 0 ∧ -g ∉ rects R S := by
  simp only [validMoves, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- Tables with fixed margins and rectangle moves. -/
def tableData (R S : ℕ) (h : validMoves R S = true) : MoveData (R + S) (R * S) where
  A := margins R S
  moves := (rects R S).toFinset
  moves_nonempty := List.toFinset_nonempty_iff _ |>.2 (validMoves_iff.1 h).1
  ne_zero g hg := ((validMoves_iff.1 h).2.2 g (List.mem_toFinset.1 hg)).1
  mulVec_eq_zero g hg := ((validMoves_iff.1 h).2.2 g (List.mem_toFinset.1 hg)).2.1
  neg_notMem g hg hg' := ((validMoves_iff.1 h).2.2 g (List.mem_toFinset.1 hg)).2.2
    (List.mem_toFinset.1 hg')

/-- The cells `H` as indices. -/
def cellIdx (M N b : ℕ) : List (Fin ((M + b) * (N + b))) :=
  (List.finRange _).filter fun k => M ≤ k.1 / (N + b) ∨ N ≤ k.1 % (N + b)

theorem map_cellIdx (M N b : ℕ) (z : ℕ × ℕ → ℤ) :
    (cellIdx M N b).map (flat (M + b) (N + b) z) = (cells M N b).map z := by
  rw [cells, cellIdx, List.filter_map, ← List.map_coe_finRange_eq_range, List.filter_map,
    List.map_map, List.map_map]
  rfl

theorem nodup_cellIdx (M N b : ℕ) : (cellIdx M N b).Nodup := (List.nodup_finRange _).filter _

/-- The set `Y` of joint values on the cells `H`. -/
def tableLabels (M N b : ℕ) : Finset ((cellIdx M N b).toFinset → ℤ) :=
  ((labels M N b).map fun c (i : (cellIdx M N b).toFinset) =>
    c.getD ((cellIdx M N b).idxOf i.1) 0).toFinset

theorem encodes_tableLabels (M N b : ℕ) :
    Encodes (cellIdx M N b) (labels M N b) (tableLabels M N b) := by
  refine encodes_image (nodup_cellIdx M N b) (nodup_labels M N b) fun c hc => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
  rw [← map_cellIdx, List.length_map]

/-- `Y` consists of all configurations on `H` which are nonnegative and have unit sums in the extra
rows and columns. Every vector on `H` is a restriction, so this describes `Y` completely. -/
theorem restr_mem_tableLabels {M N b : ℕ} (z : ℕ × ℕ → ℤ) :
    restr (cellIdx M N b).toFinset (flat (M + b) (N + b) z) ∈ tableLabels M N b ↔
      (∀ p ∈ cells M N b, 0 ≤ z p) ∧ (∀ i < b, ∑ j ∈ range (N + b), z (M + i, j) = 1) ∧
        ∀ j < b, ∑ i ∈ range (M + b), z (i, N + j) = 1 := by
  have h := encodes_tableLabels M N b
  rw [h.mem, enc_restr h.mem_hs, map_cellIdx, mem_labels_iff]

/-- The test matrix with upper-left block `(1, -1; -1, 1)`. -/
def testCell (R S : ℕ) : Fin (R * S) → ℤ := flat R S (rect (0, 1) (0, 1))

/-- The edges of the Python code, with the labels numbered. -/
def tableEdges (M N b : ℕ) : List (ℕ × ℕ × ℚ) :=
  (edges (cellIdx M N b) (rects (M + b) (N + b)) (labels M N b)).map fun e =>
    ((labels M N b).idxOf e.2.1, (labels M N b).idxOf e.2.2,
      ((∑ i, testCell (M + b) (N + b) i * e.1 i : ℤ) : ℚ))

/-- The function `table` of the Python code: the number of labels and the coefficient `D`. -/
def table (M N b : ℕ) : Option (ℕ × ℚ) :=
  (minimum (labels M N b).length (tableEdges M N b)).map fun v =>
    ((labels M N b).length,
      1 / ((M + b) * (M + b - 1) * (N + b) * (N + b - 1) : ℕ) * v / 4)

/-- The minimum in Theorem A equals `δ ‖v‖²` for all multiples `v` of the test matrix, for every
limiting span that contains it. -/
def HasSpeed (M N b : ℕ) (δ : ℝ) : Prop :=
  ∃ h : validMoves (M + b) (N + b) = true, ∀ (V : Submodule ℝ (E ((M + b) * (N + b))))
    (ha : toE (testCell (M + b) (N + b)) ∈ V) (t : ℝ),
    IsLeast ((tableData (M + b) (N + b) h).cellValues V (cellIdx M N b).toFinset
        (tableLabels M N b) ⟨t • toE (testCell (M + b) (N + b)), V.smul_mem t ha⟩)
      (δ * ‖t • toE (testCell (M + b) (N + b))‖ ^ 2)

/-- The potential with the values `x` on the labels, in the order of the enumeration. -/
def lookup (Y : List (List ℤ)) (x : List ℤ) (c : List ℤ) : ℤ := x.getD (Y.idxOf c) 0

/-- The certificate for a table: the potential `x / q`, the total displacement `j` and the total
square `s`. -/
def tableCheck (M N b : ℕ) (x : List ℤ) (q j s : ℤ) : Bool :=
  certifies (cellIdx M N b) (rects (M + b) (N + b)) (labels M N b) (testCell (M + b) (N + b))
    (lookup (labels M N b) x) q j s

theorem hasSpeed_of_check {M N b : ℕ} {x : List ℤ} {q j s : ℤ} {h k : ℕ}
    (h1 : validMoves (M + b) (N + b) = true) (h2 : (labels M N b).length = h) (h3 : h ≠ 0)
    (h4 : (rects (M + b) (N + b)).length = k) (hq : q ≠ 0)
    (h5 : ∑ i, testCell (M + b) (N + b) i ^ 2 = 4) (hc : tableCheck M N b x q j s = true) :
    HasSpeed M N b (s / (16 * k * h * q ^ 2)) := by
  refine ⟨h1, fun V ha t => ?_⟩
  have h6 := isLeast_of_certifies (D := tableData (M + b) (N + b) h1) (encodes_tableLabels M N b)
    (validMoves_iff.1 h1).2.1 rfl (by rintro h; rw [h] at h2; exact h3 h2.symm) hq hc ha t
  convert h6 using 1
  have h7 : (tableData (M + b) (N + b) h1).s = k := by
    rw [← h4]; exact List.toFinset_card_of_nodup (validMoves_iff.1 h1).2.1
  have h8 : ‖toE (testCell (M + b) (N + b))‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [toE_apply]
    exact_mod_cast h5
  rw [norm_smul, mul_pow, h8, MoveData.prob, h7, h2, Real.norm_eq_abs, sq_abs]
  ring

end ReflectedFiber.FiniteCells
