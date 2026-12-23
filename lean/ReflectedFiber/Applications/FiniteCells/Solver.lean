module

public import ReflectedFiber.Applications.FiniteCells.Graph
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rational computation of `check_cells.py`

* `eliminate`: Gaussian elimination. A column without a pivot is dependent; its variable is set to
  zero, so singular systems are allowed.
* `minimum n E`: the function `minimum` of the Python code. The labels are `0, …, n - 1` and the
  last one is the anchor. The currents are recomputed from scratch and a value is returned only if
  every divergence vanishes, including the one at the anchor.
* `minimum_sound`: a returned value is the minimum over **real** potentials, divided by `n`. Nothing
  has to be proved about the elimination.
* `strip_isLeast`: the strip with `h` layers has speed `(3 h - 1) / (24 h)` for every `h ≥ 1`.
-/

@[expose] public section

namespace ReflectedFiber.FiniteCells

/-! ### Verification on a finite set of labels -/

section Verify

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type*} [DecidableEq α]

/-- Zero divergence on a finite set containing all endpoints proves optimality. -/
theorem isLeast_of_div {V : Finset α} {E : List (α × α × K)} {f : α → K}
    (hE : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V) (h : ∀ w ∈ V, div E f w = 0) :
    IsLeast (Set.range (cost E)) (cost E f) := by
  refine ⟨⟨f, rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  have h1 : ∑ w ∈ V, (g - f) w * div E f w =
      (E.map fun e => res f e * ((g - f) e.1 - (g - f) e.2.1)).sum := by
    clear h
    induction E with
    | nil => simp [div]
    | cons e E ih =>
      obtain ⟨hu, hv⟩ := hE e List.mem_cons_self
      have h2 : ∑ w ∈ V, (g - f) w * bd e w = (g - f) e.1 - (g - f) e.2.1 := by
        simp [bd, mul_sub, Finset.sum_sub_distrib, hu, hv]
      rw [List.map_cons, List.sum_cons, ← ih fun e he => hE e (List.mem_cons_of_mem _ he), ← h2,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [div, div, List.map_cons, List.sum_cons]
      ring
  rw [Finset.sum_eq_zero fun w hw => by rw [h w hw, mul_zero]] at h1
  have h2 : cost E g = cost E f - 2 * (E.map fun e => res f e * ((g - f) e.1 - (g - f) e.2.1)).sum +
      (E.map fun e => ((g - f) e.1 - (g - f) e.2.1) ^ 2).sum := by
    clear h1 hE h
    induction E with
    | nil => simp [cost]
    | cons e E ih =>
      simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp only [res, Pi.sub_apply]
      ring
  rw [h2, ← h1, mul_zero, sub_zero]
  refine le_add_of_nonneg_right (List.sum_nonneg fun x hx => ?_)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact sq_nonneg _

/-- The same edges with real increments. -/
def castEdges (E : List (α × α × ℚ)) : List (α × α × ℝ) := E.map fun e => (e.1, e.2.1, (e.2.2 : ℝ))

omit [DecidableEq α] in
theorem cost_cast (E : List (α × α × ℚ)) (f : α → ℚ) :
    cost (castEdges E) (fun w => (f w : ℝ)) = (cost E f : ℚ) := by
  simp only [cost, castEdges, List.map_map, Rat.cast_list_sum]
  congr 1
  exact List.map_congr_left fun e _ => by
    simp only [Function.comp_apply, res, sq]
    push_cast
    rfl

theorem div_cast (E : List (α × α × ℚ)) (f : α → ℚ) (w : α) :
    div (castEdges E) (fun w => (f w : ℝ)) w = (div E f w : ℚ) := by
  simp only [div, castEdges, List.map_map, Rat.cast_list_sum]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, res, bd]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  rfl

end Verify

/-! ### The program -/

/-- Take out the first row whose leading entry is not zero. -/
def pivot : List (List ℚ) → Option (List ℚ × List (List ℚ))
  | [] => none
  | r :: rs => if r.headD 0 ≠ 0 then some (r, rs) else (pivot rs).map fun p => (p.1, r :: p.2)

/-- Solve a system of augmented rows in `k` variables. -/
def eliminate : ℕ → List (List ℚ) → List ℚ
  | 0, _ => []
  | k + 1, rows =>
    match pivot rows with
    | none => 0 :: eliminate k (rows.map List.tail)
    | some (r, rs) =>
      let r' := r.tail.map (· / r.headD 0)
      let x := eliminate k (rs.map fun s => List.zipWith (fun u v => u - s.headD 0 * v) s.tail r')
      (r'.getLastD 0 - (List.zipWith (· * ·) r' x).sum) :: x

/-- The solution of the equations with the last label as the anchor. -/
def potential (n : ℕ) (E : List (ℕ × ℕ × ℚ)) : List ℚ :=
  eliminate (n - 1) ((List.range (n - 1)).map fun w =>
    (List.range (n - 1)).map (fun w' => lap E w w') ++ [rhs E w])

/-- All endpoints are labels and every divergence vanishes. -/
def balanced (n : ℕ) (E : List (ℕ × ℕ × ℚ)) (f : ℕ → ℚ) : Bool :=
  E.all (fun e => decide (e.1 < n) && decide (e.2.1 < n)) &&
    (List.range n).all fun w => decide (div E f w = 0)

/-- The minimum divided by the number of labels, if the verification succeeds. -/
def minimum (n : ℕ) (E : List (ℕ × ℕ × ℚ)) : Option ℚ :=
  let x := potential n E
  let f := fun w => x.getD w 0
  if balanced n E f then some (cost E f / n) else none

theorem isLeast_of_balanced {n : ℕ} {E : List (ℕ × ℕ × ℚ)} {f : ℕ → ℚ}
    (h : balanced n E f = true) :
    IsLeast (Set.range (cost (castEdges E))) (cost E f : ℚ) := by
  simp only [balanced, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  rw [← cost_cast]
  refine isLeast_of_div (V := Finset.range n) (fun e he => ?_) fun w hw => ?_
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    simpa using h.1 e' he'
  · rw [div_cast, h.2 w (Finset.mem_range.1 hw), Rat.cast_zero]

/-- **Soundness of the program.** -/
theorem minimum_sound {n : ℕ} (hn : 0 < n) {E : List (ℕ × ℕ × ℚ)} {v : ℚ}
    (h : minimum n E = some v) : IsLeast (Set.range (cost (castEdges E))) (n * v) := by
  simp only [minimum] at h
  split_ifs at h with hb
  have h1 := isLeast_of_balanced hb
  rw [← Option.some.inj h]
  convert h1 using 1
  push_cast
  field_simp

/-! ### Strips -/

/-- The edges of a strip with `h` layers: a longitudinal loop at every layer, and a transverse and a
diagonal edge between neighbours. -/
def stripEdges (h : ℕ) : List (ℕ × ℕ × ℚ) :=
  (List.range h).map (fun a => (a, a, 1)) ++
    (List.range (h - 1)).flatMap fun a => [(a, a + 1, 0), (a, a + 1, -1)]

/-- The function `strip` of the Python code. -/
def strip (h : ℕ) : Option ℚ := (minimum h (stripEdges h)).map (· / 12)

theorem cost_strip (h : ℕ) : cost (stripEdges (h + 1)) (fun a : ℕ => (a : ℚ) / 2) = (3 * h + 2) / 2 := by
  have h1 (k : ℕ) : (((List.range k).map fun a : ℕ => (a, a, (1 : ℚ))).map
      fun e => res (fun a : ℕ => (a : ℚ) / 2) e ^ 2).sum = k := by
    simp [res, List.map_map, Function.comp_def]
  have h2 (k : ℕ) : (((List.range k).flatMap fun a : ℕ => [(a, a + 1, (0 : ℚ)), (a, a + 1, -1)]).map
      fun e => res (fun a : ℕ => (a : ℚ) / 2) e ^ 2).sum = k / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, res]
      push_cast
      ring
  rw [cost, stripEdges, List.map_append, List.sum_append, h1, Nat.add_sub_cancel, h2]
  push_cast
  ring

theorem balanced_strip (h : ℕ) : balanced (h + 1) (stripEdges (h + 1)) (fun a : ℕ => (a : ℚ) / 2) := by
  simp only [balanced, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · intro e he
    simp only [stripEdges, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      Nat.add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl | rfl⟩ <;> simp only <;> omega
  · intro w _
    rw [div, stripEdges, List.map_append, List.sum_append, Nat.add_sub_cancel]
    have h1 (k : ℕ) : (((List.range k).map fun a : ℕ => (a, a, (1 : ℚ))).map
        fun e => res (fun a : ℕ => (a : ℚ) / 2) e * bd e w).sum = 0 := by
      simp [bd, List.map_map, Function.comp_def]
    have h2 (k : ℕ) : (((List.range k).flatMap fun a : ℕ => [(a, a + 1, (0 : ℚ)), (a, a + 1, -1)]).map
        fun e => res (fun a : ℕ => (a : ℚ) / 2) e * bd e w).sum = 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, res, bd]
        push_cast
        ring
    rw [h1, h2, add_zero]

/-- **The strip formula** for every number of layers. The factor is `p / h` with `p = 1 / 12`. -/
theorem strip_isLeast {h : ℕ} (hh : 1 ≤ h) :
    IsLeast (Set.range fun f => (1 / 12 : ℝ) / h * cost (castEdges (stripEdges h)) f)
      ((3 * h - 1) / (24 * h)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have h1 := isLeast_of_balanced (balanced_strip k)
  rw [cost_strip] at h1
  have h2 : ((3 * ((k + 1 : ℕ) : ℝ) - 1) / (24 * (k + 1 : ℕ))) =
      (1 / 12 : ℝ) / (k + 1 : ℕ) * (((3 * k + 2) / 2 : ℚ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [h2]
  obtain ⟨⟨f, hf⟩, h3⟩ := h1
  refine ⟨⟨f, by dsimp only; rw [hf]⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact mul_le_mul_of_nonneg_left (h3 ⟨g, rfl⟩) (by positivity)

/-- The value in the form used for the short column with `m = h - 1`. -/
theorem strip_value (m : ℕ) : (3 * ((m + 1 : ℕ) : ℝ) - 1) / (24 * (m + 1 : ℕ)) =
    (3 * m + 2) / (24 * (m + 1)) := by
  push_cast
  ring

end ReflectedFiber.FiniteCells
