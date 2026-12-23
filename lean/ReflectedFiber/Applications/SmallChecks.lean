import ReflectedFiber.Applications.Interval
import ReflectedFiber.Applications.Multiplicity
import ReflectedFiber.Applications.SmallChecks.Crossing
import ReflectedFiber.Applications.SmallChecks.DesignCounts
import ReflectedFiber.Applications.SmallChecks.Tables
import ReflectedFiber.Applications.SmallChecks.ThreeWay

/-!
# Small fibers: the four checks of `check_small.py`

`paper/interval.tex`, "Finite computations" and Chapter "Checks on small fibers".

| Python | theorem | range of the finite evaluation |
|---|---|---|
| `crossing` | `check_crossing` | `n = 1, 2, 4, 8, 16, 32`, threshold `1/4` |
| `tables` | `check_tables` | `2 × 3` tables with total at most `4` |
| `designs` | `check_designs` | four binary factors, `1 ≤ lam ≤ 8` |
| `three_way` | `check_three_way` | the `2 × 2 × 2` cube |

## What the finite checks do not show

The numbers in `check_crossing` and the state counts in `check_designs` are values at the listed
sizes. No statement about `n → ∞` or `lam → ∞` is derived from them. The limits are separate theorems
with their own proofs, for example `Applications.Interval.mixing_limit` and
`DesignLattice.th_oa`, and they do not use this file. Conversely those limits do not
give the values here.

Some of the assertions hold for all sizes, and are proved so: the range formula for tables, and the
width and connectivity of the designs. These proofs do not rest on the evaluation of small cases
either.
-/

open Finset

namespace ReflectedFiber.SmallChecks

open FiberMix Multiplicity Test

/-- **`crossing`.** The integer matrix of the program is `4 ^ l P ^ l`, and the first times at which
the integer test succeeds are the mixing times `mix (1/4)` on `0, …, n`. -/
theorem check_crossing :
    (∀ (k l : ℕ) (z w : segFamily.State k), 4 ^ l * (segFamily.P k ^ l) z w =
      stored (k + 1) l (Prescribed.idx z).toNat (Prescribed.idx w).toNat) ∧
    (∀ k t, FirstCrossing (k + 1) t ↔ segFamily.mixTime k (1 / 4) = t) ∧
    FirstCrossing 1 1 ∧ FirstCrossing 2 3 ∧ FirstCrossing 4 9 ∧ FirstCrossing 8 31 ∧
      FirstCrossing 16 110 ∧ FirstCrossing 32 413 :=
  ⟨four_pow_mul_pow, firstCrossing_iff, crossing_values⟩

/-- **`tables`.** The numbers of margin pairs, the agreement of the two enumerations, the absence of
repetitions, and the range formula for each entry of the first row. -/
theorem check_tables :
    ((∀ j : Fin 5,
      ((groups 4).filter fun p => ∑ i, p.1 i = (j : ℕ)).card = ![1, 6, 18, 40, 75] j) ∧
      (groups 4).card = 140) ∧
    ∀ p ∈ groups 4, firstRows 4 p = columnRows p ∧
      (firstRows 4 p).card = Nat.card (Rect.Table p.1 p.2) ∧
      (∀ j, ∃ lo hi, IsLeast ((fun x : Fin 3 → ℕ => x j) '' firstRows 4 p) lo ∧
        IsGreatest ((fun x : Fin 3 → ℕ => x j) '' firstRows 4 p) hi ∧
        hi - lo = min (min (p.1 0) (p.1 1)) (min (p.2 j) (∑ j, p.2 j - p.2 j))) ∧
      univ.sup (entryWidth p) = D (Rect.marginMat (Fin 2) (Fin 3)) (Rect.margins p.1 p.2) :=
  ⟨card_groups_four, fun _ hp => ⟨firstRows_eq_columnRows hp, card_firstRows hp,
    fun j => ⟨_, _, isLeast_entry hp j, isGreatest_entry hp j,
      entry_range hp (isLeast_entry hp j) (isGreatest_entry hp j)⟩, sup_range_eq_twoWidth hp⟩⟩

/-- **`designs`.** The state counts for `lam = 1, …, 8`. For every `lam` the retained vectors
correspond to the designs. For `lam ≥ 2` the all-positive cell has the exact range
`0, …, ⌊2 lam / 3⌋`, and the search visits every retained vector. -/
theorem check_designs :
    (∀ i : Fin 8, (states (i + 1)).card = ![0, 10, 16, 51, 96, 196, 336, 581] i) ∧
    (∀ lam, (states lam).card = Nat.card (Walsh.Design 4 lam)) ∧
    ∀ lam, 2 ≤ lam →
      IsLeast (cell lam '' (states lam : Set (Fin 5 → ℤ))) 0 ∧
      IsGreatest (cell lam '' (states lam : Set (Fin 5 → ℤ))) ((2 * lam / 3 : ℕ) : ℤ) ∧
      ∀ y ∈ states lam, {z | Relation.ReflTransGen (Move lam) y z} = states lam := by
  refine ⟨fun i => ?_, card_states_eq, fun lam h =>
    ⟨isLeast_cell h, isGreatest_cell h, fun y hy => reachable_eq_states hy⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := card_states_values
  fin_cases i
  exacts [h1, h2, h3, h4, h5, h6, h7, h8]

/-- **`three_way`.** 36 proposals give 12 directions, which are all exchange directions of Multiplicity.
Each occurs twice for every list containing it. The last two items are the action on contrasts. -/
theorem check_three_way :
    (rawMoves.length = 36 ∧ moves.card = 12) ∧
    moves.image unsigned = U_all 2 2 2 ∧
    (∀ g ∈ moves, rawMoves.count g = 2 * listMult 2 2 2 (unsigned g)) ∧
    ∀ axes : Finset (Fin 3), 2 ≤ axes.card →
      (∀ q, ∑ g ∈ moves, (∑ c, g c * contrast axes c) * g q = 12 * contrast axes q) ∧
      ∀ q, ∑ g ∈ moves, (∑ c, g c * contrast axes c) * (rawMoves.count g / 2 : ℕ) * g q =
        8 * axes.card * contrast axes q :=
  ⟨⟨rawMoves_counts.2.1, rawMoves_counts.2.2.1⟩, image_rawMoves, count_rawMoves, contrast_action⟩

/-! ### The other columns of the interval table -/

/-- The relaxation time `1 / (1 - λ₂)` on `0, …, n` with `n = k + 1`, in the form printed by the
program. The program evaluates it in floating point. -/
theorem relaxation_eq (k : ℕ) :
    (1 - Precision.theta segFamily k)⁻¹ =
      (Real.sin (Real.pi / (2 * ((k + 1 : ℕ) : ℝ) + 2)))⁻¹ ^ 2 := by
  rw [Applications.Interval.theta_eq_first, Prescribed.lam, inv_pow]
  congr 1
  have h : Real.pi / ((k : ℝ) + 2) = 2 * (Real.pi / (2 * ((k + 1 : ℕ) : ℝ) + 2)) := by
    push_cast
    field_simp
    ring
  rw [h, Real.cos_two_mul, Real.cos_sq']
  ring

/-- The first two entries of the column are exact. -/
theorem relaxation_values :
    (1 - Precision.theta segFamily 0)⁻¹ = 2 ∧ (1 - Precision.theta segFamily 1)⁻¹ = 4 := by
  constructor
  · rw [relaxation_eq, show Real.pi / (2 * ((0 + 1 : ℕ) : ℝ) + 2) = Real.pi / 4 by norm_num,
      Real.sin_pi_div_four, inv_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [relaxation_eq, show Real.pi / (2 * ((1 + 1 : ℕ) : ℝ) + 2) = Real.pi / 6 by norm_num,
      Real.sin_pi_div_six]
    norm_num

/-- The column `mix (1/4) / n ^ 2`, rounded to four digits. -/
theorem ratio_column :
    ∀ e ∈ ([(1, 1, 1), (2, 3, 0.75), (4, 9, 0.5625), (8, 31, 0.4844), (16, 110, 0.4297),
      (32, 413, 0.4033)] : List (ℕ × ℕ × ℚ)),
      |(e.2.1 : ℚ) / (e.1 : ℚ) ^ 2 - e.2.2| ≤ 0.00005 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num [abs_le]

/-! ### The coefficients of the three-way walks -/

/-- Divided by `4 s`, the integers of `check_three_way` are the coefficients of Multiplicity: `1/4` for
distinct directions, `2/9` on pairs and `1/3` on the triple with multiplicities. -/
theorem contrast_coefficients :
    (12 : ℝ) / (4 * sDistinct 2 2 2) = coeffDistinctAB 2 2 2 ∧
    (12 : ℝ) / (4 * sDistinct 2 2 2) = coeffDistinctTriple 2 2 2 ∧
    (8 * 2 : ℝ) / (4 * sPlus 2 2 2) = coeffPlusPair 2 2 2 ∧
    (8 * 3 : ℝ) / (4 * sPlus 2 2 2) = coeffPlusTriple 2 2 2 := by
  obtain ⟨h1, -, -, h4, h5, h6, -⟩ := binary_coefficients
  obtain ⟨-, -, -, -, -, -, hp, hs⟩ := binary_counts
  rw [h1, h4, h5, h6, hp, hs]
  norm_num

end ReflectedFiber.SmallChecks
