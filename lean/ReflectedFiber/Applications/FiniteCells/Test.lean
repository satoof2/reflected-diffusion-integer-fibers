module

public import ReflectedFiber.Applications.FiniteCells.Tables
public import ReflectedFiber.Applications.FiniteCells.UnitCount
public import ReflectedFiber.Test.Cell
import all ReflectedFiber.Test.Core
import all ReflectedFiber.Test.Contracts
import all ReflectedFiber.Test.Cell
import Mathlib.Tactic.NormNum

/-!
# Checks for the finite cell calculation

* `even_certificate`, `odd_certificate`: the two layers and the single layer of Chapter 1, with the
  coefficients `5 / 48` and `1 / 12`, by the certificate checker.
* `seg_empty`: the empty projection with a move of zero displacement.
* `not_isUnit_singular`, `singular_isLeast`: a disconnected graph. The anchored matrix is singular
  and the minimum is still attained.
* `speed_M_N_b`: all table coefficients of `paper/check_cells.py`, as minima in Theorem A.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells.Test

open ReflectedFiber.Test

/-! ### One interval, two speeds -/

theorem two_mem_hs : ∀ i : Fin 5, i ∈ [3, 4] ↔ i ∈ twoH := by decide

theorem encodes_even : Encodes [3, 4] [[0, 2], [2, 0]]
    ({twoPt 0 2, twoPt 2 0} : Finset (twoH → ℤ)) := by
  have e1 : enc [3, 4] (twoPt 0 2) = [0, 2] := by decide
  have e2 : enc [3, 4] (twoPt 2 0) = [2, 0] := by decide
  refine ⟨two_mem_hs, by decide, fun c hc => ?_, fun y => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    exacts [⟨_, e1⟩, ⟨_, e2⟩]
  · rw [← e1, ← e2]
    simp only [mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      (enc_injective two_mem_hs).eq_iff]

theorem encodes_odd : Encodes [3, 4] [[1, 1]] ({twoPt 1 1} : Finset (twoH → ℤ)) := by
  have e1 : enc [3, 4] (twoPt 1 1) = [1, 1] := by decide
  refine ⟨two_mem_hs, by decide, fun c hc => ?_, fun y => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    exact ⟨_, e1.trans hc.symm⟩
  · rw [← e1]
    simp only [mem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      (enc_injective two_mem_hs).eq_iff]

theorem inner_hor : ⟪toE twoHor, toE twoHor⟫ = 2 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  norm_num [Fin.sum_univ_five, twoHor]

/-- Even `L`: two layers. The potential is `0, -1` for the increment `2` of the horizontal move. -/
theorem even_certificate (v : twoSpan) :
    IsLeast (twoData.cellValues twoSpan twoH {twoPt 0 2, twoPt 2 0} v)
      (5 / 48 * ⟪(v : E 5), toE twoHor⟫ ^ 2) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  convert isLeast_of_certifies (D := twoData) (ms := [twoHor, twoVert, twoHor + twoVert])
    (a := twoHor) (F := lookup [[0, 2], [2, 0]] [0, -1]) (q := 1) (j := 5) (s := 10) encodes_even
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) twoHor_mem t using 1
  rw [real_inner_smul_left, inner_hor, two_prob]
  norm_num
  ring

/-- Odd `L`: one layer. Only the horizontal loop remains. -/
theorem odd_certificate (v : twoSpan) :
    IsLeast (twoData.cellValues twoSpan twoH {twoPt 1 1} v)
      (1 / 12 * ⟪(v : E 5), toE twoHor⟫ ^ 2) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
  convert isLeast_of_certifies (D := twoData) (ms := [twoHor, twoVert, twoHor + twoVert])
    (a := twoHor) (F := lookup [[1, 1]] [0]) (q := 1) (j := 2) (s := 4) encodes_odd
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) twoHor_mem t using 1
  rw [real_inner_smul_left, inner_hor, two_prob]
  norm_num
  ring

/-- The same coefficients from the strip formula, with one and two layers. -/
example : (3 * (1 : ℝ) - 1) / (24 * 1) = 1 / 12 ∧ (3 * (2 : ℝ) - 1) / (24 * 2) = 5 / 48 := by
  norm_num

/-! ### The empty projection and loops -/

theorem seg_empty (v : segLimit.V) :
    IsLeast (segData.cellValues segLimit.V ∅ {0} v)
      (segData.prob * ∑ g ∈ segData.moves, ⟪(v : E 2), toE g⟫ ^ 2) := by
  refine isLeast_cellValues_empty (singleton_nonempty _) (fun g hg => ?_) v
  obtain rfl : g = ![1, -1] := by simpa [segData] using hg
  refine Submodule.subset_span ⟨1, by simp, ?_⟩
  ext i; fin_cases i <;> simp [segPoint]

/-! ### A singular example -/

/-- Two labels with one loop each. -/
def twoLoops : List (Fin 2 × Fin 2 × ℚ) := [(0, 0, 1), (1, 1, 2)]

theorem not_isUnit_singular : ¬ IsUnit (reduced twoLoops 1) := by
  rw [isUnit_reduced_iff]
  intro h
  obtain ⟨p⟩ := h 0 1
  cases p with
  | cons hadj _ =>
    obtain ⟨hne, ⟨d, hd⟩ | ⟨d, hd⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj <;>
      simp only [twoLoops, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd <;>
      omega

theorem singular_isLeast : IsLeast (Set.range (cost twoLoops)) 5 := by
  have h := (isLeast_iff_div (E := twoLoops) (f := 0)).2 (by decide +kernel)
  have h1 : cost twoLoops 0 = 5 := by decide +kernel
  rwa [h1] at h

/-! ### Counts of unit-margin labels -/

example : (labels 2 2 2).length = 34 := by rw [length_labels]; decide
example : (labels 3 3 1).length = 10 := length_labels_one 3 3

/-! ### Tables with zero, one and two unit margins per side -/

theorem speed_2_2_0 : HasSpeed 2 2 0 (1) := by
  have := hasSpeed_of_check (M := 2) (N := 2) (b := 0)
    (x := [0])
    (q := 1) (j := 4) (s := 16) (h := 1) (k := 1) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_2_3_0 : HasSpeed 2 3 0 (1 / 2) := by
  have := hasSpeed_of_check (M := 2) (N := 3) (b := 0)
    (x := [0])
    (q := 1) (j := 6) (s := 24) (h := 1) (k := 3) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_3_3_0 : HasSpeed 3 3 0 (1 / 4) := by
  have := hasSpeed_of_check (M := 3) (N := 3) (b := 0)
    (x := [0])
    (q := 1) (j := 9) (s := 36) (h := 1) (k := 9) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_3_4_0 : HasSpeed 3 4 0 (1 / 6) := by
  have := hasSpeed_of_check (M := 3) (N := 4) (b := 0)
    (x := [0])
    (q := 1) (j := 12) (s := 48) (h := 1) (k := 18) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_2_2_1 : HasSpeed 2 2 1 (13 / 81) := by
  have := hasSpeed_of_check (M := 2) (N := 2) (b := 1)
    (x := [1, -1, -1, 1, 0])
    (q := 9) (j := 260) (s := 9360) (h := 5) (k := 9) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_2_3_1 : HasSpeed 2 3 1 (17 / 156) := by
  have := hasSpeed_of_check (M := 2) (N := 3) (b := 1)
    (x := [1, -1, -1, 1, 0, 0, 0])
    (q := 13) (j := 714) (s := 37128) (h := 7) (k := 18) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_3_3_1 : HasSpeed 3 3 1 (23 / 304) := by
  have := hasSpeed_of_check (M := 3) (N := 3) (b := 1)
    (x := [1, -1, 0, -1, 1, 0, 0, 0, 0, 0])
    (q := 19) (j := 2070) (s := 157320) (h := 10) (k := 36) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_3_4_1 : HasSpeed 3 4 1 (29 / 500) := by
  have := hasSpeed_of_check (M := 3) (N := 4) (b := 1)
    (x := [1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0])
    (q := 25) (j := 4524) (s := 452400) (h := 13) (k := 60) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

theorem speed_2_2_2 : HasSpeed 2 2 2 (33 / 646) := by
  have := hasSpeed_of_check (M := 2) (N := 2) (b := 2)
    (x := [7, 0, 0, -7, 0, 0, 0, 0, 2, -2, 2, -2, 0, 0, 0, 0, -7, 0, 0, 7, -2, 2, -2, 2, 2, -2,
      -2, 2, 0, 2, -2, -2, 2, 0])
    (q := 19) (j := 4752) (s := 361152) (h := 34) (k := 36) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
  norm_num at this; exact this

/-- The first example of `paper/computation.tex`: the speed of the free cell is `D / 4`. -/
example : (33 / 646 : ℝ) / 4 = 33 / 2584 ∧ (23 / 304 : ℝ) / 4 = 23 / 1216 := by norm_num

end ReflectedFiber.FiniteCells.Test
