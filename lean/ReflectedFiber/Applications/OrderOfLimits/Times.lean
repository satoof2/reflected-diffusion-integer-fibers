import ReflectedFiber.Applications.OrderOfLimits.Walks
import ReflectedFiber.Applications.SquareMesh.Metric
import ReflectedFiber.Applications.SquareMixing
import ReflectedFiber.Consequences.Collapse.Width

/-!
# The times and distances whose limits are compared

* `squareTime σ k n α`, `squareTV σ k n m`: the `k × k` tables with margins `n`, from `n I` or from
  the worst table.
* `addedTime k L ε`: `k` margins `L` and `k` margins `⌊√L⌋` on each side.

Time counts proposals. The values for `k < 2` are zero and play no role. The `_diag` lemmas identify
the diagonals `n = k`, `L = k` with the walks of DiagonalBound and DiagonalLimit.
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Finset Filter Topology
open ThinMargins (tableMoveData tableRhs tableFamily)

/-- The worst time is the largest time over the starting tables, `T^* = max_a T(a, ε)`. -/
theorem mixTime_eq_iSup {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (i : ℕ) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1) : F.mixTime i ε = ⨆ z, F.mixTimeFrom i z ε := by
  obtain ⟨C, -, hC⟩ := Collapse.exists_worstTV_le D
  obtain ⟨t, ht, -⟩ := hC F i ε h0 h1
  have : Nonempty (F.State i) := Fintype.card_pos_iff.1 (F.card_pos i)
  refine le_antisymm (Nat.sInf_le ?_) (ciSup_le fun z => ?_)
  · refine ciSup_le (f := fun z => F.tv i (⨆ z, F.mixTimeFrom i z ε) z) fun z => ?_
    have ha : Antitone fun j => F.tv i j z :=
      antitone_nat_of_succ_le fun j => Profile.tv_succ_le F i j z
    exact (ha (le_ciSup (Set.finite_range _).bddAbove z)).trans
      (Nat.sInf_mem (s := {j | F.tv i j z ≤ ε}) ⟨t, (Profile.tv_le_worstTV' F i t z).trans ht⟩)
  · exact Nat.sInf_le ((Profile.tv_le_worstTV' F i _ z).trans
      (Nat.sInf_mem (s := {j | F.worstTV i j ≤ ε}) ⟨t, ht⟩))

/-! ### Equal margins -/

section Square

open SquareMesh (single side Point permTable toPoint margin)
open SquareMixing (MixStart)

private theorem nontriv {k : ℕ} (h : 2 ≤ k) : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h

/-- The state `n I`. -/
def identityState (k : ℕ) [Nontrivial (Fin k)] (n : ℕ) : (single k n).State 0 :=
  (toPoint k 0).symm (permTable k n 1)

/-- The `k × k` tables with all margins `n`: the first time with distance at most `α`, from `n I`
or for the worst starting table. -/
def squareTime (σ : MixStart) (k n : ℕ) (α : ℝ) : ℕ :=
  if h : 2 ≤ k then
    have := nontriv h
    match σ with
    | .vertex => (single k n).mixTimeFrom 0 (identityState k n) α
    | .worst => (single k n).mixTime 0 α
  else 0

/-- The distance after `m` proposals, from `n I` or for the worst starting table. -/
def squareTV (σ : MixStart) (k n m : ℕ) : ℝ :=
  if h : 2 ≤ k then
    have := nontriv h
    match σ with
    | .vertex => (single k n).tv 0 m (identityState k n)
    | .worst => (single k n).worstTV 0 m
  else 0

variable (k : ℕ) [Nontrivial (Fin k)]

theorem squareTime_vertex (n : ℕ) (α : ℝ) :
    squareTime .vertex k n α = (single k n).mixTimeFrom 0 (identityState k n) α := by
  rw [squareTime, dite_eq_left (side k)]

theorem squareTime_worst (n : ℕ) (α : ℝ) :
    squareTime .worst k n α = (single k n).mixTime 0 α := by
  rw [squareTime, dite_eq_left (side k)]

theorem squareTV_vertex (n m : ℕ) :
    squareTV .vertex k n m = (single k n).tv 0 m (identityState k n) := by
  rw [squareTV, dite_eq_left (side k)]

theorem squareTV_worst (n m : ℕ) : squareTV .worst k n m = (single k n).worstTV 0 m := by
  rw [squareTV, dite_eq_left (side k)]

private theorem rhs_diag : ((DiagonalBound.square k).walk (side k) (side k)).rhs 0 =
    (single k k).rhs 0 := margins_eq _ _

/-- Along `n = k` these are the walks of DiagonalBound and DiagonalLimit. -/
theorem squareTime_worst_diag (α : ℝ) :
    squareTime .worst k k α = DiagonalLimit.mixingTime DiagonalBound.square α k := by
  rw [squareTime_worst, DiagonalLimit.mixingTime, dite_eq_left (side k), dite_eq_left (side k)]
  exact (mixTime_congr (rectangles_eq (side k) (side k)) (rhs_diag k) α).symm

private theorem start_diag : (DiagonalLimit.squareStart k (side k)).1 = (identityState k k).1 := by
  have h0 := ((DiagonalBound.square k).exists_start (hR := side k) (hS := side k)).choose_spec.1
  have hd (i : Fin k) : DiagonalBound.entry (DiagonalLimit.squareStart k (side k)).1 i i = k := by
    exact (h0 i i).trans (by simp)
  refine DiagonalBound.ext_entry fun i j => ?_
  have e : DiagonalBound.entry (identityState k k).1 i j = if i = j then (k : ℤ) else 0 := by
    change (permTable k k 1).val ((ThinMargins.cellEquiv k k).symm (finProdFinEquiv (i, j))) = _
    simp only [ThinMargins.cellEquiv, permTable, Equiv.symm_apply_apply, Equiv.Perm.one_apply]
    by_cases hij : i = j
    · exact (ite_eq_left hij).trans (ite_eq_left hij).symm
    · exact (ite_eq_right hij).trans (ite_eq_right hij).symm
  rw [e]
  split_ifs with hij
  · rw [← hij, hd]
  · have h1 := DiagonalBound.sum_row (DiagonalLimit.squareStart k (side k)) i
    rw [← add_sum_erase _ _ (mem_univ i), hd, add_eq_left] at h1
    exact (sum_eq_zero_iff_of_nonneg fun j _ => DiagonalBound.entry_nonneg _ i j).1 h1 j
      (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)

theorem squareTime_vertex_diag (α : ℝ) : squareTime .vertex k k α =
    ((DiagonalBound.square k).walk (side k) (side k)).mixTimeFrom 0
      (DiagonalLimit.squareStart k (side k)) α := by
  rw [squareTime_vertex]
  exact (mixTimeFrom_congr (rectangles_eq (side k) (side k)) (rhs_diag k) (start_diag k) α).symm

theorem squareTV_vertex_diag (m : ℕ) : squareTV .vertex k k m =
    ((DiagonalBound.square k).walk (side k) (side k)).tv 0 m
      (DiagonalLimit.squareStart k (side k)) := by
  rw [squareTV_vertex]
  exact (tv_congr (rectangles_eq (side k) (side k)) (rhs_diag k) m (start_diag k)).symm

end Square

/-! ### Additional margins -/

section Added

/-- `k` margins `L` followed by `k` margins `⌊√L⌋`. -/
def addedMargins (k L : ℕ) (i : Fin (k + k)) : ℕ := if i.val < k then L else L.sqrt

theorem two_le_add {k : ℕ} (h : 2 ≤ k) : 2 ≤ k + k := by omega

/-- The walk on the tables with these margins on both sides, as a constant family. -/
def addedWalk (k : ℕ) (h : 2 ≤ k) (L : ℕ) :
    FiberFamily (tableMoveData (k + k) (k + k) (two_le_add h) (two_le_add h)) :=
  tableFamily (two_le_add h) (two_le_add h) (· + 1) (fun m => m.succ_pos)
    (tendsto_add_atTop_nat 1) (fun _ => addedMargins k L) (fun _ => addedMargins k L) fun _ => rfl

/-- The worst-case mixing time with the additional margins, in proposals. -/
def addedTime (k L : ℕ) (ε : ℝ) : ℕ := if h : 2 ≤ k then (addedWalk k h L).mixTime 0 ε else 0

theorem addedTime_eq {k : ℕ} (h : 2 ≤ k) (L : ℕ) (ε : ℝ) :
    addedTime k L ε = (addedWalk k h L).mixTime 0 ε := by rw [addedTime, dite_eq_left h]

/-- Along `L = k` this is the walk of DiagonalLimit. -/
theorem addedTime_diag {k : ℕ} (h : 2 ≤ k) (ε : ℝ) :
    addedTime k k ε = DiagonalLimit.mixingTime DiagonalLimit.addedDiagonal ε k := by
  rw [addedTime_eq h, DiagonalLimit.mixingTime, dite_eq_left (two_le_add h),
    dite_eq_left (two_le_add h)]
  exact (mixTime_congr (rectangles_eq (two_le_add h) (two_le_add h)) (margins_eq _ _) ε).symm

end Added

end ReflectedFiber.OrderOfLimits
