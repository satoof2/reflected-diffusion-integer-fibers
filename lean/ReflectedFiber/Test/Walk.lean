module

public import ReflectedFiber.Walk
public import ReflectedFiber.Test.Core
import all ReflectedFiber.Test.Core -- the bodies of `segData` and `segState`
import Mathlib.Tactic.FinCases

/-!
# Tests for `ReflectedFiber.Walk`

On the segment `x + y = L` with the single move `(1, -1)` we have `s = 1` and `p = 1 / 4`. The
diagonal entries are `1` for the one-point fiber `L = 0`, `3 / 4` at the two endpoints for `L ≥ 1`
and `1 / 2` at the interior points. The number of edges is `L`, not `2 L`.
-/

public section

open Finset Matrix

namespace ReflectedFiber.Test

open Walk

theorem seg_s : segData.s = 1 := by rfl

/-- Two signed proposals, one listed move. -/
theorem seg_signedMoves : signedMoves segData = {![1, -1], ![-1, 1]} := by
  simp [signedMoves, segData]

theorem seg_add_mem {L i : ℕ} (h : i ≤ L) :
    (segState L i h).1 + ![1, -1] ∈ segData.fiber (segRhs L) ↔ i < L := by
  rw [mem_seg]
  simp [segState]
  omega

theorem seg_sub_mem {L i : ℕ} (h : i ≤ L) :
    (segState L i h).1 + ![-1, 1] ∈ segData.fiber (segRhs L) ↔ 0 < i := by
  rw [mem_seg]
  simp [segState]
  omega

theorem seg_degree {L i : ℕ} (h : i ≤ L) :
    degree (segState L i h) = (if i < L then 1 else 0) + if 0 < i then 1 else 0 := by
  classical
  have hne : (![1, -1] : Fin 2 → ℤ) ∉ ({![-1, 1]} : Finset (Fin 2 → ℤ)) := by decide
  rw [degree, seg_signedMoves, card_filter, sum_insert hne, sum_singleton]
  simp only [seg_add_mem, seg_sub_mem]

/-- The one-point fiber: every proposal is rejected. -/
theorem seg_single :
    transition segData (segRhs 0) (segState 0 0 le_rfl) (segState 0 0 le_rfl) = 1 := by
  rw [transition_self, seg_degree]
  simp

theorem seg_left {L : ℕ} (hL : 0 < L) :
    transition segData (segRhs L) (segState L 0 L.zero_le) (segState L 0 L.zero_le) = 3 / 4 := by
  rw [transition_self, seg_degree, seg_s]
  norm_num [hL]

theorem seg_right {L : ℕ} (hL : 0 < L) :
    transition segData (segRhs L) (segState L L le_rfl) (segState L L le_rfl) = 3 / 4 := by
  rw [transition_self, seg_degree, seg_s]
  norm_num [hL]

theorem seg_interior {L i : ℕ} (h0 : 0 < i) (h : i < L) :
    transition segData (segRhs L) (segState L i h.le) (segState L i h.le) = 1 / 2 := by
  rw [transition_self, seg_degree, seg_s]
  norm_num [h0, h]

/-- Neighboring states are exchanged with probability `1 / 4`, not `1 / 2`. -/
theorem seg_step {L i : ℕ} (h : i < L) :
    transition segData (segRhs L) (segState L i h.le) (segState L (i + 1) h) = 1 / 4 := by
  rw [transition_of_adj (Or.inl ?_), seg_s]
  · norm_num
  · simp only [segState, segData, Finset.mem_singleton]
    funext j
    fin_cases j <;> simp

open Classical in
/-- The segment with `L + 1` states has `L` edges: the two signs are not counted separately. -/
theorem seg_card_edges (L : ℕ) [Fintype (segData.fiber (segRhs L))]
    [Fintype (segData.fiberGraph (segRhs L)).edgeSet] :
    #(segData.fiberGraph (segRhs L)).edgeFinset = L := by
  have hm : segData.moves = {![1, -1]} := rfl
  rw [card_edges, hm, sum_singleton]
  conv_rhs => rw [← card_range L]
  symm
  refine card_bij (fun i hi => segState L i (mem_range.1 hi).le) (fun i hi => ?_)
    (fun i _ j _ h => ?_) fun z hz => ?_
  · exact mem_filter.2 ⟨mem_univ _, (seg_add_mem _).2 (mem_range.1 hi)⟩
  · simpa [segState] using congrFun (congrArg Subtype.val h) 0
  · obtain ⟨i, h, rfl⟩ := exists_segState z
    exact ⟨i, mem_range.2 ((seg_add_mem h).1 (mem_filter.1 hz).2), rfl⟩

/-! The general statements apply to the state spaces of a family without further instances. -/

section Family

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

example (z : F.State k) : ∑ w, transition D (F.rhs k) z w = 1 := sum_transition z

example : spectrum ℝ ((F.scale k : ℝ) ^ 2 • (1 - transition D (F.rhs k))) ⊆
    Set.Icc 0 ((F.scale k : ℝ) ^ 2) := spectrum_scaled_subset _

open Classical in
example (f : F.State k → ℝ) :
    (F.scale k : ℝ) ^ 2 * ((Fintype.card (F.State k) : ℝ)⁻¹ *
        ∑ z, f z * (f z - (transition D (F.rhs k) *ᵥ f) z)) =
      1 / (4 * (D.s : ℝ)) / Fintype.card (F.State k) * ∑ g ∈ D.moves, ∑ z : F.State k,
        if h : z.1 + g ∈ D.fiber (F.rhs k) then
          ((F.scale k : ℝ) * (f ⟨z.1 + g, h⟩ - f z)) ^ 2 else 0 :=
  scaled_energy_edges _ f

example {f : F.State k → ℝ} (hf : transition D (F.rhs k) *ᵥ f = f) (z w : F.State k) :
    f z = f w := eq_of_transition_mulVec_eq (F.preconnected k) hf z w

end Family

end ReflectedFiber.Test
