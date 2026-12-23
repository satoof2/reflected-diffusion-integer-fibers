import ReflectedFiber.Applications.Clocks
import ReflectedFiber.GeometryContract
import ReflectedFiber.Test.Walk

/-!
# Tests for `ReflectedFiber.Applications.Clocks`

* The segment `x + y = L` with the move `(1, -1)`, for every `L ≥ 0`: `M = L + 1` and `D = L`. The
  one-point fiber `L = 0` is a `SingleFiber` with mixing time zero and is not `Good` in FiberMix.
* Results for families and for slices apply to one fiber. The constants depend on the matrix and the
  moves only, and nothing is assumed beyond Chapter 7.
-/

open Finset Matrix

namespace ReflectedFiber.Test

open SingleFiber

/-- The segment as one fiber. The value `L = 0` is allowed. -/
def segFiber (L : ℕ) : SingleFiber segData where
  rhs := segRhs L
  finite := by
    have h : Function.Surjective fun i : Fin (L + 1) => segState L i (Nat.lt_succ_iff.1 i.2) :=
      fun z => by
        obtain ⟨i, hi, rfl⟩ := exists_segState z
        exact ⟨⟨i, Nat.lt_succ_iff.2 hi⟩, rfl⟩
    exact Finite.of_surjective _ h
  nonempty := ⟨_, (segState L 0 L.zero_le).2⟩
  preconnected z w := by
    obtain ⟨i, hi, rfl⟩ := exists_segState z
    obtain ⟨j, hj, rfl⟩ := exists_segState w
    exact (seg_reachable L i hi).symm.trans (seg_reachable L j hj)

theorem segFiber_width (L : ℕ) : (segFiber L).width = L := by
  refine le_antisymm (Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := exists_segState x
    obtain ⟨j, hj, rfl⟩ := exists_segState y
    refine Geometry.supAbs_le_iff.2 fun k => abs_le.2 ?_
    fin_cases k <;> simp [segState] <;> omega
  · have h := supAbs_le_width (S := segFiber L) (segState L L le_rfl) (segState L 0 L.zero_le)
    have h1 := Geometry.abs_le_supAbs ((segState L L le_rfl).1 - (segState L 0 L.zero_le).1) 0
    simp only [segState, Pi.sub_apply, cons_val_zero, Nat.cast_zero, sub_zero, Nat.abs_cast,
      Nat.cast_le] at h1
    exact h1.trans h

theorem segFiber_one_lt_card {L : ℕ} : 1 < (segFiber L).card ↔ 0 < L := by
  rw [← width_pos_iff, segFiber_width]

/-- The one-point fiber: mixing time zero for both kernels, and excluded by FiberMix. -/
example {ε : ℝ} (hε : 0 ≤ ε) :
    (segFiber 0).mixTime (segFiber 0).P ε = 0 ∧ (segFiber 0).mixTime (segFiber 0).K ε = 0 ∧
      ¬ FiberMix.Good segData.A (Gaussian.fmMoves segData) (segRhs 0) := by
  have : Subsingleton (segFiber 0).State := (width_eq_zero_iff _).1 (segFiber_width 0)
  refine ⟨mixTime_P_of_subsingleton _ hε, mixTime_K_of_subsingleton _ hε, fun h => ?_⟩
  exact not_nontrivial (segFiber 0).State h.2.1

/-- The two kernels at an endpoint: one of the two proposals is rejected. -/
example {L : ℕ} (hL : 0 < L) :
    (segFiber L).K (segState L 0 L.zero_le) (segState L 0 L.zero_le) = 1 / 2 ∧
      (segFiber L).P (segState L 0 L.zero_le) (segState L 0 L.zero_le) = 3 / 4 := by
  have h : segData.P (segRhs L) (segState L 0 L.zero_le) (segState L 0 L.zero_le) = 3 / 4 := by
    rw [MoveData.P_self_eq_degree, seg_degree, seg_s]
    norm_num [hL]
  refine ⟨?_, h⟩
  have h2 := segData.K_apply_eq (segState L 0 L.zero_le) (segState L 0 L.zero_le)
  rw [ite_eq_left rfl, h] at h2
  exact h2.trans (by norm_num)

/-- `th:geo` for one fiber, one-point fibers included. -/
example {m n : ℕ} (D : MoveData m n) :
    ∃ H CV : ℝ, 0 < H ∧ 0 < CV ∧ ∀ S : SingleFiber D,
      (∀ x y : S.State, ‖x.1 - y.1‖ ≤ H * S.graph.dist x y ∧
        (S.graph.dist x y : ℝ) ≤ H * ‖x.1 - y.1‖) ∧
      ∀ (x : S.State) (r : ℝ), 0 < r →
        ((Geometry.graphBall x (2 * r)).card : ℝ) ≤ CV * (Geometry.graphBall x r).card := by
  obtain ⟨H, CV, CP, hH, hV, -, h⟩ := Geometry.uniformGeometry D
  exact ⟨H, CV, hH, hV, fun S => ⟨(h S.toFamily 0).1, fun x r hr => ((h S.toFamily 0).2 x r hr).1⟩⟩

/-- `FiberMix.geometry` in the notation of this project. The only hypothesis is `1 < M`. -/
example {m n : ℕ} (D : MoveData m n) :
    ∃ CP : ℝ, ∀ (S : SingleFiber D), 1 < S.card → ∀ (x : S.State) (r : ℝ), 0 < r →
      ∀ f : S.State → ℝ, FiberMix.varSum (Geometry.graphBall x r) f ≤
        CP * r ^ 2 * (1 / 2 * ∑ u ∈ Geometry.graphBall x (2 * r),
          ∑ v ∈ Geometry.graphBall x (2 * r), S.P u v * (f u - f v) ^ 2) := by
  obtain ⟨_, _, CP, _, _, _, h⟩ := FiberMix.geometry D.A (Gaussian.fmMoves D)
  refine ⟨CP, fun S hS x r hr f => ?_⟩
  have h1 := ((h (S.slice hS)).2 x r hr).2 f
  rw [graphBall_slice, graphBall_slice, energy_slice] at h1
  exact h1

end ReflectedFiber.Test
