import ReflectedFiber.Applications.OverlapConstants
import ReflectedFiber.GeometryContract

/-! Uses of `ReflectedFiber.Applications.OverlapConstants`, with the types and the axioms. -/

open Finset

namespace ReflectedFiber.OverlapConstants.Test

open Geometry

variable {m n : ℕ} {D : MoveData m n}

/-- The balls of `Contract` are the balls of this file. -/
theorem ball_eq {F : FiberFamily D} {k : ℕ} (x : F.State k) (r : ℝ) :
    Contract.ball D x r = graphBall x r := by
  ext y
  simp [Contract.ball, graphBall]

open Classical in
/-- The constant `CV` of `th:geo` itself, together with `H` and `CP`, controls the overlap in every
family at every index: points, edges of the induced subgraphs, and squares of local sums. -/
theorem geometry_constant (D : MoveData m n) :
    ∃ CV : ℝ, 0 < CV ∧ ∀ (F : FiberFamily D) (k : ℕ),
      (∀ (x : F.State k) (r : ℝ), 0 < r →
        ((Contract.ball D x (2 * r)).card : ℝ) ≤ CV * (Contract.ball D x r).card) ∧
      ∀ r : ℝ, 1 ≤ r → ∀ C : Finset (F.State k), Maximal (Separated r) C →
        (∀ z, ((C.filter fun c => z ∈ Contract.ball D c (2 * r)).card : ℝ) ≤ CV ^ 4) ∧
        (∀ u v, (F.graph k).Adj u v → ((C.filter fun c =>
          u ∈ Contract.ball D c (2 * r) ∧ v ∈ Contract.ball D c (2 * r)).card : ℝ) ≤ CV ^ 4) ∧
        ∀ a : F.State k → ℝ, (∀ x, 0 ≤ a x) →
          ∑ c ∈ C, (∑ x ∈ Contract.ball D c r, a x) ^ 2 ≤ CV ^ 8 * (∑ x, a x) ^ 2 := by
  obtain ⟨H, CV, CP, -, hCV, -, h⟩ := uniformGeometry D
  refine ⟨CV, hCV, fun F k => ⟨fun x r hr => ((h F k).2 x r hr).1, fun r hr C hC => ?_⟩⟩
  have hb := F.preconnected k
  have hr' : 0 < r := by linarith
  have hD : Doubling D (F.rhs k) CV := fun x t ht => by
    simpa only [ball_eq] using ((h F k).2 x t ht).1
  simp only [ball_eq]
  refine ⟨card_point_le hb hD hr' le_rfl hC.prop, fun u v huv => ?_, fun a ha =>
    sum_sq_ball_le hb hD hr' (by linarith) hC.prop ha⟩
  have := card_edge_le hb hD hr' le_rfl hC.prop s(u, v)
  simpa only [mem_edgeSet_ballGraph, huv, and_true] using this

/-- An edge of the induced subgraph is an edge of the fiber with both ends in the ball. -/
example {b : Fin m → ℤ} [Fintype (D.fiber b)] (c u v : D.fiber b) (r : ℝ) :
    s(u, v) ∈ (ballGraph c r).edgeSet ↔
      ((D.fiberGraph b).dist c u : ℝ) ≤ r ∧ ((D.fiberGraph b).dist c v : ℝ) ≤ r ∧
        (D.fiberGraph b).Adj u v := by
  rw [mem_edgeSet_ballGraph, mem_graphBall, mem_graphBall]

#check @exists_maximal
#check @covers
#check @disjoint_half
#check @card_point_le
#check @card_edge_le
#check @sum_sq_ball_le
#check @sum_pair_le
#check @sum_edgeSum_le
#check @overlapConstants

#print axioms exists_maximal
#print axioms covers
#print axioms disjoint_half
#print axioms card_point_le
#print axioms card_edge_le
#print axioms sum_sq_ball_le
#print axioms sum_pair_le
#print axioms sum_edgeSum_le
#print axioms overlapConstants
#print axioms geometry_constant

end ReflectedFiber.OverlapConstants.Test
