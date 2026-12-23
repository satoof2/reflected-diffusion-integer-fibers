module

import ReflectedFiber.NeumannTheory

/-!
# Checks for `NeumannTheory`

The hypotheses of `Contract.NeumannTheory` are satisfiable and `theory` has no further arguments.
-/

open MeasureTheory
open ReflectedFiber ReflectedFiber.Neumann

namespace ReflectedFiber.Test.NeumannTheory

/-- The statement itself, without arguments. -/
example : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V) (C : V →L[ℝ] V), Contract.NeumannTheory K C :=
  theory

/-- A concrete body: the closed unit disc with the identity coefficient. -/
example : ∃ β u q, Body.IsSpectrum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 β u ∧
    Body.IsHeatKernel (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 q ∧
    0 < β 1 ∧ 0 < q 1 0 0 := by
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hi : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  have hC : Body.IsPosDef (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun _ _ => rfl, fun _ hv => real_inner_self_pos.2 hv⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  obtain ⟨-, -, -, ⟨β, u, hs⟩, q, hq, hp⟩ := theory _ _ inferInstance hK hc hi hC
  exact ⟨β, u, q, hs, hq, isSpectrum_gap hC hK hc hi hs, hp.pos 1 one_pos 0 h0 0 h0⟩

/-- The form in which Operators to Main use it: the body of a scaling limit. -/
example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F) :
    ∀ C, Contract.NeumannTheory S.body C :=
  theory S.body

/-- The bound `0 ≤ f ≤ B` passes to the semigroup. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hC : Body.IsPosDef C) {t : ℝ} (ht : 0 ≤ t)
    {f : L2 K} (h0 : 0 ≤ f) {B : ℝ} (hB : ∀ᵐ x ∂Body.vol K, |f x| ≤ B) :
    0 ≤ (bodyForm K hC).heat t f ∧ ∀ᵐ x ∂Body.vol K, |(bodyForm K hC).heat t f x| ≤ B :=
  ⟨(heat_markov hK hc hi hC).nonneg ht h0, abs_heat_le hK hc hi hC ht hB⟩

#check @theory
#print axioms theory
#print axioms heat_markov
#print axioms res_nonneg_of_nonneg
#print axioms abs_res_le
#print axioms abs_heat_le

end ReflectedFiber.Test.NeumannTheory
