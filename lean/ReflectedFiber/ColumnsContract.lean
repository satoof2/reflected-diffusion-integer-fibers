module

public import ReflectedFiber.Columns
public import ReflectedFiber.Contracts
import ReflectedFiber.Geometry

/-!
# The statements of Columns in `Contracts`

`ReflectedFiber.Columns` depends on `Core` only and takes the distance comparison of Geometry as an
argument. This file supplies it from `ReflectedFiber.Geometry` and proves the propositions of
`Contracts` assigned to Columns. The theorems have no hypotheses beyond the data of Chapter 4.
-/

public section

open Filter

namespace ReflectedFiber.Columns

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- `K` is a convex polytope with nonempty interior in `V`. -/
theorem polytope : Contract.Polytope S := ⟨exists_finset_convexHull S, interior_nonempty S⟩

/-- The law of `X_L` under `μ_L` converges to `ν`. -/
theorem measureLimit : Contract.MeasureLimit S := fun _ hg => tendsto_average_X S hg

/-- The graph distance is comparable to the limit distance. -/
theorem metricLimit : Contract.MetricLimit S := by
  obtain ⟨c, H, hc, hH, h⟩ := Geometry.family_dist_scaled D
  exact ⟨c, H, hc, fun δ hδ => metric_limit_of_dist_comparison S hc hH (h F S) hδ⟩

/-- `c |π_L z - π_L y| ≤ d_G(z, y) / L ≤ C |π_L z - π_L y| + o(1)`, uniformly over the states. -/
theorem projMetric {S : ScalingLimit F} (c : Chart S) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∀ k, ∀ z w : F.State k,
      a * dist (c.proj k z) (c.proj k w) ≤ (F.graph k).dist z w / F.scale k) ∧
    ∀ δ > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
      (F.graph k).dist z w / F.scale k ≤ b * dist (c.proj k z) (c.proj k w) + δ := by
  obtain ⟨a, H, ha, hH, h⟩ := Geometry.family_dist_scaled D
  exact c.proj_metric_of_dist_comparison ha hH (h F S)

include S in
/-- The graph diameter is comparable to `L`. -/
theorem diameter : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k in atTop,
    (∃ z w : F.State k, a * F.scale k ≤ (F.graph k).dist z w) ∧
      ∀ z w : F.State k, ((F.graph k).dist z w : ℝ) ≤ b * F.scale k := by
  obtain ⟨c, H, hc, hH, h⟩ := Geometry.family_dist_scaled D
  exact diameter_of_dist_comparison S hc hH (h F S)

/-- Every sequence admits the subsequence required in Theorem A. -/
theorem subsequenceExists (F : FiberFamily D) : SubsequenceExists F := by
  classical
  obtain ⟨φ, hφ, H, Y, hb, hd, hY⟩ := exists_subseq_labels F
  refine ⟨φ, hφ, ⟨⟨H, fun i hi => ?_, fun i hi => ?_, Y, 0, fun k => ?_⟩⟩⟩
  · obtain ⟨B, hB⟩ := hb i hi
    exact ⟨B, fun k => Finset.sup'_le _ _ fun z _ => hB k z⟩
  · rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hd i hi B] with k hk
    obtain ⟨z, hz⟩ := hk
    exact hz.trans (Finset.le_sup' (fun z : (F.subseq φ hφ).State k => z.1 i) (Finset.mem_univ z))
  · apply Finset.coe_injective
    have h := hY k
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Pi.zero_apply, add_zero,
      Set.image_id']
    exact h

end ReflectedFiber.Columns
