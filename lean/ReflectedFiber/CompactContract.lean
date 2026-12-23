module

public import ReflectedFiber.Compact
import ReflectedFiber.Columns
import ReflectedFiber.GeometryContract

/-!
# The statement of Compact in `Contracts`

`ReflectedFiber.Compact` takes the results of Geometry and Columns as arguments. This file supplies
them. The theorems below have no hypotheses beyond the data of Chapter 4.
-/

public section

open Filter Topology

namespace ReflectedFiber.Compact

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

theorem measureLimit : Contract.MeasureLimit S := fun _ hg => Columns.tendsto_average_X S hg

theorem metricLimit : Contract.MetricLimit S := by
  obtain ⟨c, H, hc, hH, h⟩ := Geometry.family_dist_scaled D
  exact ⟨c, H, hc, fun δ hδ => Columns.metric_limit_of_dist_comparison S hc hH (h F S) hδ⟩

/-- **Compactness of bounded-energy sequences.** -/
theorem energyCompact : Contract.EnergyCompact S :=
  compact_subsequence (Geometry.uniformGeometry D) (measureLimit S) (metricLimit S)

variable {S} in
/-- With bounded energies weak convergence is strong. -/
theorem strong_of_weak_of_energy {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Weak f u)
    (hE : ∃ B, ∀ k, F.energy k (f k) ≤ B) : S.Strong f u :=
  Weak.strong_of_energy (Geometry.uniformGeometry D) (measureLimit S) (metricLimit S) hf hE

/-- Bounded energy excludes concentration of squared mass on sets of vanishing proportion. -/
theorem tendsto_massOn (S : ScalingLimit F) {f : ∀ k, F.State k → ℝ}
    (hf : ∃ B, ∀ k, F.inner k (f k) (f k) + F.energy k (f k) ≤ B) {E : ∀ k, Finset (F.State k)}
    (hE : Tendsto (fun k => ((E k).card : ℝ) / F.card k) atTop (𝓝 0)) :
    Tendsto (fun k => massOn F k (E k) (f k)) atTop (𝓝 0) :=
  no_concentration (Geometry.uniformGeometry D) (measureLimit S) (metricLimit S) hf hE

end ReflectedFiber.Compact
