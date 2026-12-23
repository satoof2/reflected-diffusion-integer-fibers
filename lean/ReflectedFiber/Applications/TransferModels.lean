import ReflectedFiber.Applications.TransferModels.Sites
import ReflectedFiber.Applications.TransferModels.Cycles
import ReflectedFiber.Applications.TransferModels.Chart

/-!
# Transfers of particles and spaces of flows

Chapter 48 (`paper/special.tex`), with the examples of Chapter 14 (`paper/families.tex`, "A bridge
and two routes") and the rows "Site transfers" and "Network flows" of Chapter 19
(`paper/comparisons.tex`).

* `TransferModels.Sites`: particles on a connected graph. The coefficient on the simplex is
  `p L_G` with `p = 1 / (4 |E|)`.
* `TransferModels.Flows`: capacitated flows. In the arc coordinates the coefficient is `p ∑ c cᵀ` on
  the circulation space. A bridge has variance zero.
* `TransferModels.Chart`: the metric condition for a nonorthogonal chart, and three parallel routes.

**Strict feasibility.** `Flows.StrictLimit` asks for a point of the limiting flow body which is strict
at the arcs lying on a cycle. An arc on no cycle, for instance a bridge, may be saturated or have
equal bounds.

**Metric.** In the chart `e` the coefficient is `e C eᵀ`, where the transpose refers to the two inner
products. It is `c I` in the intrinsic metric if and only if its product with the Gram operator of the
chart is `c I`.

This file states the variance of an arc for the integer moves of the lifted walk.
-/

noncomputable section

open Finset

namespace ReflectedFiber.TransferModels.Flows

open FiberMix FiberMix.Network NetworkWidth

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {N : Network V E}

/-- The diagonal entries of the covariance of the lifted moves at the two coordinates `x_e - l_e`
and `u_e - x_e` are both `p ∑_c c_e²`. -/
theorem arcVariance_eq_moves (hne : N.cycleVecs.Nonempty) (e : E) :
    (data (N.flowMoves hne)).prob * ∑ g ∈ (data (N.flowMoves hne)).moves, (g (low e) : ℝ) ^ 2 =
        arcVariance N e ∧
      (data (N.flowMoves hne)).prob * ∑ g ∈ (data (N.flowMoves hne)).moves, (g (high e) : ℝ) ^ 2 =
        arcVariance N e := by
  have key (j : Fin (Fintype.card (E ⊕ E)))
      (hj : ∀ g : E → ℤ, (renumber (liftVec g) j : ℝ) ^ 2 = (g e : ℝ) ^ 2) :
      (data (N.flowMoves hne)).prob * ∑ g ∈ (data (N.flowMoves hne)).moves, (g j : ℝ) ^ 2 =
        arcVariance N e := by
    have h1 := sum_moves hne (fun g => (g j : ℝ) ^ 2) fun g => by simp
    simp only [hj, smul_eq_mul] at h1
    rw [arcVariance, ← h1, prob_eq]
    ring
  exact ⟨key _ fun g => by rw [low, renumber_apply]; rfl,
    key _ fun g => by rw [high, renumber_apply]; simp [liftVec]⟩

/-- **A fixed bridge.** For all integer balances and bounds, every feasible flow has the same value at
an arc which is the only one crossing some cut. -/
theorem bridge_flow_constant {S : Finset V} {e : E} (h : N.outArcs S ∪ N.inArcs S = {e})
    {b : V → ℤ} {l u : E → ℤ} (x y : N.Flow b l u) : x.1 e = y.1 e := by
  have := circulation_bridge N h (z := x.1 - y.1) (by rw [N.div_sub, x.2.2, y.2.2, sub_self])
  exact sub_eq_zero.1 this

end ReflectedFiber.TransferModels.Flows
