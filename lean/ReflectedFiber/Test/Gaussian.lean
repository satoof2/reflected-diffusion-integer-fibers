module

public import ReflectedFiber.Gaussian
public import ReflectedFiber.Test.Core

/-!
# Tests for `ReflectedFiber.Gaussian`

The conclusions apply to the segments of `Test.Core`, including starts at the endpoints. The
one-point fiber and the time `t = 0` are covered by the moment bound.
-/

public section

open Filter Topology

namespace ReflectedFiber.Test

open Gaussian Contract

variable (hG : GaussianBounds segData)

include hG

example : NearbyStarts (F := segFamily) := nearbyStarts hG

example : DensityBounds (F := segFamily) := densityBounds segLimit hG

/-- Fourth moments from the base point, which is the left endpoint, uniformly in `L` and `t`. -/
example : ∃ C : ℝ, ∀ k t : ℕ,
    ∑ y, (segFamily.P k ^ t) (segLimit.base k) y *
      ((segFamily.graph k).dist (segLimit.base k) y : ℝ) ^ 4 ≤ C * √t ^ 4 := by
  obtain ⟨C, hC⟩ := momentBounds hG 4
  exact ⟨C, fun k t => hC segFamily k t _⟩

omit hG in
/-- The lower Gaussian bound is not claimed below the distance: the probability is zero there. -/
example (k t : ℕ) (x y : segFamily.State k) (h : t < (segFamily.graph k).dist x y) :
    (segFamily.P k ^ t) x y = 0 := P_pow_eq_zero_of_lt_dist h

end ReflectedFiber.Test
