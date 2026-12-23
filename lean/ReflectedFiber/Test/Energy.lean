module

public import ReflectedFiber.Energy
public import ReflectedFiber.Test.Cell
import ReflectedFiber.ColumnsContract
import ReflectedFiber.Neumann

/-!
# Tests for `ReflectedFiber.Energy`

The two energy inequalities apply to the segment `x + y = L`, a family satisfying all hypotheses.
In particular the constant `1` has a recovery sequence with energies tending to zero.
-/

public section

open Filter Topology

namespace ReflectedFiber.Test

theorem seg_energyLimits : ∃ C, IsEffective segLimit segLabels C ∧
    Contract.EnergyLower segLimit C ∧ Contract.EnergyUpper segLimit C :=
  Energy.exists_energyLimits segLimit segLabels

theorem hasWeakGrad_one {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F) :
    Body.HasWeakGrad S.body (fun _ => (1 : ℝ)) fun _ => 0 := by
  have := Compact.isProbabilityMeasure (Columns.measureLimit S)
  refine ⟨MeasureTheory.memLp_const 1, MeasureTheory.memLp_const 0, fun φ h1 h2 h3 w => ?_⟩
  have h := Neumann.weakGrad_of_contDiff (f := fun _ : S.V => (1 : ℝ)) contDiff_const φ
    ⟨h1, h2, h3⟩ w
  have h0 : (InnerProductSpace.toDual ℝ S.V).symm 0 = 0 := LinearIsometryEquiv.map_zero _
  simp only [fderiv_fun_const, Pi.zero_apply, h0] at h
  exact h

/-- The constant `1` has a recovery sequence with energies tending to zero. -/
theorem seg_recovery_one : ∃ f, segLimit.Strong f (fun _ => 1) ∧
    Tendsto (fun k => segFamily.energy k (f k)) atTop (𝓝 0) := by
  obtain ⟨C, -, -, h⟩ := seg_energyLimits
  obtain ⟨f, hf, hE⟩ := h _ _ (hasWeakGrad_one segLimit)
  have h0 : Body.form segLimit.body C (fun _ => 0) (fun _ => 0) = 0 := by
    simp only [Body.form, map_zero, inner_zero_left, MeasureTheory.integral_zero]
  exact ⟨f, hf, h0 ▸ hE⟩

end ReflectedFiber.Test
