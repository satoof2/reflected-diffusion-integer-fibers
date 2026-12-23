import ReflectedFiber.Applications.StripSpeed.Mixing
import ReflectedFiber.Applications.FiniteCells.Solver
import Mathlib.Analysis.SpecificLimits.Basic

/-! The finite transverse cell speed for the short-column family in tables.tex §16.
The last theorem concerns the leading term only. -/

namespace ReflectedFiber.Applications.StripSpeed

/-- The speed on the `m + 1` transverse layers, with each of the six signed
proposals carrying probability `1/12`. -/
theorem cell_speed (m : ℕ) :
    IsLeast (Set.range fun f => (1 / 12 : ℝ) / (m + 1) *
      FiniteCells.cost (FiniteCells.castEdges (FiniteCells.stripEdges (m + 1))) f)
      ((3 * m + 2) / (24 * (m + 1))) := by
  have h := FiniteCells.strip_isLeast (show 1 ≤ m + 1 by omega)
  rw [FiniteCells.strip_value] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Algebraic conversion from the cell speed to the proposed leading coefficient. -/
theorem inverse_cell_speed (m : ℕ) :
    ((3 * (m : ℝ) + 2) / (24 * (m + 1)))⁻¹ =
      8 * (1 + 1 / (3 * m + 2)) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd : 3 * (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The uncorrected leading coefficient when the short margin diverges. -/
theorem coefficient_tendsto :
    Filter.Tendsto (fun m : ℕ =>
      8 * (1 + 1 / (3 * (m : ℝ) + 2))) Filter.atTop (nhds 8) := by
  have h : Filter.Tendsto (fun m : ℕ => (3 * (m : ℝ) + 2)⁻¹)
      Filter.atTop (nhds 0) := by
    exact (tendsto_mul_add_inv_atTop_nhds_zero 3 2 (by norm_num)).comp
      tendsto_natCast_atTop_atTop
  convert (Filter.Tendsto.const_add 1 h).const_mul 8 using 1 <;> norm_num

open Filter Topology

/-- Chapter 16, indexed by n = k+1. Zero-width strips are also allowed. -/
theorem leading (w : ℕ → ℕ) (hw : Thin w) (hn : ∀ k, w k ≤ k+1) :
    Tendsto (fun k => (tableTime (hn k) : ℝ) / ((k+1 : ℕ) : ℝ)^2 -
      8 * H * (1 + 1 / (3 * (w k : ℝ) + 2))) atTop (𝓝 0) := by
  simp_rw [table_eq w]
  change Tendsto (fun k => ratio w k - 8 * H * (1 + 1 / (3 * (w k : ℝ) + 2))) _ _
  refine reassemble w _ ?_ ?_
  · intro φ hφ m hm
    have h := fixedMix hw hφ hm
    rw [div_eq_mul_inv, speed, inverse_cell_speed] at h
    have e := h.sub (tendsto_const_nhds (x := 8 * H * (1 + 1 / (3 * (m : ℝ) + 2))))
    rw [show H * (8 * (1 + 1 / (3 * (m : ℝ) + 2))) - 8 * H * (1 + 1 / (3 * m + 2)) = 0
      by ring] at e
    simpa only [Function.comp_def,hm] using e
  · intro φ hφ hd
    have e := (wideMix hw hφ hd).sub ((coefficient_tendsto.comp hd).mul_const H)
    rw [sub_self] at e
    apply e.congr
    intro k
    simp only [Function.comp_apply]
    ring

end ReflectedFiber.Applications.StripSpeed

#check ReflectedFiber.Applications.StripSpeed.cell_speed
#print axioms ReflectedFiber.Applications.StripSpeed.cell_speed
#check ReflectedFiber.Applications.StripSpeed.inverse_cell_speed
#print axioms ReflectedFiber.Applications.StripSpeed.inverse_cell_speed
#check ReflectedFiber.Applications.StripSpeed.coefficient_tendsto
#print axioms ReflectedFiber.Applications.StripSpeed.coefficient_tendsto
