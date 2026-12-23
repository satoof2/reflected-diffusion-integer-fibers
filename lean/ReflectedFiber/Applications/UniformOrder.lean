import ReflectedFiber.Applications.Clocks
import FiberMix.Main

/-! Transfer of scale.tex, th:main, from FiberMix 570a7f57.
Constants precede the fiber; no analytic estimates are assumed. -/
namespace ReflectedFiber.UniformOrder
open ReflectedFiber.Gaussian (fmMoves)

/-- Uniform gap, quarter-precision, and variable-precision estimates. -/
theorem uniform_order {m n : ℕ} (D : MoveData m n) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ (S : SingleFiber D) (h : 1 < S.card),
        FiberMix.Between c C (1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩)
          ((S.width : ℝ) ^ 2)⁻¹ ∧
        FiberMix.Between c C (S.mixTime S.P (1 / 4) : ℝ) ((S.width : ℝ) ^ 2) ∧
        (d₀ ≤ S.width → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
          FiberMix.Between c C (S.mixTime S.P ε : ℝ)
            ((S.width : ℝ) ^ 2 * Real.log (1 / ε))) := by
  obtain ⟨c, C, d₀, hc, hC, hd, hall⟩ := FiberMix.main D.A (fmMoves D)
  refine ⟨c, C, d₀, hc, hC, hd, fun S h => ?_⟩
  obtain ⟨hg, ht, he⟩ := hall (S.slice h)
  rw [SingleFiber.gap_slice, SingleFiber.width_slice] at hg
  refine ⟨hg, ?_, ?_⟩
  · obtain ⟨t, hit, ht⟩ := ht
    rw [← (S.hit_slice_P h (by norm_num)).1 hit] at ht
    exact ht
  · intro hD ε hε hεq
    obtain ⟨t, hit, ht⟩ := he hD ε hε hεq
    rw [← (S.hit_slice_P h hε).1 hit] at ht
    exact ht
end ReflectedFiber.UniformOrder
