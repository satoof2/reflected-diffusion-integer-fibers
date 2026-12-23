import ReflectedFiber.Consequences.Reflection
import ReflectedFiber.Main
import ReflectedFiber.Test.Cell

/-!
# Test: the segment `x + y = L`

The statements of `Consequences.Reflection` apply to a family satisfying all hypotheses of Chapter 4,
with the matrix, the kernel and the path law provided by Theorems A, B and C. The endpoint `0` of the
limiting segment is a smooth face, where the constraint `z_0 ≥ 0` is active.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Consequences
open scoped RealInnerProductSpace

namespace ReflectedFiber.Reflection.Test

open ReflectedFiber.Test

theorem seg_notMem_tight (i : Fin 2) : i ∉ tight segLimit := by
  intro h
  have := (mem_tight segLimit).1 h (segPoint 1) ⟨1, by norm_num, rfl⟩
  fin_cases i <;> simp [segPoint] at this

theorem zero_mem_body : (0 : segLimit.V) ∈ segLimit.body := segLimit.zero_mem_K

theorem seg_isSmoothFace : IsSmoothFace segLimit.body 0 (coordNormal segLimit 0) := by
  have h0 (k : ℕ) : offset segLimit k 0 = 0 := by simp [offset, segLimit, segState]
  have h1 (k : ℕ) : offset segLimit k 1 = 1 := by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hs : (segFamily.scale k : ℝ) = (k + 1 : ℕ) := rfl
    simp only [offset, hs]
    simp [segLimit, segState, hk]
  refine isSmoothFace_coord zero_mem_body (seg_notMem_tight 0) ?_ fun j _ hj => ?_
  · rintro ⟨c, hc, h⟩
    obtain ⟨k, hk⟩ := h.exists
    rw [h0] at hk
    simp at hk
    linarith
  · have : j = 1 := by omega
    subst this
    exact ⟨1, one_pos, .of_forall fun k => by rw [h1]; simp⟩

/-- All data exist, and the process of Theorem C from the endpoint is pushed in the direction `C n`. -/
theorem seg_reflection : ∃ C q Q, IsEffective segLimit segLabels C ∧
    Body.IsHeatKernel segLimit.body C q ∧
    Body.IsReflectedLaw segLimit.body q zero_le_one (0 : segLimit.V) Q ∧
    Tendsto (fun t => ‖∫ ω, (pos zero_le_one t ω - 0) ∂Q‖⁻¹ • ∫ ω, (pos zero_le_one t ω - 0) ∂Q)
      (𝓝[>] 0) (𝓝 (‖C (coordNormal segLimit 0)‖⁻¹ • C (coordNormal segLimit 0))) := by
  obtain ⟨C, hC, -⟩ := Main.theoremA segLimit segLabels
  obtain ⟨q, hq⟩ := (Main.theoremB segLimit segLabels C hC).1
  have hz : Tendsto (fun k => segLimit.pos k (segLimit.base k)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k => Subtype.ext ?_
    have h : dist (segLimit.scaled k (segLimit.base k)) (segLimit.X k (segLimit.base k)) ≤
        dist (segLimit.scaled k (segLimit.base k)) 0 :=
      dist_nearestPoint_le segLimit.isCompact _ segLimit.zero_mem_K
    rw [segLimit.scaled_base, dist_self] at h
    exact dist_le_zero.1 h
  obtain ⟨⟨Q, hQ⟩, -⟩ := (Main.theoremC segLimit segLabels C hC).2 q hq _ 0 hz 1 one_pos
  exact ⟨C, q, Q, hC, hq, hQ, law_direction hC hq one_pos hQ seg_isSmoothFace⟩

/-- The covariance per unit time in the interior of the segment is `2 C`. -/
theorem seg_covariance {C : segLimit.V →L[ℝ] segLimit.V} {q : ℝ → segLimit.V → segLimit.V → ℝ}
    (hC : IsEffective segLimit segLabels C) (hq : Body.IsHeatKernel segLimit.body C q)
    {x : segLimit.V} (hx : x ∈ interior segLimit.body) (v : segLimit.V) :
    Tendsto (fun t => (∫ y, q t x y * (⟪y - x, v⟫ * ⟪y - x, v⟫) ∂Body.vol segLimit.body) / t)
      (𝓝[>] 0) (𝓝 (2 * ⟪C v, v⟫)) := (process hC hq).1 x hx v v

end ReflectedFiber.Reflection.Test
