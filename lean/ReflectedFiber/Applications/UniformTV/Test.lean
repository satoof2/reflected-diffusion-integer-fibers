import ReflectedFiber.Applications.UniformTV
import ReflectedFiber.Test.Cell

/-!
# Checks for `Applications.UniformTV`

The statements are written out again, with no hypotheses beyond the data of Chapter 4, the matrix of
Theorem A and its heat kernel. The interval `x + y = L` is an instance.
-/

open Filter Set Topology

namespace ReflectedFiber.UniformTV.Check

open Body

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F)

/-- Positive times and time zero, without `limitTV`. -/
example {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} (hC : IsEffective S Λ C)
    (h : IsHeatKernel S.body C q) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z : F.State k,
      (∀ t > 0, |F.tv k (F.clock k t) z - Body.tv S.body q t (S.pos k z)| < ε) ∧
      |(1 - 1 / (F.card k : ℝ)) - 1| < ε := by
  intro ε hε
  filter_upwards [uniformTV S Λ hC h ε hε] with k hk z
  refine ⟨fun t ht => ?_, ?_⟩
  · simpa only [limitTV_of_pos ht] using hk t (le_of_lt ht) z
  · simpa only [limitTV_zero, clock_zero, tv_zero] using hk 0 le_rfl z

/-- Every step count `i` is covered, at the time `i / L²`. -/
example {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} (hC : IsEffective S Λ C)
    (h : IsHeatKernel S.body C q) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ (i : ℕ) (z : F.State k),
      |F.tv k i z - limitTV S.body q (i / (F.scale k : ℝ) ^ 2) (S.pos k z)| < ε := by
  intro ε hε
  filter_upwards [uniformTV S Λ hC h ε hε] with k hk i z
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  have h1 := hk (i / (F.scale k : ℝ) ^ 2) (by positivity) z
  rwa [FiberFamily.clock, div_mul_cancel₀ _ hL, Nat.floor_natCast] at h1

/-- The interval, with an actual matrix and heat kernel. -/
example : ∃ C q, IsEffective Test.segLimit Test.segLabels C ∧
    IsHeatKernel Test.segLimit.body C q ∧
    Tendsto (fun k => ⨆ a : Ici (0 : ℝ) × Test.segFamily.State k,
      |Test.segFamily.tv k (Test.segFamily.clock k a.1) a.2 -
        limitTV Test.segLimit.body q a.1 (Test.segLimit.pos k a.2)|) atTop (𝓝 0) := by
  obtain ⟨C, q, hC, hq, -⟩ := exists_uniformTV Test.segLimit Test.segLabels
  exact ⟨C, q, hC, hq, tendsto_iSup_error Test.segLimit Test.segLabels hC hq⟩

end ReflectedFiber.UniformTV.Check

open ReflectedFiber.UniformTV

#check @uniformTV
#check @tendsto_iSup_error
#check @uniformWorstTV
#check @continuousOn_limitTV
#check @exists_uniformTV
#print axioms limitTV
#print axioms limitWorstTV
#print axioms tv_zero
#print axioms average_uniform_of_compact
#print axioms compact_times
#print axioms small_times
#print axioms large_times
#print axioms uniformTV
#print axioms error_le_one
#print axioms tendsto_iSup_error
#print axioms uniformWorstTV
#print axioms continuousOn_limitTV
#print axioms exists_uniformTV
