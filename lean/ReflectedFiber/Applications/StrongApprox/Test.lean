import ReflectedFiber.Applications.StrongApprox
import ReflectedFiber.Energy
import ReflectedFiber.Test.Cell

/-!
# Checks for `Applications.StrongApprox`

The statements are written out without `extForm` where possible and applied with no hypotheses beyond
the data of Chapter 4. On the interval `x + y = L` the case of infinite energy occurs.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

namespace ReflectedFiber.StrongApprox.Check

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F)

/-- Strong convergence written out: one sequence works for every `δ`. -/
example {u : S.V → ℝ} (hu : MemLp u 2 (Body.vol S.body)) :
    ∃ f : ∀ k, F.State k → ℝ, ∀ δ > 0, ∃ g : S.V → ℝ, Continuous g ∧
      ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body < δ ∧
      ∀ᶠ k in atTop, (F.card k : ℝ)⁻¹ * ∑ z, (g (S.pos k z) - f k z) ^ 2 < δ := by
  obtain ⟨f, -, hf⟩ := exists_strong S hu
  refine ⟨f, fun δ hδ => ?_⟩
  simpa only [FiberFamily.inner, ← sq] using hf δ hδ

/-- The two cases, with the matrix of Theorem A. At finite energy the sequence is that of Energy;
at infinite energy the discrete energies are eventually above every bound. -/
example : ∃ C, IsEffective S Λ C ∧ ∀ u : S.V → ℝ, MemLp u 2 (Body.vol S.body) →
    (∀ G, Body.HasWeakGrad S.body u G → ∃ f, S.Strong f u ∧
      Tendsto (fun k => F.energy k (f k)) atTop (𝓝 (Body.form S.body C G G))) ∧
    ((∀ G, ¬ Body.HasWeakGrad S.body u G) → ∃ f, S.Strong f u ∧
      ∀ J, ∀ᶠ k in atTop, J ≤ F.energy k (f k)) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective S Λ
  refine ⟨C, hC, fun u hu => ⟨Energy.energyUpper S Λ hC u, fun h => ?_⟩⟩
  obtain ⟨f, hf, hE⟩ := exists_strong_of_infinite S Λ hu h
  exact ⟨f, hf, tendsto_atTop.1 hE⟩

/-- Both Mosco inequalities on `L²(ν)` for the same matrix. -/
example {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) (u : S.V → ℝ)
    (hu : MemLp u 2 (Body.vol S.body)) :
    (∀ f, S.Weak f u → extForm S.body C u ≤
      liminf (fun k => ENNReal.ofReal (F.energy k (f k))) atTop) ∧
    ∃ f, S.Strong f u ∧
      limsup (fun k => ENNReal.ofReal (F.energy k (f k))) atTop ≤ extForm S.body C u := by
  obtain ⟨f, hf, hE⟩ := exists_recovery S Λ hC hu
  exact ⟨fun _ h => extForm_le_liminf S Λ hC h, f, hf, hE.limsup_eq.le⟩

/-- The interval: a function of infinite energy, a strong approximation and its energies. -/
example : ∃ u : Test.segLimit.V → ℝ, MemLp u 2 (Body.vol Test.segLimit.body) ∧
    (∀ G, ¬ Body.HasWeakGrad Test.segLimit.body u G) ∧
    ∃ f, Test.segLimit.Strong f u ∧
      Tendsto (fun k => Test.segFamily.energy k (f k)) atTop atTop := by
  obtain ⟨u, hu, h⟩ := exists_infinite Test.segLimit 0
  have h' := extForm_eq_top_iff.1 h
  exact ⟨u, hu, h', exists_strong_of_infinite Test.segLimit Test.segLabels hu h'⟩

end ReflectedFiber.StrongApprox.Check

open ReflectedFiber.StrongApprox

#check @exists_strong_restrict
#check @exists_strong
#check @tendsto_energy_atTop
#check @exists_strong_of_infinite
#check @extForm_le_liminf
#check @exists_recovery
#check @exists_infinite
#print axioms extForm
#print axioms extForm_of_weakGrad
#print axioms extForm_eq_top_iff
#print axioms exists_not_weakGrad
#print axioms exists_strong_restrict
#print axioms exists_strong
#print axioms tendsto_energy_atTop
#print axioms exists_strong_of_infinite
#print axioms extForm_le_liminf
#print axioms exists_recovery
#print axioms exists_infinite
