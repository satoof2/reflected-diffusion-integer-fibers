/- The statements of SquareBarriers concern the law of the reflected motion. Two realizations with the
same Neumann kernel and the same start have the same law on path space, whatever drivers and
pushes they use, so an event about the path may be checked on one of them. -/
module
public import ReflectedFiber.Applications.SquareReflection.Reflect
import ReflectedFiber.Applications.SquareReflection.Quadratic
import Mathlib.Topology.Compactness.Compact

public section
noncomputable section
namespace ReflectedFiber.SquareBarriers
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open Reflection MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

variable {k : ℕ} {a : ℝ}

theorem translate_injective : Function.Injective (translate (k := k) a) := fun x y h => by
  unfold translate at h
  exact Subtype.ext (add_left_cancel h)

/-- Failure probabilities of a measurable path event agree for any two realizations. -/
theorem failure_eq {P : HeatKernel k} {μ ν : Measure (Driver k)} {z : E k}
    {Z L Z' L' : Driver k → ℝ → E k} (h : ReflectedRealization a P μ z Z L)
    (h' : ReflectedRealization a P ν z Z' L') {R : (ℝ → E k) → Prop}
    (hR : MeasurableSet {p : Path k | R (physical a p)}) :
    μ {w | R (Z w)}ᶜ = ν {w | R (Z' w)}ᶜ := by
  have := h.noise.isProbabilityMeasure
  have := h'.noise.isProbabilityMeasure
  obtain ⟨x, -, hx, -, Y, hY, e, hm⟩ := h.law
  obtain ⟨x', -, hx', -, Y', hY', e', hm'⟩ := h'.law
  obtain rfl : x = x' := translate_injective (hx.trans hx'.symm)
  have h0 (w) : Y w 0 = x := translate_injective (a := a) <| by
    rw [hx, ← h.initial w, e]; simp [physical]
  have h0' (w) : Y' w 0 = x := translate_injective (a := a) <| by
    rw [hx, ← h'.initial w, e']; simp [physical]
  have hl := congrArg (fun ρ => ρ {p : Path k | R (physical a p)}ᶜ) (hm.path_law hm' hY hY' h0 h0')
  simp only [Measure.map_apply hY hR.compl, Measure.map_apply hY' hR.compl] at hl
  simpa only [e, e', preimage_compl, preimage_ofPred_eq] using! hl

/-- Joint continuity of the path and the time. -/
theorem continuous_physical : Continuous fun q : Path k × ℝ => physical a q.1 q.2 :=
  continuous_translate.comp
    (continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd))

end ReflectedFiber.SquareBarriers
