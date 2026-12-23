import ReflectedFiber.Applications.SlopeCases.Point
import ReflectedFiber.Applications.SlopeCases.Shift
import ReflectedFiber.Applications.SlopeCases.Strip

/-!
# Slope bodies: boundedness, one integral solution, and the case of a point

| `paper/arithmetic.tex` | Lean |
| --- | --- |
| L2, trivial recession cone, `|z| ≤ C |A z|` | `Dilation.recession_trivial`, `Dilation.sum_le_of_finite` |
| L4, `P` is nonempty and bounded | `slopeBody_nonempty`, `Dilation.isBounded_slopeBody` |
| L4, bounded and growing coordinates | `le_of_mem_zeros`, `exists_ge_of_notMem_zeros` |
| L10, one integral slope solution | `projection_stable`, `projection_constant`, `exists_labels`, `periodic_coefficient`, `single_limit` |
| L10, a singleton slope body | `exists_offsets`, `exists_width_le`, `isEmpty_scalingLimit`, `mixTime_periodic`, `not_positive_coefficient` |

`slope_cases` separates the two cases for a family `L b + c`. The positive-dimensional theorems need a
`ScalingLimit`, and one exists exactly if `P` has two points (`nonempty_scalingLimit_iff`). If `P` is a
point, the width is bounded, so no scale tending to infinity replaces `L`. Another scale can only help
for right hand sides that are not of the form `L b + c`, as in `sqrt_scale`.
-/

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine HasCoefficient)
open ReflectedFiber.Dilation (Feasible isBounded_slopeBody)
open ReflectedFiber.Collapse (width)

namespace ReflectedFiber.SlopeCases

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {b c : Fin m → ℤ} {L₀ : ℕ}

/-- A dilation of `b` by some `N ≥ 1` is feasible. -/
theorem feasible_nonempty (aff : IsAffine F b c L₀) : (Feasible D b).Nonempty := by
  have hb := isBounded_slopeBody (F.nonempty 0) (F.finite 0) b
  obtain ⟨v, hv⟩ := (vertex_shifts hb).nonempty (Dilation.nonempty_slopeBody aff)
  obtain ⟨u, -, hu0, hu⟩ := (vertex_shifts hb).exists_int hv
  exact ⟨_, Dilation.minors_pos D, u, hu0, funext fun i => by
    rw [hu, Pi.smul_apply, smul_eq_mul]⟩

/-- The hypothesis of Chapter 4 holds in the scale `L` if and only if `P` has two points. -/
theorem nonempty_scalingLimit_iff (aff : IsAffine F b c L₀) :
    Nonempty (ScalingLimit F) ↔ (slopeBody D b).Nontrivial := by
  refine ⟨fun ⟨S⟩ => ?_, fun h => ⟨(exists_scalingLimit aff h).choose⟩⟩
  by_contra h
  exact (isEmpty_scalingLimit aff (not_nontrivial_iff.1 h) F.scale F.scale_pos F.tendsto_scale).false
    S

/-- **The two cases.** For finite nonempty connected fibers at `L b + c` the slope body `P` is a
nonempty compact set. No boundedness is assumed.

* If `P` has two points, then `T_L(ε) / L²` is positive and periodic up to `o(1)`, and every feasible
  dilation of `b` is a period.
* If `P` is a point, then the width is bounded, no scale tending to infinity gives a limit body with
  two points, and `T_L(ε)` itself is eventually periodic, uniformly in `ε`, with the same periods. -/
theorem slope_cases (aff : IsAffine F b c L₀) :
    IsCompact (slopeBody D b) ∧ (slopeBody D b).Nonempty ∧ (Feasible D b).Nonempty ∧
    ((slopeBody D b).Nontrivial ∧ Nonempty (ScalingLimit F) ∧
        (∀ ε, 0 < ε → ε < 1 → ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧
          ∀ N ∈ Feasible D b, ∀ L, τ (L + N) = τ L) ∨
      (∃ p, slopeBody D b = {p}) ∧ (∃ B, ∀ k, width F k ≤ B) ∧
        (∀ (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop),
          IsEmpty (ScalingLimit (Contract.rescale F s hs ht))) ∧
        ∀ N ∈ Feasible D b, ∀ᶠ k in atTop, ∀ ε, F.mixTime (k + N) ε = F.mixTime k ε) := by
  have hne := Dilation.nonempty_slopeBody aff
  refine ⟨Period.isCompact_slopeBody (isBounded_slopeBody (F.nonempty 0) (F.finite 0) b), hne,
    feasible_nonempty aff, ?_⟩
  rcases (slopeBody D b).subsingleton_or_nontrivial with h | h
  · refine .inr ⟨(h.eq_empty_or_singleton).resolve_left hne.ne_empty, exists_width_le aff h,
      isEmpty_scalingLimit aff h, fun N ⟨hN, w, hw0, hw⟩ => ?_⟩
    exact mixTime_periodic aff h hN hw0 fun i => by rw [hw, Pi.smul_apply, smul_eq_mul]
  · exact .inl ⟨h, (nonempty_scalingLimit_iff aff).2 h, fun ε e0 e1 =>
      periodic_coefficient aff h e0 e1⟩

end ReflectedFiber.SlopeCases
