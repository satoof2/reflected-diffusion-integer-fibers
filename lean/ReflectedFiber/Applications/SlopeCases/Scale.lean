import ReflectedFiber.Consequences.Collapse

/-!
# Families that need another scale

* `isEmpty_scalingLimit_of_width`: if the width is `o(L)`, the hypothesis of Chapter 4 fails.
* `sqrt_scale`: `x + y = ⌊√L⌋`. The right hand side divided by `L` tends to `0`, whose slope body is
  the point `0`. There is no limit body with two points in the scale `L`, but there is one in the scale
  `⌊√L⌋`. This is not a family `L b + c`; for those `isEmpty_scalingLimit` excludes every scale.
-/

noncomputable section

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody)
open ReflectedFiber.Collapse (width)

namespace ReflectedFiber.SlopeCases

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- If the largest coordinate range is `o(L)`, then no choice of base points gives a `ScalingLimit`:
the limit body would be `{0}`. -/
theorem isEmpty_scalingLimit_of_width
    (h : Tendsto (fun k => (width F k : ℝ) / F.scale k) atTop (𝓝 0)) : IsEmpty (ScalingLimit F) := by
  refine ⟨fun S => ?_⟩
  have h1 := Collapse.tendsto_hausdorffEDist_iff.2 (Collapse.collapses_of_width h S.base)
  have h2 : Tendsto (fun k => Metric.hausdorffEDist (S.scaledFiber k) S.K +
      Metric.hausdorffEDist (S.scaledFiber k) {0}) atTop (𝓝 0) := by
    rw [← add_zero (0 : ENNReal)]
    exact S.tendsto_scaledFiber.add h1
  have h3 : Metric.hausdorffEDist S.K {0} = 0 := by
    refine le_antisymm (ge_of_tendsto' h2 fun k => ?_) bot_le
    rw [Metric.hausdorffEDist_comm (s := S.scaledFiber k) (t := S.K)]
    exact Metric.hausdorffEDist_triangle
  have h4 := (S.isCompact.isClosed.hausdorffEDist_zero_iff isClosed_singleton).1 h3
  exact not_nontrivial_singleton (h4 ▸ S.nontrivial)

/-! ### A family with another scale -/

open Test Collapse in
/-- **A scale other than `L` can be needed.** For `x + y = ⌊√L⌋` the right hand sides divided by `L`
tend to `0`, whose slope body is a point. The scale `L` gives no `ScalingLimit`, the scale `⌊√L⌋` gives
the segment of the family `x + y = L`. -/
theorem sqrt_scale :
    (∀ i, Tendsto (fun k => (sqrtFamily.rhs k i : ℝ) / sqrtFamily.scale k) atTop (𝓝 0)) ∧
    slopeBody segData 0 = {0} ∧ IsEmpty (ScalingLimit sqrtFamily) ∧
    ∃ (hs : ∀ k, 0 < Nat.sqrt (k + 1)) (ht : Tendsto (fun k => Nat.sqrt (k + 1)) atTop atTop)
      (S : ScalingLimit (Contract.rescale sqrtFamily _ hs ht)), S.K = segPoint '' Icc 0 1 := by
  have hs (k : ℕ) : 0 < Nat.sqrt (k + 1) := Nat.sqrt_pos.2 k.succ_pos
  have ht : Tendsto (fun k => Nat.sqrt (k + 1)) atTop atTop :=
    tendsto_atTop.2 fun B => by
      filter_upwards [eventually_ge_atTop (B * B)] with k hk
      exact Nat.le_sqrt.2 (by omega)
  refine ⟨fun i => ?_, ?_, isEmpty_scalingLimit_of_width tendsto_width_sqrtFamily, hs, ht, ?_⟩
  · refine tendsto_width_sqrtFamily.congr fun k => ?_
    rw [width_sqrtFamily, Real.nat_floor_real_sqrt_eq_nat_sqrt, scale_sqrtFamily]
    simp [sqrtFamily, segRhs]
  · ext x
    simp only [slopeBody, segData, Fin.forall_fin_succ, Fin.sum_univ_two, mem_ofPred_eq,
      mem_singleton_iff]
    constructor
    · intro h
      simp at h
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      simp
  · have hpred (k : ℕ) : Nat.sqrt (k + 1) - 1 + 1 = Nat.sqrt (k + 1) := Nat.sub_add_cancel (hs k)
    refine ⟨⟨fun k => segState (Nat.sqrt (k + 1)) 0 (Nat.zero_le _), segPoint '' Icc 0 1,
      segLimit.isCompact, segLimit.nontrivial, ?_⟩, rfl⟩
    refine (segLimit.tendsto_hausdorffEDist.comp ((tendsto_sub_atTop_nat 1).comp ht)).congr
      fun k => ?_
    -- the fiber at `N = ⌊√L⌋` is the member `N - 1` of the segment family
    have key (N : ℕ) (hN : N - 1 + 1 = N) : range (fun z : segFamily.State (N - 1) =>
        (segFamily.scale (N - 1) : ℝ)⁻¹ • (toE z.1 - toE (segLimit.base (N - 1)).1)) =
        range fun z : segData.fiber (segRhs N) =>
          (N : ℝ)⁻¹ • (toE z.1 - toE (segState N 0 (Nat.zero_le _)).1) := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, hN.symm⟩
      rfl
    exact congrArg (fun A => Metric.hausdorffEDist A (segPoint '' Icc 0 1)) (key _ (hpred k))

end ReflectedFiber.SlopeCases
