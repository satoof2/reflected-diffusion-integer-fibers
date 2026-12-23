import ReflectedFiber.Applications.UniformThreshold

open Filter Set Topology

namespace ReflectedFiber.UniformThreshold.Check

open Body

-- The chapter's scaling data suffice to supply the effective matrix and heat kernel.
example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    (Λ : BoundedLabels F) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C q, IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧
      ∀ η > 0, ∀ᶠ k in atTop, ∀ z : F.State k, ∀ e ∈ Icc a b,
        |(F.mixTimeFrom k z e : ℝ) / (F.scale k : ℝ) ^ 2 -
          Body.mixTimeFrom S.body q (S.pos k z) e| < η ∧
        |(F.mixTimeFrom k z e : ℝ) /
          ((F.scale k : ℝ) ^ 2 * Body.mixTimeFrom S.body q (S.pos k z) e) - 1| < η := by
  obtain ⟨C, q, hC, hq, -⟩ := UniformTV.exists_uniformTV S Λ
  refine ⟨C, q, hC, hq, fun η hη => ?_⟩
  filter_upwards [uniformAbsolute hC hq ha hb η hη, uniformRelative hC hq ha hb η hη]
    with k hAbs hRel z e he
  exact ⟨hAbs z e he, hRel z e he⟩

#check @continuousOn_mixTimeFrom
#check @exists_pos_le_mixTimeFrom
#check @uniformAbsolute
#check @uniformRelative
#print axioms continuousOn_mixTimeFrom
#print axioms exists_pos_le_mixTimeFrom
#print axioms uniformAbsolute
#print axioms uniformRelative

end ReflectedFiber.UniformThreshold.Check
