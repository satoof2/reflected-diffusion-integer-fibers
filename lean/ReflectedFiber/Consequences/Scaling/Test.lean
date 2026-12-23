import ReflectedFiber.Consequences.Scaling
import ReflectedFiber.Test.Core

/-!
# Tests for the change of scale

The statements of `Contracts` are proved without additional hypotheses, and the hypothesis of
`Contract.AccumulationValues` holds for the segments `x + y = L`.
-/

open Filter Topology

namespace ReflectedFiber.Scaling.Test

open Contract ReflectedFiber.Test

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

example (S : ScalingLimit F) : ScaleChange S := scaleChange S

example (F : FiberFamily D) : AccumulationValues F := accumulationValues F

example (S : ScalingLimit F) {C : S.V →L[ℝ] S.V} (hC : Body.IsPosDef C) : BodyScaling S.body C :=
  bodyScaling_body S hC

/-- The two constants of the text differ by nine: `L` against `3 L`. -/
example (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C)
    {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / (3 * F.scale k : ℝ) ^ 2) atTop
      (𝓝 (Body.mixTime S.body q ε / 9)) := by
  have h : Tendsto (fun k => (3 * F.scale k : ℝ) / F.scale k) atTop (𝓝 3) :=
    tendsto_const_nhds.congr fun k => (mul_div_cancel_right₀ _ (F.scale_cast_pos k).ne').symm
  have := tendsto_mixTime_real hC hq (by norm_num) h h0 h1
  norm_num at this ⊢
  exact this

/-- For the segments the scale `L` is the largest coordinate range. -/
theorem seg_isMaxRange : IsMaxRange segFamily := by
  intro k
  have e : segFamily.scale k = k + 1 := rfl
  rw [e]
  refine ⟨fun i z w => ?_, 0, segState (k + 1) (k + 1) le_rfl, segState (k + 1) 0 (Nat.zero_le _), ?_⟩
  · obtain ⟨a, ha, rfl⟩ := exists_segState z
    obtain ⟨b, hb, rfl⟩ := exists_segState w
    fin_cases i <;> simp [segState] <;> omega
  · simp [segState]

/-- Accumulation values exist for the segments at every accuracy, and they are represented. -/
example {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ τ, 0 < τ ∧
    MapClusterPt τ atTop (fun k => (segFamily.mixTime k ε : ℝ) / (segFamily.scale k : ℝ) ^ 2) := by
  obtain ⟨φ, hφ, h⟩ := exists_subseq_tendsto seg_isMaxRange strictMono_id
  obtain ⟨τ, hτ, hl⟩ := h ε h0 h1
  exact ⟨τ, hτ, MapClusterPt.of_comp hφ.tendsto_atTop hl.mapClusterPt⟩

end ReflectedFiber.Scaling.Test
