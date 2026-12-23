import ReflectedFiber.Consequences.Period
import ReflectedFiber.Consequences.Scaling.Body

/-!
# Mixing times in linear coordinates

* `tendsto_mixTime`: if one matrix is effective on every subsequence with bounded labels, then
  `T_L(ε) / L²` converges along the whole family.
* `mixTime_chart`: the limiting time may be computed in any affine chart `x ↦ a + e x`, provided the
  coefficient `T` of the chart satisfies the metric condition `C = e T eᵀ`, where `eᵀ` is the
  adjoint for the given inner products. The chart need not be orthogonal.
-/

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels

/-- The limit of `T_L(ε) / L²` along the whole family. -/
theorem tendsto_mixTime {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
    {C : S.V →L[ℝ] S.V}
    (hC : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) (Λ : BoundedLabels (F.subseq φ hφ)),
      IsEffective (S.subseq φ hφ) Λ C) {q : ℝ → S.V → S.V → ℝ}
    (hq : Body.IsHeatKernel S.body C q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
      (𝓝 (Body.mixTime S.body q ε)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, hna⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, ⟨Λ⟩⟩ := Cell.subsequenceExists (F.subseq _ hna)
  let Λ' : BoundedLabels (F.subseq ((ns ∘ a) ∘ φ) (hna.comp hφ)) := Λ
  exact ⟨a ∘ φ, (Period.tendsto_subseq S (hna.comp hφ) Λ' (hC _ _ Λ') hq h0 h1).2⟩

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The worst distance is invariant under an affine chart. -/
theorem worstTV_chart (e : V ≃L[ℝ] W) (a : W) (K : Set W) (q : ℝ → W → W → ℝ) (t : ℝ) :
    Body.worstTV (Neumann.chart e a ⁻¹' K)
      (fun t x y => q t (Neumann.chart e a x) (Neumann.chart e a y)) t = Body.worstTV K q t := by
  have hs : Function.Surjective fun x : Neumann.chart e a ⁻¹' K =>
      (⟨Neumann.chart e a x, x.2⟩ : K) := fun y =>
    ⟨⟨(Neumann.chart e a).symm y, by simp⟩, Subtype.ext (by simp)⟩
  rw [Body.worstTV, Body.worstTV, ← hs.iSup_comp]
  exact iSup_congr fun x => Neumann.tv_comp_chart e a q t x

/-- **The limiting time in a chart.** `q'` is any heat kernel for the coefficient `T` on the body
written in the coordinates of the chart. -/
theorem mixTime_chart (e : V ≃L[ℝ] W) (a : W) {K : Set W} {C : W →L[ℝ] W} {T : V →L[ℝ] V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hT : Body.IsPosDef T)
    (hCT : ∀ w, C w = e (T ((e : V →L[ℝ] W).adjoint w)))
    {q : ℝ → W → W → ℝ} (hq : Body.IsHeatKernel K C q) {q' : ℝ → V → V → ℝ}
    (hq' : Body.IsHeatKernel (Neumann.chart e a ⁻¹' K) T q') (ε : ℝ) :
    Body.mixTime K q ε = Body.mixTime (Neumann.chart e a ⁻¹' K) q' ε := by
  have h1 := Neumann.isHeatKernel_comp_chart e a hCT hq
  have h2 : Body.mixTime K q ε = Body.mixTime (Neumann.chart e a ⁻¹' K)
      (fun t x y => q t (Neumann.chart e a x) (Neumann.chart e a y)) ε := by
    simp only [Body.mixTime, worstTV_chart e a K q]
  rw [h2]
  refine Scaling.mixTime_congr ((Neumann.chart e a).isCompact_preimage.2 hK) ?_ ?_ hT h1 hq' ε
  · have : (Neumann.chart e a : V → W) = (fun y => a + y) ∘ (e : V →ₗ[ℝ] W) := rfl
    rw [this, preimage_comp]
    exact (hc.translate_preimage_right a).linear_preimage _
  · rw [← (Neumann.chart e a).preimage_interior]
    obtain ⟨y, hy⟩ := hi
    exact ⟨(Neumann.chart e a).symm y, by simpa using hy⟩

end ReflectedFiber.TransferModels
