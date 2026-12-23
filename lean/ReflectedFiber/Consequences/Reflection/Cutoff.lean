module

public import ReflectedFiber.Consequences.Reflection.Face
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Test functions at a smooth face

* `generator_const_mul`: `div (C ∇)` of `⟪y - x, v⟫ ⟪y - x, w⟫` at `x` is `⟪C v, w⟫ + ⟪C w, v⟫`. This is
  the origin of the factor two in the covariance `2 C`.
* `generator_inner`, `generator_one`: affine functions and cutoffs contribute zero.
* `exists_cutoff`: a cutoff compatible with the conormal condition on a face.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Reflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The generator on polynomials of degree two -/

theorem generator_const_mul (C : V →L[ℝ] V) (x v w : V) :
    generator C (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) x = ⟪C v, w⟫ + ⟪C w, v⟫ := by
  have hd (a y : V) : HasFDerivAt (fun y => ⟪y - x, a⟫) (innerSL ℝ a) y := by
    have h : (fun y => ⟪y - x, a⟫) = fun y => innerSL ℝ a y - ⟪a, x⟫ := by
      funext y
      rw [real_inner_comm, inner_sub_right]
      rfl
    rw [h]
    exact (innerSL ℝ a).hasFDerivAt.sub_const _
  have hg (y : V) : ∇ (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) y = ⟪y - x, w⟫ • v + ⟪y - x, v⟫ • w := by
    refine ext_inner_right ℝ fun z => ?_
    have h := (hd v y).mul (hd w y)
    change HasFDerivAt (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) _ y at h
    rw [gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]
    simp [inner_add_left, real_inner_smul_left]
    ring
  have hW (y : V) : HasFDerivAt (fun y => C (∇ (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) y))
      ((innerSL ℝ w).smulRight (C v) + (innerSL ℝ v).smulRight (C w)) y := by
    simp only [hg, map_add, map_smul]
    exact ((hd w y).smul_const (C v)).add ((hd v y).smul_const (C w))
  have hp (a b : V) : ∑ i, ⟪stdOrthonormalBasis ℝ V i, ⟪a, stdOrthonormalBasis ℝ V i⟫ • C b⟫ =
      ⟪C b, a⟫ := by
    rw [← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm (C b), real_inner_comm a]
    ring
  rw [generator, divergence_eq_sum, (hW x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right,
    Finset.sum_add_distrib, hp]

theorem generator_inner (C : V →L[ℝ] V) (x v y : V) : generator C (fun y => ⟪y - x, v⟫) y = 0 := by
  have hg : ∇ (fun y => ⟪y - x, v⟫) = fun _ => v := by
    funext y
    refine ext_inner_right ℝ fun z => ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply,
      fderiv_inner_apply ℝ (by fun_prop) (differentiableAt_const _)]
    simp [fderiv_sub_const, real_inner_comm]
  rw [generator, hg]
  simp [divergence]

theorem generator_one {χ : V → ℝ} {x : V} (h : χ =ᶠ[𝓝 x] 1) (C : V →L[ℝ] V) :
    generator C χ x = 0 := by
  rw [generator_congr h, generator]
  have : ∇ (1 : V → ℝ) = fun _ => 0 := by
    funext y
    simp [gradient, Pi.one_def]
  rw [this]
  simp [divergence]

/-! ### Cutoffs -/

/-- A cutoff near `x₀` whose derivative in a transversal direction `N` vanishes on the hyperplane
`⟪n, y - x₀⟫ = 0`. -/
theorem exists_cutoff {x₀ n N : V} (hκ : 0 < ⟪n, N⟫) {U : Set V} (hU : U ∈ 𝓝 x₀) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ y, 0 ≤ χ y) ∧
      (∀ y, χ y ≤ 1) ∧ χ =ᶠ[𝓝 x₀] 1 ∧ ∀ y, ⟪n, y - x₀⟫ = 0 → fderiv ℝ χ y N = 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  let κ := ⟪n, N⟫
  let D := 1 + κ⁻¹ * ‖N‖
  have hκ : 0 < κ := hκ
  have hD : 0 < D := by positivity
  let R := r / D
  have hR : 0 < R := by positivity
  let h : V → ℝ := fun y => ⟪n, y - x₀⟫
  let P : V → V := fun y => (y - x₀) - (κ⁻¹ * h y) • N
  have hh : ContDiff ℝ ∞ h := contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_id.sub contDiff_const).sub ((contDiff_const.mul hh).smul contDiff_const)
  let b₁ : ContDiffBump (0 : V) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let χ : V → ℝ := fun y => b₁ (P y) * b₂ (h y)
  have hχ : ContDiff ℝ ∞ χ := (b₁.contDiff.comp hP).mul (b₂.contDiff.comp hh)
  have hs : tsupport χ ⊆ Metric.closedBall x₀ r := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have h1 : P y ∈ Metric.ball 0 R := by
      rw [← b₁.support_eq]
      exact fun h0 => hy (by simp only [χ, h0, zero_mul])
    have h2 : h y ∈ Metric.ball 0 R := by
      rw [← b₂.support_eq]
      exact fun h0 => hy (by simp only [χ, h0, mul_zero])
    rw [mem_ball_zero_iff] at h1 h2
    have e : y - x₀ = P y + (κ⁻¹ * h y) • N := by simp [P]
    rw [Metric.mem_closedBall, dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (inv_pos.2 hκ).le]
    calc ‖P y‖ + κ⁻¹ * ‖h y‖ * ‖N‖ ≤ R + κ⁻¹ * R * ‖N‖ := by gcongr
      _ = R * D := by simp only [D]; ring
      _ = r := div_mul_cancel₀ _ hD.ne'
  have h0 : h x₀ = 0 := by simp [h]
  have hP0 : P x₀ = 0 := by simp [P, h0]
  refine ⟨χ, hχ, (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport χ) hs,
    hs.trans hrU, fun y => mul_nonneg b₁.nonneg b₂.nonneg,
    fun y => (mul_le_mul b₁.le_one b₂.le_one b₂.nonneg zero_le_one).trans_eq (one_mul 1), ?_, fun y hy => ?_⟩
  · have h1 : Tendsto P (𝓝 x₀) (𝓝 0) := hP0 ▸ hP.continuous.tendsto x₀
    have h2 : Tendsto h (𝓝 x₀) (𝓝 0) := h0 ▸ hh.continuous.tendsto x₀
    filter_upwards [h1.eventually b₁.eventuallyEq_one, h2.eventually b₂.eventuallyEq_one]
      with y hy1 hy2
    simp only [χ, hy1, hy2, Pi.one_apply, mul_one]
  · have hy : h y = 0 := hy
    have hhs (s : ℝ) : h (y + s • N) = s * κ := by
      have : y + s • N - x₀ = (y - x₀) + s • N := by abel
      simp only [h, this, inner_add_right, inner_smul_right]
      rw [show ⟪n, y - x₀⟫ = 0 from hy, zero_add]
    have hPs (s : ℝ) : P (y + s • N) = P y := by
      simp only [P, hhs, hy]
      have : κ⁻¹ * (s * κ) = s := by field_simp
      rw [this, mul_zero, zero_smul]
      abel
    have h1 : HasDerivAt (fun s : ℝ => χ (y + s • N)) (fderiv ℝ χ y N) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => y + s • N) N 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add y
      have h3 : HasFDerivAt χ (fderiv ℝ χ y) (y + (0 : ℝ) • N) := by
        simpa using (hχ.differentiable (by simp) y).hasFDerivAt
      exact h3.comp_hasDerivAt 0 h2
    have h4 : (fun s : ℝ => χ (y + s • N)) =ᶠ[𝓝 0] fun _ => χ y := by
      have h5 : Tendsto (fun s : ℝ => s * κ) (𝓝 0) (𝓝 0) := by
        have : Continuous fun s : ℝ => s * κ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [h5.eventually b₂.eventuallyEq_one] with s hs
      have h6 : b₂ (0 : ℝ) = 1 := b₂.eventuallyEq_one.self_of_nhds
      simp only [χ, hPs, hhs, hs, hy, h6, Pi.one_apply]
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (χ y)).congr_of_eventuallyEq h4)

end ReflectedFiber.Reflection
