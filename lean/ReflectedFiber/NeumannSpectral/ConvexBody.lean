module

public import ReflectedFiber.Neumann
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Basis

/-!
# Facts on convex bodies used for the spectrum

* `ae_eq_const_of_weakGrad_eq_zero`: a function with vanishing weak gradient is constant.
* `not_finiteDimensional_L2`: `L²(K)` is infinite-dimensional in positive dimension.
* `isCompactOperator_incl_of_sobolevCompact`: `Contract.SobolevCompact K`, an open statement of Sobolev theory and here a
  hypothesis, gives a compact inclusion `H¹(K) → L²(K)`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Neumann

section Constants

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

open scoped Convolution in
/-- A function on a convex body with vanishing weak gradient is constant. No Poincaré inequality
or density of smooth functions is used. -/
theorem ae_eq_const_of_weakGrad_eq_zero (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {f : V → ℝ} (hf : MemLp f 2 (ProbabilityTheory.cond volume K))
    (h0 : ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K = 0) :
    ∃ c : ℝ, f =ᵐ[ProbabilityTheory.cond volume K] fun _ => c := by
  have hK0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hi).ne'
  have hKt : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hint : IntegrableOn f K volume := by
    have h1 := hf.integrable (by norm_num)
    rwa [ProbabilityTheory.cond, integrable_smul_measure (ENNReal.inv_ne_zero.2 hKt)
      (ENNReal.inv_ne_top.2 hK0)] at h1
  let g : V → ℝ := (interior K).indicator f
  have hg : LocallyIntegrable g volume :=
    ((integrable_indicator_iff isOpen_interior.measurableSet).2
      (hint.mono_set interior_subset)).locallyIntegrable
  have hg0 (φ : V → ℝ) (hφ : IsTest (interior K) φ) (w : V) :
      ∫ x, g x * fderiv ℝ φ x w = 0 := by
    have hz (x) (hx : x ∉ interior K) : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hx (hφ.tsupport_subset (tsupport_fderiv_subset ℝ h))
    have h1 : ∫ x, g x * fderiv ℝ φ x w = ∫ x in K, f x * fderiv ℝ φ x w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hz x fun h => hx (interior_subset h)]; simp]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ interior K
      · simp [g, hx]
      · simp [hz x hx]
    have h2 := h0 φ hφ w
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at h2
    rw [h1]
    exact (mul_eq_zero.1 h2).resolve_left
      (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 hKt, ENNReal.inv_ne_top.2 hK0⟩)
  let η : ℕ → ContDiffBump (0 : V) := fun n =>
    { rIn := 1 / ((n : ℝ) + 1)
      rOut := 2 * (1 / ((n : ℝ) + 1))
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith }
  have hη : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [η] using this
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let F : ℕ → V → ℝ := fun n => (η n).normed volume ⋆[L, volume] g
  have hF : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hη
      (K := 2) (.of_forall fun n => le_rfl) hg
  have hder (n : ℕ) (z : V) (hz : Metric.closedBall z (η n).rOut ⊆ interior K) :
      HasFDerivAt (F n) (0 : V →L[ℝ] ℝ) z := by
    set ψ : V → ℝ := (η n).normed volume
    have hψ : ContDiff ℝ ∞ ψ := (η n).contDiff_normed
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hψc : HasCompactSupport ψ := (η n).hasCompactSupport_normed
    have h1 := hψc.hasFDerivAt_convolution_right L.flip hg hψ1 z
    rw [convolution_flip] at h1
    refine h1.congr_fderiv ?_
    ext w
    rw [convolution_precompR_apply L.flip hg (hψc.fderiv ℝ) (hψ1.continuous_fderiv one_ne_zero)]
    let φ : V → ℝ := fun t => ψ (z - t)
    have hφ : IsTest (interior K) φ := by
      refine ⟨hψ.comp (contDiff_const.sub contDiff_id),
        hψc.comp_homeomorph (Homeomorph.subLeft z), ?_⟩
      refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hz
      intro t ht
      have h2 : z - t ∈ Function.support ψ := ht
      rw [(η n).support_normed_eq, mem_ball_zero_iff] at h2
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact h2.le
    have h2 (t : V) : fderiv ℝ φ t w = -(fderiv ℝ ψ (z - t) w) := by
      have h3 : HasFDerivAt (fun t : V => z - t) (-(ContinuousLinearMap.id ℝ V)) t :=
        (hasFDerivAt_id t).const_sub z
      have h4 := ((hψ1.differentiable one_ne_zero) (z - t)).hasFDerivAt.comp t h3
      have h5 : fderiv ℝ φ t = _ := h4.fderiv
      rw [h5]; simp
    have h3 := hg0 φ hφ w
    simp only [h2, mul_neg, integral_neg, neg_eq_zero] at h3
    rw [_root_.zero_apply, ← h3, convolution_def]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp [L, mul_comm]
  have hconst (x y : V) (hx : x ∈ interior K) (hy : y ∈ interior K)
      (hx' : Tendsto (fun n => F n x) atTop (𝓝 (g x)))
      (hy' : Tendsto (fun n => F n y) atTop (𝓝 (g y))) : f x = f y := by
    have hseg : segment ℝ x y ⊆ interior K := hc.interior.segment_subset hx hy
    have hsc : IsCompact (segment ℝ x y) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ, hsub⟩ := hsc.exists_cthickening_subset_open isOpen_interior hseg
    have h1 : ∀ᶠ n in atTop, F n x = F n y := by
      filter_upwards [hη.eventually_lt_const hδ] with n hn
      have h2 := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := F n)
        (f' := fun _ => (0 : V →L[ℝ] ℝ)) (C := 0)
        (fun z hz => (hder n z (((Metric.closedBall_subset_closedBall hn.le).trans
          (Metric.closedBall_subset_cthickening hz δ)).trans hsub)).hasFDerivWithinAt)
        (fun z _ => by simp) (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
      rw [zero_mul] at h2
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    have h2 := tendsto_nhds_unique (hx'.congr' h1) hy'
    simpa [g, hx, hy] using h2
  have hgood : ∀ᵐ x ∂ProbabilityTheory.cond volume K,
      x ∈ interior K ∧ Tendsto (fun n => F n x) atTop (𝓝 (g x)) :=
    (ae_mem_interior K hc hK.measurableSet).and
      (ProbabilityTheory.cond_absolutelyContinuous.ae_le hF)
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hK0 hKt
  obtain ⟨y, hy1, hy2⟩ := hgood.exists
  exact ⟨f y, hgood.mono fun x hx => hconst x y hx.1 hy1 hx.2 hy2⟩

/-- `L²` of a body of positive dimension is infinite-dimensional. -/
theorem not_finiteDimensional_L2 [Nontrivial V] (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ¬ FiniteDimensional ℝ (L2 K) := by
  intro hfin
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  have hcont (p : Polynomial ℝ) : Continuous fun x : V => p.eval ⟪w, x⟫ :=
    p.continuous.comp (by fun_prop)
  have hm (p : Polynomial ℝ) :
      MemLp (fun x : V => p.eval ⟪w, x⟫) 2 (ProbabilityTheory.cond volume K) :=
    Body.memLp_of_continuousOn hK hi (hcont p).continuousOn 2
  let Φ : Polynomial ℝ →ₗ[ℝ] L2 K :=
    { toFun := fun p => (hm p).toLp
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp)
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp) }
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun p hp => ?_
    have h1 : (fun x : V => p.eval ⟪w, x⟫) =ᵐ[ProbabilityTheory.cond volume K] 0 :=
      (MemLp.toLp_eq_toLp_iff (hm p) (MemLp.zero' (ε := ℝ))).1 hp
    have h2 : (fun x : V => p.eval ⟪w, x⟫) =ᵐ[volume.restrict (interior K)] 0 := by
      have h3 : volume.restrict K ≪ ProbabilityTheory.cond volume K :=
        Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hK.measure_lt_top.ne)
      exact ae_restrict_of_ae_restrict_of_subset interior_subset (h3.ae_eq h1)
    have h3 : EqOn (fun x : V => p.eval ⟪w, x⟫) 0 (interior K) :=
      Measure.eqOn_open_of_ae_eq h2 isOpen_interior (hcont p).continuousOn continuousOn_const
    refine p.eq_zero_of_infinite_isRoot (Set.Infinite.mono (s := (fun x : V => ⟪w, x⟫) ''
      interior K) ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact h3 hx
    · obtain ⟨x, hx⟩ := hi
      have h4 : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
        have : Continuous fun s : ℝ => x + s • w := by fun_prop
        simpa using this.tendsto 0
      have h5 : {s : ℝ | x + s • w ∈ interior K} ∈ 𝓝 (0 : ℝ) :=
        h4 (isOpen_interior.mem_nhds hx)
      have h6 : {s : ℝ | x + s • w ∈ interior K}.Infinite := infinite_of_mem_nhds 0 h5
      refine (h6.image (f := fun s : ℝ => ⟪w, x + s • w⟫) ?_).mono ?_
      · intro s _ t _ hst
        simp only [inner_add_right, real_inner_smul_right, add_right_inj] at hst
        exact mul_right_cancel₀ (real_inner_self_pos.2 hw).ne' hst
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨_, hs, rfl⟩
  have h1 : FiniteDimensional ℝ (Polynomial ℝ) := FiniteDimensional.of_injective Φ hinj
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℕ)
    (Module.Finite.finite_basis (Polynomial.basisMonomials ℝ))

/-- The sequential statement of `Contracts` gives a compact inclusion `H¹(K) → L²(K)`. -/
theorem isCompactOperator_incl_of_sobolevCompact (h : Contract.SobolevCompact K) :
    IsCompactOperator (incl K) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (incl K : sobolev K →ₗ[ℝ] L2 K) one_pos).2 ?_
  refine IsSeqCompact.isCompact fun y hy => ?_
  have h1 (n : ℕ) : ∃ u : sobolev K, ‖u‖ ≤ 1 ∧ dist (y n) (incl K u) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1))
      (by positivity)
    exact ⟨u, by simpa using hu, hd⟩
  choose u hu hyu using h1
  have hsq (f : L2 K) : ∫ x, f x ^ 2 ∂Body.vol K = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2 (K := K) .rfl .rfl]
    simp only [sq]
  have hsqV (f : L2V K) : ∫ x, ‖f x‖ ^ 2 ∂Body.vol K = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨φ, g, hφ, hg, hlim⟩ := h (fun n => incl K (u n)) (fun n => grad K (u n))
    (fun n => hasWeakGrad_sobolev (u n)) ⟨1, fun n => by
      rw [hsq, hsqV, ← norm_sq_sobolev]
      exact pow_le_one₀ (norm_nonneg _) (hu n)⟩
  let gL : L2 K := hg.toLp g
  have hgL : gL =ᵐ[Body.vol K] g := hg.coeFn_toLp
  have h2 : Tendsto (fun n => incl K (u (φ n))) atTop (𝓝 gL) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 (n : ℕ) : ∫ x, (incl K (u (φ n)) x - g x) ^ 2 ∂Body.vol K =
        ‖incl K (u (φ n)) - gL‖ ^ 2 := by
      rw [← hsq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (incl K (u (φ n))) gL, hgL] with x h4 h5
      rw [h4, Pi.sub_apply, h5]
    simp only [h3] at hlim
    have h4 := hlim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h4
  have h3 : Tendsto (fun n => y (φ n)) atTop (𝓝 gL) := by
    rw [tendsto_iff_dist_tendsto_zero] at h2 ⊢
    have h4 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h5 := h4.add h2
    rw [add_zero] at h5
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ _ _).trans (add_le_add (hyu (φ n)).le le_rfl)) h5
  exact ⟨gL, isClosed_closure.mem_of_tendsto h3 (.of_forall fun n => hy (φ n)), φ, hφ, h3⟩

end Constants

end ReflectedFiber.Neumann
