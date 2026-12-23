module

public import ReflectedFiber.NeumannKernel.Density

/-!
# Neumann heat kernel: compactness from the continuous kernel

If the reflected semigroup is `Smoothing`, then `heat t`, the resolvents and the inclusion
`H¹(K) → L²(K)` are compact. No Rellich theorem or Poincaré inequality is used. Together with
`smoothing_heat` this reduces `Contract.SobolevCompact K` to `Contract.SmoothDense K`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {T : ℝ → L2 K →L[ℝ] L2 K}

/-- A smoothing semigroup is compact at positive times. -/
theorem isCompactOperator_of_smoothing (hT : L2Semigroup T) (hS : Smoothing T) (hB : IsBody K)
    {t : ℝ} (ht : 0 < t) : IsCompactOperator (T t) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T t : L2 K →ₗ[ℝ] L2 K) one_pos).2 ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨N, hN, hcov⟩ := Metric.totallyBounded_iff.1
    (hB.isCompact.image_of_continuousOn (continuousOn_state hT hS hB ht)).totallyBounded _ hδ
  have : Fintype N := hN.fintype
  let Φ : L2 K →L[ℝ] (N → ℝ) := ContinuousLinearMap.pi fun n => innerSL ℝ (n : L2 K)
  have hΦ : TotallyBounded (Φ '' Metric.closedBall 0 1) :=
    ((Φ.lipschitzWith.isBounded_image Metric.isBounded_closedBall).isCompact_closure.totallyBounded).subset
      subset_closure
  obtain ⟨P, hPs, hP, hPcov⟩ := Metric.finite_approx_of_totallyBounded hΦ _ hδ
  choose! r hr hrP using fun p (hp : p ∈ P) => hPs hp
  refine ⟨(fun p => T t (r p)) '' P, hP.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨p, hp, hfp⟩ := mem_iUnion₂.1 (hPcov ⟨f, hf, rfl⟩)
  refine mem_iUnion₂.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩
  rw [mem_closedBall_zero_iff] at hf
  have h1 : ‖r p‖ ≤ 1 := mem_closedBall_zero_iff.1 (hr p hp)
  have h2 : ‖f - r p‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  rw [Metric.mem_ball, ← hrP p hp, dist_eq_norm, ← map_sub] at hfp
  have h3 : ‖T t (f - r p)‖ ≤ 3 * (ε / 4) := by
    refine norm_le_of_ae_le hB (by positivity) ?_
    filter_upwards [state_ae hS hB ht (f - r p), hB.ae_mem] with x h4 hx
    rw [h4]
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (hcov (mem_image_of_mem _ hx))
    rw [Metric.mem_ball, dist_eq_norm] at hxn
    have h5 : |⟪n, f - r p⟫| ≤ ε / 4 := ((norm_le_pi_norm (Φ (f - r p)) ⟨n, hn⟩).trans hfp.le)
    have h6 : |⟪state T t x - n, f - r p⟫| ≤ ε / 4 * 2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hxn.le h2 (norm_nonneg _) hδ.le)
    rw [inner_sub_left] at h6
    rw [abs_le] at h5 h6 ⊢
    constructor <;> linarith
  change dist (T t f) (T t (r p)) < ε
  rw [dist_eq_norm, ← map_sub]
  linarith

section Form

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] {Q : ClosedForm H D}

/-- Compactness of the semigroup passes to all resolvents. -/
theorem isCompactOperator_res_of_heat (hd : DenseRange Q.ι)
    (h : ∀ t > 0, IsCompactOperator (Q.heat t)) {α : ℝ} (hα : 0 < α) :
    IsCompactOperator (Q.res α) := by
  have h1 : IsCompactOperator (Q.res 1) := by
    have h2 : Tendsto (fun t => Q.heat t ∘L Q.res 1) (𝓝[>] 0) (𝓝 (Q.res 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun t : ℝ => t * 2) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => t * 2 := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
      refine (ClosedForm.norm_heat_res_sub_le hd ht.le g).trans ?_
      have h4 := ClosedForm.norm_res_apply_le one_pos (Q := Q) g
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) ht.le
      linarith
    refine isCompactOperator_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).comp_clm _
  have e : Q.res α = Q.res 1 ∘L (1 + (1 - α) • Q.res α) := by
    ext g
    have h2 := ClosedForm.res_sub_res one_pos hα (Q := Q) g
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, map_add,
      map_smul]
    change Q.res α g = Q.res 1 g + (1 - α) • Q.res 1 (Q.res α g)
    have h3 : (1 - α) • Q.res 1 (Q.res α g) = -((α - 1) • Q.res 1 (Q.res α g)) := by module
    rw [h3, ← h2]
    abel
  rw [e]
  exact h1.comp_clm _

/-- Compact resolvents give a compact inclusion of the form domain. -/
theorem isCompactOperator_ι_of_res (h : ∀ α > 0, IsCompactOperator (Q.res α)) :
    IsCompactOperator Q.ι := by
  have h1 : Tendsto (fun α : ℝ => α • (Q.res α ∘L Q.ι)) atTop (𝓝 Q.ι) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun α : ℝ => √(‖Q.a‖ / (4 * α))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun α : ℝ => ‖Q.a‖ / (4 * α)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      simpa using h3.sqrt
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [eventually_gt_atTop 0] with α hα
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine (ClosedForm.norm_smul_res_sub_le hα v).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    have := Q.a.le_opNorm₂ v v
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans_eq (by ring))
  refine isCompactOperator_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  exact ((h α hα).comp_clm Q.ι).smul α

end Form

variable {C : V →L[ℝ] V}

/-- A closed form on `L²(ν)` with a smoothing semigroup has a compact form domain. -/
theorem isCompactOperator_ι_of_smoothing {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [CompleteSpace D] {Q : ClosedForm (L2 K) D} (hB : IsBody K)
    (hd : DenseRange Q.ι) (hT : L2Semigroup Q.heat) (hS : Smoothing Q.heat) :
    IsCompactOperator Q.ι :=
  isCompactOperator_ι_of_res fun _ hα =>
    isCompactOperator_res_of_heat hd (fun _ ht => isCompactOperator_of_smoothing hT hS hB ht) hα

/-- The inclusion `H¹(K) → L²(K)` is compact once the reflected semigroup is smoothing. -/
theorem isCompactOperator_incl_of_smoothing (hB : IsBody K) (hC : Body.IsPosDef C)
    (hS : Smoothing (reflectedForm K hC.symm hC.pos).heat) : IsCompactOperator (incl K) :=
  isCompactOperator_ι_of_smoothing (Q := reflectedForm K hC.symm hC.pos) hB
    (denseRange_incl hB.convex hB.measurableSet) (l2Semigroup_heat hB hC) hS

/-- `Contract.SobolevCompact` from the compact inclusion. -/
theorem sobolevCompact_of_isCompactOperator (h : IsCompactOperator (incl K)) :
    Contract.SobolevCompact K := by
  intro f G hf ⟨B, hBd⟩
  choose u hu hu' using fun i => exists_sobolev (hf i)
  have h1 (i : ℕ) : ‖u i‖ ≤ √B := by
    refine Real.le_sqrt_of_sq_le ((norm_sq_sobolev K (u i)).trans_le ?_)
    rw [norm_sq_eq_integral _ (hu i), ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae ?_)) (hBd i)
    filter_upwards [hu' i] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  have h2 : IsCompact (closure (incl K '' Metric.closedBall 0 √B)) :=
    h.isCompact_closure_image_closedBall (f := (incl K : sobolev K →ₗ[ℝ] L2 K)) _
  obtain ⟨w, -, φ, hφ, hlim⟩ := h2.tendsto_subseq (x := fun i => incl K (u i)) fun i =>
    subset_closure ⟨u i, by simpa using h1 i, rfl⟩
  refine ⟨φ, w, hφ, Lp.memLp w, ?_⟩
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).pow 2
  rw [zero_pow two_ne_zero] at h3
  refine h3.congr fun i => norm_sq_eq_integral _ ?_
  filter_upwards [Lp.coeFn_sub (incl K (u (φ i))) w, hu (φ i)] with x h4 h5
  change (incl K (u (φ i)) - w) x = _
  rw [h4, Pi.sub_apply, h5]

end ReflectedFiber.NeumannKernel
