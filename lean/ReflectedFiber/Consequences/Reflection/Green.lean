module

public import ReflectedFiber.Consequences.Reflection.Face
public import ReflectedFiber.Neumann
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integration by parts at a smooth face

`integral_inner_of_interior`, `integral_inner_of_face`: `∫ ⟪W, ∇v⟫ = -∫ v div W` for every
`v ∈ H¹(K)`, if the smooth field `W` is supported in the interior, or if it is supported in
`faceNhd K x₀ n` and is tangential on the face. No trace theorem is used.

Nothing in this file refers to a process.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Reflection

open Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### A cutoff in the normal direction -/

theorem exists_bound_deriv_smoothTransition :
    ∃ B, 0 ≤ B ∧ ∀ s, |deriv Real.smoothTransition s| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 0 (by simp)), fun s => ?_⟩
  have hB0 := (norm_nonneg _).trans (hB 0 (by simp))
  rcases lt_or_ge s 0 with hs | hs
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hs] with r hr using Real.smoothTransition.zero_of_nonpos hr.le
    rw [this.deriv_eq]
    simpa
  rcases lt_or_ge 1 s with hs' | hs'
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hs'] with r hr using Real.smoothTransition.one_of_one_le hr.le
    rw [this.deriv_eq]
    simpa
  · exact hB s ⟨hs, hs'⟩

theorem deriv_smoothTransition_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hs] with r hr using Real.smoothTransition.one_of_one_le hr.le
  rw [this.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_neg {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hs] with r hr using Real.smoothTransition.zero_of_nonpos hr.le
  rw [this.deriv_eq, deriv_const]

/-! ### Integration by parts against `H¹(K)` -/

variable [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- A smooth function restricts to `H¹(K)`. -/
theorem hasWeakGrad_of_contDiff (hK : IsCompact K) (hi : (interior K).Nonempty) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) : HasWeakGrad K f (∇ f) where
  memLp := memLp_of_continuousOn hK hi hf.continuous.continuousOn 2
  memLp_grad := by
    have hc := (contDiff_gradient hf).continuous
    exact (memLp_norm_iff hc.aestronglyMeasurable).1
      (memLp_of_continuousOn hK hi hc.norm.continuousOn 2)
  integral_eq φ h1 h2 h3 w := Neumann.weakGrad_of_contDiff (hf.of_le (by simp)) φ ⟨h1, h2, h3⟩ w

theorem hasWeakGrad_one (hK : IsCompact K) (hi : (interior K).Nonempty) :
    HasWeakGrad K (fun _ => 1) (fun _ => 0) := by
  have h := hasWeakGrad_of_contDiff hK hi (contDiff_const (c := (1 : ℝ)))
  have e : ∇ (fun _ : V => (1 : ℝ)) = fun _ => 0 := by
    funext x
    simp [gradient]
  rwa [e] at h

theorem memLp_of_continuous (hK : IsCompact K) (hi : (interior K).Nonempty) {W : V → V}
    (hW : Continuous W) : MemLp W 2 (vol K) :=
  (memLp_norm_iff hW.aestronglyMeasurable).1 (memLp_of_continuousOn hK hi hW.norm.continuousOn 2)

/-- Integration by parts for a field supported in the interior. -/
theorem integral_inner_of_interior (hK : IsCompact K) (hi : (interior K).Nonempty) {W : V → V}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) (hWK : tsupport W ⊆ interior K) {v : V → ℝ}
    {Gv : V → V} (hv : HasWeakGrad K v Gv) :
    ∫ x, ⟪W x, Gv x⟫ ∂vol K = -∫ x, v x * divergence W x ∂vol K := by
  let b := stdOrthonormalBasis ℝ V
  have hφ (i) : ContDiff ℝ ∞ fun x => ⟪b i, W x⟫ := contDiff_const.inner ℝ hW
  have hsub (i) : tsupport (fun x => ⟪b i, W x⟫) ⊆ tsupport W :=
    closure_mono fun x hx h0 => hx (by simp [h0])
  have hφc (i) : HasCompactSupport fun x => ⟪b i, W x⟫ :=
    hWc.of_isClosed_subset (isClosed_tsupport _) (hsub i)
  have key (i) := hv.integral_eq _ (hφ i) (hφc i) ((hsub i).trans hWK) (b i)
  have hd (i x) : fderiv ℝ (fun x => ⟪b i, W x⟫) x (b i) = ⟪b i, fderiv ℝ W x (b i)⟫ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hW.differentiable (by simp) x)]
    simp
  have i1 (i) : Integrable (fun x => ⟪b i, W x⟫ * ⟪Gv x, b i⟫) (vol K) :=
    (memLp_of_continuousOn hK hi (hφ i).continuous.continuousOn 2).integrable_mul
      (hv.memLp_grad.inner_const (b i))
  have i2 (i) : Integrable (fun x => v x * ⟪b i, fderiv ℝ W x (b i)⟫) (vol K) := by
    have : Continuous fun x => ⟪b i, fderiv ℝ W x (b i)⟫ := by
      have := hW.continuous_fderiv (by simp)
      fun_prop
    exact hv.memLp.integrable_mul (memLp_of_continuousOn hK hi this.continuousOn 2)
  calc ∫ x, ⟪W x, Gv x⟫ ∂vol K = ∫ x, ∑ i, ⟪b i, W x⟫ * ⟪Gv x, b i⟫ ∂vol K := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        rw [← b.sum_inner_mul_inner]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, real_inner_comm (Gv x)]
    _ = ∑ i, ∫ x, ⟪b i, W x⟫ * ⟪Gv x, b i⟫ ∂vol K := integral_finsetSum _ fun i _ => i1 i
    _ = ∑ i, -∫ x, v x * ⟪b i, fderiv ℝ W x (b i)⟫ ∂vol K := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero.1 (key i)]
        simp only [hd]
        ring
    _ = _ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i]
        simp only [divergence_eq_sum, Finset.mul_sum, b]

/-- The hyperplane containing a face is a null set. -/
theorem ae_inner_ne_zero {n : V} (hn : ‖n‖ = 1) (x₀ : V) :
    ∀ᵐ x ∂vol K, ⟪n, x - x₀⟫ ≠ 0 := by
  have h0 : volume {x : V | ⟪n, x - x₀⟫ = 0} = 0 := by
    let s : AffineSubspace ℝ V := AffineSubspace.mk' x₀ (LinearMap.ker (innerₛₗ ℝ n))
    have hs : (s : Set V) = {x : V | ⟪n, x - x₀⟫ = 0} := by
      ext x
      simp [s, AffineSubspace.mem_mk']
    rw [← hs]
    refine Measure.addHaar_affineSubspace _ _ fun h => ?_
    have : x₀ + n ∈ s := h ▸ AffineSubspace.mem_top ℝ V _
    rw [← SetLike.mem_coe, hs] at this
    simp [hn] at this
  have h1 : ∀ᵐ x ∂(volume : Measure V), ⟪n, x - x₀⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using h0
  exact (Measure.smul_absolutelyContinuous (μ := volume.restrict K)).ae_le
    (ae_restrict_of_ae h1)

/-- **Integration by parts at a smooth face.** A smooth field which is tangential on the face has no
boundary term against any `v ∈ H¹(K)`. -/
theorem integral_inner_of_face (hK : IsCompact K) (hi : (interior K).Nonempty) {x₀ n : V}
    (hn : ‖n‖ = 1) {W : V → V} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (hWK : tsupport W ⊆ faceNhd K x₀ n) (hWn : ∀ y, ⟪n, y - x₀⟫ = 0 → ⟪n, W y⟫ = 0) {v : V → ℝ}
    {Gv : V → V} (hv : HasWeakGrad K v Gv) :
    ∫ x, ⟪W x, Gv x⟫ ∂vol K = -∫ x, v x * divergence W x ∂vol K := by
  let h : V → ℝ := fun y => ⟪n, y - x₀⟫
  have hh : ContDiff ℝ ∞ h := contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hhd (x w : V) : fderiv ℝ h x w = ⟪n, w⟫ := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) (by fun_prop)]
    simp [fderiv_sub_const]
  let r : ℕ → ℝ := fun k => k + 1
  have hr (k) : 0 < r k := by positivity
  let θ : ℕ → V → ℝ := fun k y => Real.smoothTransition (r k * h y - 1)
  have hθ (k) : ContDiff ℝ ∞ (θ k) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hh).sub contDiff_const)
  have hθd (k) (x w : V) : fderiv ℝ (θ k) x w =
      deriv Real.smoothTransition (r k * h x - 1) * (r k * ⟪n, w⟫) := by
    have h1 : HasFDerivAt (fun y => r k * h y - 1) (r k • fderiv ℝ h x) x :=
      (((hh.differentiable (by simp) x).hasFDerivAt).const_mul (r k)).sub_const 1
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (r k * h x - 1)) (r k * h x - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have h3 := h2.comp_hasFDerivAt x h1
    change HasFDerivAt (θ k) _ x at h3
    rw [h3.fderiv]
    simp [hhd]
  -- the truncated fields are supported in the interior
  have hZ (k) : ContDiff ℝ ∞ fun y => θ k y • W y := (hθ k).smul hW
  have hZs (k) : tsupport (fun y => θ k y • W y) ⊆ interior K := by
    intro y hy
    have h1 : y ∈ tsupport W := tsupport_smul_subset_right _ _ hy
    have h2 : 1 ≤ r k * h y := by
      have hcl : IsClosed {y | 1 ≤ r k * h y} :=
        isClosed_le continuous_const (continuous_const.mul hh.continuous)
      refine closure_minimal (fun z hz => ?_) hcl (tsupport_smul_subset_left _ _ hy)
      by_contra hlt
      exact hz (Real.smoothTransition.zero_of_nonpos (by
        have : r k * h z < 1 := not_le.1 hlt
        linarith))
    have h3 : 0 < h y := by
      by_contra! h0
      nlinarith [hr k]
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_faceNhd K x₀ n).mem_nhds (hWK h1),
      hh.continuous.continuousAt.eventually (lt_mem_nhds h3)] with z hz hz'
    exact (mem_iff_of_mem_faceNhd hz).2 hz'.le
  have key (k) := integral_inner_of_interior hK hi (hZ k) (hWc.smul_left (f := θ k)) (hZs k) hv
  have hdiv (k x) : divergence (fun y => θ k y • W y) x = θ k x * divergence W x +
      deriv Real.smoothTransition (r k * h x - 1) * (r k * ⟪n, W x⟫) := by
    rw [divergence_smul ((hθ k).differentiable (by simp) x) (hW.differentiable (by simp) x), hθd]
  -- bounds
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hWc hW (by simp)
  have hWh (x : V) : |⟪n, W x⟫| ≤ L * |h x| := by
    let p := x - h x • n
    have hp : ⟪n, p - x₀⟫ = 0 := by
      have : p - x₀ = (x - x₀) - h x • n := by simp only [p]; abel
      rw [this, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      simp [h]
    have h1 : ⟪n, W x⟫ = ⟪n, W x - W p⟫ := by rw [inner_sub_right, hWn p hp, sub_zero]
    rw [h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn, one_mul]
    refine (hL.norm_sub_le x p).trans ?_
    have : x - p = h x • n := by simp [p]
    rw [this, norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hterm (k x) (hx : 0 ≤ h x) :
      |deriv Real.smoothTransition (r k * h x - 1) * (r k * ⟪n, W x⟫)| ≤ 2 * L * B := by
    rcases lt_or_ge 1 (r k * h x - 1) with h1 | h1
    · rw [deriv_smoothTransition_of_one_lt h1, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_mul, abs_of_pos (hr k)]
      have h2 := hWh x
      rw [abs_of_nonneg hx] at h2
      have h3 : r k * |⟪n, W x⟫| ≤ 2 * L := by
        calc r k * |⟪n, W x⟫| ≤ r k * (L * h x) := by gcongr
          _ = L * (r k * h x) := by ring
          _ ≤ L * 2 := by gcongr; linarith
          _ = 2 * L := by ring
      calc _ ≤ B * (2 * L) := by gcongr; exact hB _
        _ = _ := by ring
  have hθ1 (k x) : |θ k x| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hlarge {x : V} (hx : 0 < h x) : ∀ᶠ k in atTop, 2 < r k * h x := by
    have : Tendsto (fun k : ℕ => r k * h x) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const hx
    exact this.eventually_gt_atTop 2
  -- on the support of `W` the points of `K` have positive height
  have hae : ∀ᵐ x ∂vol K, x ∈ tsupport W → 0 < h x := by
    filter_upwards [ae_mem_vol hK, ae_inner_ne_zero hn x₀] with x hx hx0 hxW
    exact lt_of_le_of_ne ((mem_iff_of_mem_faceNhd (hWK hxW)).1 hx) (Ne.symm hx0)
  have hdivc := continuous_divergence (hW.of_le (by simp) : ContDiff ℝ 1 W)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdivc.continuousOn
  have lim1 : Tendsto (fun k => ∫ x, ⟪θ k x • W x, Gv x⟫ ∂vol K) atTop
      (𝓝 (∫ x, ⟪W x, Gv x⟫ ∂vol K)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖W x‖ * ‖Gv x‖) (fun k => ?_) ?_
      (fun k => .of_forall fun x => ?_) ?_
    · exact (hZ k).continuous.aestronglyMeasurable.inner hv.memLp_grad.aestronglyMeasurable
    · exact (memLp_of_continuous hK hi hW.continuous).norm.integrable_mul hv.memLp_grad.norm
    · refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 k x)
    · filter_upwards [hae] with x hx
      by_cases hxW : x ∈ tsupport W
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge (hx hxW)] with k hk
        have : θ k x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [this, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hxW]
  have lim2 : Tendsto (fun k => ∫ x, v x * divergence (fun y => θ k y • W y) x ∂vol K) atTop
      (𝓝 (∫ x, v x * divergence W x ∂vol K)) := by
    have := isProbabilityMeasure_vol hK hi
    refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖ * (M + 2 * L * B))
      (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact hv.memLp.aestronglyMeasurable.mul
        (continuous_divergence ((hZ k).of_le (by simp))).aestronglyMeasurable
    · exact (hv.memLp.integrable (by norm_num)).norm.mul_const _
    · filter_upwards [hae, ae_mem_vol hK] with x hx hxK
      rw [norm_mul]
      gcongr
      by_cases hxW : x ∈ tsupport W
      · rw [hdiv]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hterm k x (hx hxW).le))
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 k x)).trans (hM x hxK)
      · rw [divergence_eq_zero fun h' => hxW (tsupport_smul_subset_right _ _ h'), norm_zero]
        have := (norm_nonneg _).trans (hM x hxK)
        positivity
    · filter_upwards [hae] with x hx
      refine Tendsto.const_mul _ ?_
      by_cases hxW : x ∈ tsupport W
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlarge (hx hxW)] with k hk
        have : θ k x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [hdiv, this, deriv_smoothTransition_of_one_lt (by linarith)]
        ring
      · have h0 (k) : divergence (fun y => θ k y • W y) x = 0 :=
          divergence_eq_zero fun h' => hxW (tsupport_smul_subset_right _ _ h')
        simp [h0, divergence_eq_zero hxW]
  exact tendsto_nhds_unique lim1 (by simpa only [key] using lim2.neg)

end ReflectedFiber.Reflection
