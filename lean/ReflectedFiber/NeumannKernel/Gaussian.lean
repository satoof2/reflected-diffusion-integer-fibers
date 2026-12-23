module

public import ReflectedFiber.NeumannKernel.Positivity
public import ReflectedFiber.NeumannKernel.Regularity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# Neumann heat kernel: comparison with the free Gaussian

`gauss s t x y = t ^ (-d/2) exp (-‖s (y - x)‖² / (4 t))` with `s = C^{-1/2}` is the heat kernel of
`div (C ∇)` on the whole space up to a constant. On a convex body it is a subsolution of the
reflected problem, by the radial inequality. Consequences, all with `Contract.SmoothDense K` as a
hypothesis:

* `gauss_le_heat`: `∫ gauss s t x y f y dν(y) ≤ bodyMass s K * T t f x` for `f ≥ 0`.
* `lowerKernel_heat`: this kernel carries a fixed fraction of the mass for `t ≤ 1`.
* `uniformInitial_heat`: `T t g → g` uniformly for `g` continuous on `K`.

The comparison follows `heatGaussian_compare` in BirkhoffMix (`satoof2/sharp-mixing-birkhoff`,
commit 23f9bca3, `lean/BirkhoffMix/Neumann.lean`), here for a general coefficient `C`; the passage
to the initial time uses the approximate identity of mathlib instead.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

local notation "dimV" => (Module.finrank ℝ V : ℝ)

omit [MeasurableSpace V] [BorelSpace V] in
/-- An inverse square root `s` of `C`, characterized by `sᵀ s C = 1`. -/
theorem exists_rootInv (hC : Body.IsPosDef C) :
    ∃ s : V ≃L[ℝ] V, ∀ v w, ⟪s v, s (C w)⟫ = ⟪v, w⟫ := by
  obtain ⟨e, he, -, hsq⟩ := exists_sqrt hC.symm hC.pos
  refine ⟨e.symm, fun v w => ?_⟩
  rw [← hsq, e.symm_apply_apply, ← he, e.apply_symm_apply]

/-! ### The free kernel -/

section Free

variable (s : V ≃L[ℝ] V)

/-- The squared distance in the metric of `C⁻¹`. -/
noncomputable def quad (x y : V) : ℝ := ‖s (y - x)‖ ^ 2

/-- The free heat kernel of `div (C ∇)`, without its constant factor. -/
noncomputable def gauss (t : ℝ) (x y : V) : ℝ :=
  t ^ (-(dimV / 2)) * Real.exp (-quad s x y / (4 * t))

/-- The time derivative of `gauss`. -/
noncomputable def gaussDt (t : ℝ) (x y : V) : ℝ :=
  (-(dimV / (2 * t)) + quad s x y / (4 * t ^ 2)) * gauss s t x y

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem quad_symm (x y : V) : quad s x y = quad s y x := by
  rw [quad, quad, ← norm_neg, ← map_neg, neg_sub]

theorem quad_nonneg (x y : V) : 0 ≤ quad s x y := sq_nonneg _

theorem gauss_symm (t : ℝ) (x y : V) : gauss s t x y = gauss s t y x := by
  rw [gauss, gauss, quad_symm]

theorem gauss_pos {t : ℝ} (ht : 0 < t) (x y : V) : 0 < gauss s t x y := by
  unfold gauss; positivity

theorem gauss_le {t : ℝ} (ht : 0 < t) (x y : V) : gauss s t x y ≤ t ^ (-(dimV / 2)) := by
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (quad_nonneg s x y)) (by positivity)

theorem contDiff_quad (x : V) : ContDiff ℝ 1 (quad s x) :=
  ((s : V →L[ℝ] V).contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ

theorem contDiff_gauss (t : ℝ) (x : V) : ContDiff ℝ 1 (gauss s t x) :=
  contDiff_const.mul ((contDiff_quad s x).neg.div_const _).exp

theorem hasFDerivAt_quad (x y : V) :
    HasFDerivAt (quad s x) ((2 : ℝ) • (innerSL ℝ (s (y - x))).comp (s : V →L[ℝ] V)) y := by
  have h : HasFDerivAt (fun y => s (y - x)) (s : V →L[ℝ] V) y :=
    (s : V →L[ℝ] V).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  refine h.norm_sq.congr_fderiv ?_
  ext v
  simp

theorem fderiv_quad (x y v : V) : fderiv ℝ (quad s x) y v = 2 * ⟪s (y - x), s v⟫ := by
  rw [(hasFDerivAt_quad s x y).fderiv]
  rfl

theorem fderiv_gauss (t : ℝ) (x y v : V) :
    fderiv ℝ (gauss s t x) y v = -(gauss s t x y / (2 * t)) * ⟪s (y - x), s v⟫ := by
  have h := (((hasFDerivAt_quad s x y).neg.mul_const (4 * t)⁻¹).exp.const_mul
    (t ^ (-(dimV / 2)))).fderiv
  have e : (fun y => t ^ (-(dimV / 2)) * Real.exp (-quad s x y * (4 * t)⁻¹)) = gauss s t x := by
    ext y; simp only [gauss, div_eq_mul_inv]
  simp only [Pi.neg_apply] at h
  rw [e] at h
  rw [h, gauss, div_eq_mul_inv (-quad s x y)]
  simp only [_root_.smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
  ring

theorem hasDerivAt_gauss {t : ℝ} (ht : 0 < t) (x y : V) :
    HasDerivAt (fun r => gauss s r x y) (gaussDt s t x y) t := by
  have hp := Real.hasDerivAt_rpow_const (p := -(dimV / 2)) (Or.inl ht.ne')
  have he := ((hasDerivAt_const t (-quad s x y)).div
    ((hasDerivAt_id' t).const_mul 4) (by change 4 * t ≠ 0; positivity)).exp
  refine (hp.mul he).congr_deriv ?_
  simp only [gaussDt, gauss, Real.rpow_sub_one ht.ne', Pi.div_apply]
  field_simp
  ring

theorem continuousOn_gaussDt (x : V) :
    ContinuousOn (fun p : ℝ × V => gaussDt s p.1 x p.2) (Ioi 0 ×ˢ univ) := by
  have h0 (p : ℝ × V) (hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set V)) : p.1 ≠ 0 :=
    (show (0 : ℝ) < p.1 from hp.1).ne'
  have hq : ContinuousOn (fun p : ℝ × V => quad s x p.2) (Ioi 0 ×ˢ univ) :=
    ((contDiff_quad s x).continuous.comp continuous_snd).continuousOn
  have hg : ContinuousOn (fun p : ℝ × V => gauss s p.1 x p.2) (Ioi 0 ×ˢ univ) := by
    unfold gauss
    refine (continuousOn_fst.rpow_const fun p hp => Or.inl (h0 p hp)).mul (ContinuousOn.rexp ?_)
    exact hq.neg.div (by fun_prop) fun p hp => mul_ne_zero (by norm_num) (h0 p hp)
  unfold gaussDt
  refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) hg
  · exact (continuousOn_const.div (by fun_prop)
      fun p hp => mul_ne_zero (by norm_num) (h0 p hp)).neg
  · exact hq.div (by fun_prop) fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (h0 p hp))

theorem continuous_gaussDt (t : ℝ) (x : V) : Continuous (gaussDt s t x) := by
  unfold gaussDt
  exact (continuous_const.add ((contDiff_quad s x).continuous.div_const _)).mul
    (contDiff_gauss s t x).continuous

end Free

/-! ### The free kernel is a subsolution -/

section Subsolution

variable (hB : IsBody K) (s : V ≃L[ℝ] V)

/-- `gauss s t x ·` in `L²(ν)`. -/
noncomputable def IsBody.gaussL2 (t : ℝ) (x : V) : L2 K :=
  hB.toL2 (contDiff_gauss s t x).continuous.continuousOn

theorem gaussL2_ae (t : ℝ) (x : V) : hB.gaussL2 s t x =ᵐ[Body.vol K] gauss s t x := hB.toL2_ae _

include hB in
/-- Differentiation in `L²(ν)` from pointwise differentiation, uniform on the compact set `K`. -/
theorem hasDerivAt_L2 {F G : ℝ → V → ℝ}
    (hG : ContinuousOn (fun p : ℝ × V => G p.1 p.2) (Ioi 0 ×ˢ K))
    (hd : ∀ r > 0, ∀ y, HasDerivAt (fun r => F r y) (G r y) r) {U : ℝ → L2 K}
    (hU : ∀ r > 0, U r =ᵐ[Body.vol K] F r) {t : ℝ} (ht : 0 < t) {v : L2 K}
    (hv : v =ᵐ[Body.vol K] G t) : HasDerivAt U v t := by
  have hI : Icc (t / 2) (t + 1) ⊆ Ioi 0 := fun r hr => (half_pos ht).trans_le hr.1
  have huni := (isCompact_Icc (a := t / 2) (b := t + 1) |>.prod
    hB.isCompact).uniformContinuousOn_of_continuous (hG.mono (prod_mono hI subset_rfl))
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.1 huni c hc
  let D := Icc (t / 2) (t + 1) ∩ Metric.ball t δ
  have hDc : Convex ℝ D := (convex_Icc _ _).inter (convex_ball t δ)
  have hDt : D ∈ 𝓝 t := inter_mem (Icc_mem_nhds (by linarith) (by linarith))
    (Metric.ball_mem_nhds t hδ)
  filter_upwards [hDt] with r hr
  have hr0 : 0 < r := hI hr.1
  refine norm_le_of_ae_le hB (by positivity) ?_
  filter_upwards [hU r hr0, hU t ht, hv, Lp.coeFn_sub (U r - U t) ((r - t) • v),
    Lp.coeFn_sub (U r) (U t), Lp.coeFn_smul (r - t) v, hB.ae_mem] with y h1 h2 h3 h4 h5 h6 hy
  rw [h4, Pi.sub_apply, h5, Pi.sub_apply, h6, Pi.smul_apply, h1, h2, h3, smul_eq_mul]
  have h7 := hDc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => F r y - r * G t y) (f' := fun r => G r y - G t y) (C := c)
    (fun z hz => by
      have := (hd z (hI hz.1) y).sub ((hasDerivAt_id' z).mul_const (G t y))
      rw [one_mul] at this
      exact this.hasDerivWithinAt)
    (fun z hz => by
      have := hdist (z, y) ⟨hz.1, hy⟩ (t, y) ⟨(mem_of_mem_nhds hDt).1, hy⟩
        (by rw [Prod.dist_eq]; exact max_lt hz.2 (by simpa using hδ))
      exact this.le)
    (mem_of_mem_nhds hDt) hr
  rw [Real.norm_eq_abs] at h7
  convert h7 using 2
  ring

theorem hasDerivAt_gaussL2 (x : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => hB.gaussL2 s r x)
      (hB.toL2 (continuous_gaussDt s t x).continuousOn) t :=
  hasDerivAt_L2 hB ((continuousOn_gaussDt s x).mono (prod_mono subset_rfl (subset_univ _)))
    (fun _ hr y => hasDerivAt_gauss s hr x y) (fun r _ => gaussL2_ae hB s r x) ht (hB.toL2_ae _)

variable {s} (hC : Body.IsPosDef C) (hs : ∀ v w, ⟪s v, s (C w)⟫ = ⟪v, w⟫)

include hs in
/-- The free kernel is a subsolution against nonnegative functions of `H¹(K)`. -/
theorem gauss_subsolution {x : V} (hx : x ∈ K) {t : ℝ} (ht : 0 < t) {u : sobolev K}
    (hu : u ∈ closure hB.posCone) :
    ⟪incl K u, hB.toL2 (continuous_gaussDt s t x).continuousOn⟫ +
      (reflectedForm K hC.symm hC.pos).a u (hB.smooth (contDiff_gauss s t x)) ≤ 0 := by
  have hg := contDiff_gauss s t x
  have hcc : Continuous fun y => gauss s t x y • (y - x) :=
    hg.continuous.smul (continuous_id.sub continuous_const)
  have hc := (hB.memLp_of_continuous hcc).coeFn_toLp
  have h1 := form_smooth_eq hB hC u (κ := -(1 / (2 * t))) hg (φ := gauss s t x) (x := x)
    (fun y v => by rw [fderiv_gauss, hs]; ring) hc
  have h2 := radial_nonneg hB hx hu hg (fun y => (gauss_pos s ht x y).le)
    (b := -(2 * t) • hB.toL2 (continuous_gaussDt s t x).continuousOn) (by
      filter_upwards [Lp.coeFn_smul (-(2 * t)) (hB.toL2 (continuous_gaussDt s t x).continuousOn),
        hB.toL2_ae (continuous_gaussDt s t x).continuousOn] with y h3 h4
      rw [h3, Pi.smul_apply, h4, inner_gradient, fderiv_gauss, real_inner_self_eq_norm_sq,
        smul_eq_mul, gaussDt, quad]
      field_simp
      ring) hc
  rw [real_inner_smul_right] at h2
  rw [h1]
  have h3 : 0 < 1 / (2 * t) := by positivity
  have h4 := mul_nonneg h3.le h2
  have h5 : 1 / (2 * t) * (2 * t) = 1 := by field_simp
  linear_combination h4 - ⟪incl K u, hB.toL2 (continuous_gaussDt s t x).continuousOn⟫ * h5

include hs in
/-- Pairing a nonnegative orbit with the backward free kernel is nondecreasing. -/
theorem gauss_compare (hd : Contract.SmoothDense K) {x : V} (hx : x ∈ K) {t ε : ℝ} (ht : 0 ≤ t)
    (hε : 0 < ε) {f : L2 K} (hf : 0 ≤ f) :
    ⟪f, hB.gaussL2 s (t + ε) x⟫ ≤
      ⟪(reflectedForm K hC.symm hC.pos).heat t f, hB.gaussL2 s ε x⟫ := by
  have hT := symmetricMarkov_heat hB hC hd
  set T := (reflectedForm K hC.symm hC.pos).heat with hTdef
  let F : ℝ → ℝ := fun r => ⟪T r f, hB.gaussL2 s (t + ε - r) x⟫
  have hpos (r : ℝ) (hr : r ≤ t) : 0 < t + ε - r := by linarith
  have hγ (r : ℝ) (hr : r ≤ t) := (hasDerivAt_gaussL2 hB s x (hpos r hr)).comp_const_sub (t + ε) r
  have hF : ContinuousOn F (Icc 0 t) := by
    refine ContinuousOn.inner (𝕜 := ℝ) ((hT.continuousOn f).mono fun r hr => hr.1) ?_
    exact fun r hr => (hγ r hr.2).continuousAt.continuousWithinAt
  have hder (r : ℝ) (hr : r ∈ interior (Icc 0 t)) : ∃ l, HasDerivAt F l r ∧ 0 ≤ l := by
    rw [interior_Icc] at hr
    obtain ⟨v, z, hv, h1, h2, h3⟩ := exists_orbit hB hC hd hr.1 f
    refine ⟨_, h1.inner ℝ (hγ r hr.2.le), ?_⟩
    have h4 := gauss_subsolution hB hC hs hx (hpos r hr.2.le) (h3 hf)
    have h5 := h2 (hB.smooth (contDiff_gauss s (t + ε - r) x))
    rw [hB.incl_smooth] at h5
    rw [← hv, inner_neg_right]
    change 0 ≤ -⟪incl K v, _⟫ + ⟪incl K v - z, hB.toL2 _⟫
    rw [h5]
    linarith
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hF
    (fun r hr => (hder r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr => by
      obtain ⟨l, hl, hn⟩ := hder r hr
      rwa [hl.deriv])
  have h := hm (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only [F, sub_zero, add_sub_cancel_left] at h
  rwa [show T 0 f = f by rw [hT.zero]; rfl] at h

end Subsolution

/-! ### Mass and the approximate identity -/

section Mass

variable (s : V ≃L[ℝ] V)

/-- The profile of the free kernel. -/
noncomputable def profile (z : V) : ℝ := Real.exp (-‖s z‖ ^ 2 / 4)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem profile_le : ∃ b > 0, ∀ z, profile s z ≤ Real.exp (-b * ‖z‖ ^ 2) := by
  let A := ‖(s.symm : V →L[ℝ] V)‖ + 1
  have hA : 0 < A := by positivity
  refine ⟨1 / (4 * A ^ 2), by positivity, fun z => Real.exp_le_exp.2 ?_⟩
  have h1 : ‖z‖ ≤ A * ‖s z‖ := by
    have := (s.symm : V →L[ℝ] V).le_opNorm (s z)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    exact this.trans (by gcongr; simp [A])
  have h2 : ‖z‖ ^ 2 ≤ A ^ 2 * ‖s z‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : 1 / (4 * A ^ 2) * ‖z‖ ^ 2 ≤ ‖s z‖ ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_profile : Continuous (profile s) := by
  unfold profile
  have := s.continuous
  fun_prop

theorem integrable_profile : Integrable (profile s) := by
  obtain ⟨b, hb, h⟩ := profile_le s
  have hi : Integrable fun z : V => Real.exp (-b * ‖z‖ ^ 2) := by
    by_contra hne
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V) hb
    rw [integral_undef hne] at h1
    have : 0 < (Real.pi / b) ^ (dimV / 2) := by positivity
    exact this.ne h1
  refine hi.mono' (continuous_profile s).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ profile s z from Real.exp_nonneg _)]
  exact h z

theorem integral_profile_pos : 0 < ∫ z, profile s z := integral_exp_pos (integrable_profile s)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_profile :
    Tendsto (fun z : V => ‖z‖ ^ Module.finrank ℝ V * profile s z) (Bornology.cobounded V)
      (𝓝 0) := by
  obtain ⟨b, hb, h⟩ := profile_le s
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Module.finrank ℝ V)).comp
    (tendsto_norm_cobounded_atTop (E := V))
  refine squeeze_zero' (.of_forall fun z => by unfold profile; positivity) ?_ h1
  filter_upwards [(tendsto_norm_cobounded_atTop (E := V)).eventually_ge_atTop (1 / b)] with z hz
  refine mul_le_mul_of_nonneg_left ((h z).trans (Real.exp_le_exp.2 ?_)) (by positivity)
  rw [div_le_iff₀ hb] at hz
  nlinarith [norm_nonneg z]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gauss_eq {t : ℝ} (ht : 0 < t) (x y : V) :
    gauss s t x y = (√t)⁻¹ ^ Module.finrank ℝ V * profile s ((√t)⁻¹ • (y - x)) := by
  have h1 : (√t)⁻¹ ^ Module.finrank ℝ V = t ^ (-(dimV / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [h1, gauss, profile, quad, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt ht.le]
  congr 2
  field_simp

theorem integral_gauss {t : ℝ} (ht : 0 < t) (x : V) :
    ∫ y, gauss s t x y = ∫ z, profile s z := by
  have hc : 0 < (√t)⁻¹ := by positivity
  simp_rw [gauss_eq s ht]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => profile s ((√t)⁻¹ • z)) x,
    Measure.integral_comp_smul, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem integral_vol (K : Set V) (f : V → ℝ) :
    ∫ x, f x ∂Body.vol K = (volume K).toReal⁻¹ * ∫ x in K, f x := by
  rw [Body.vol, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

/-- The mass of the free kernel in units of the normalized volume of `K`. -/
noncomputable def bodyMass (K : Set V) : ℝ := (volume K).toReal⁻¹ * ∫ z, profile s z

variable (hB : IsBody K)

theorem IsBody.volume_pos (hB : IsBody K) : 0 < (volume K).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hB.nonempty_interior).ne'
    hB.isCompact.measure_lt_top.ne

include hB in
theorem bodyMass_pos : 0 < bodyMass s K :=
  mul_pos (inv_pos.2 hB.volume_pos) (integral_profile_pos s)

theorem integral_gauss_vol_le {t : ℝ} (ht : 0 < t) (x : V) :
    ∫ y, gauss s t x y ∂Body.vol K ≤ bodyMass s K := by
  have hi : Integrable (gauss s t x) := by
    by_contra h
    have := integral_gauss s ht x
    rw [integral_undef h] at this
    exact (integral_profile_pos s).ne this
  rw [integral_vol, bodyMass, ← integral_gauss s ht x]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (.of_forall fun y => (gauss_pos s ht x y).le)) (by positivity)

theorem inner_gaussL2 (t : ℝ) (x : V) {f : L2 K} {f' : V → ℝ} (hf : f =ᵐ[Body.vol K] f') :
    ⟪hB.gaussL2 s t x, f⟫ = ∫ y, gauss s t x y * f' y ∂Body.vol K :=
  inner_L2 (gaussL2_ae hB s t x) hf

include hB in
theorem integrable_gauss_mul (t : ℝ) (x : V) (f : L2 K) :
    Integrable (fun y => gauss s t x y * f y) (Body.vol K) :=
  (hB.memLp (contDiff_gauss s t x).continuous.continuousOn).integrable_mul (Lp.memLp f)

theorem norm_gaussL2_le {t : ℝ} (ht : 0 < t) (x : V) :
    ‖hB.gaussL2 s t x‖ ≤ t ^ (-(dimV / 2)) := by
  refine norm_le_of_ae_le hB (by positivity) ?_
  filter_upwards [gaussL2_ae hB s t x] with y hy
  rw [hy, abs_of_pos (gauss_pos s ht x y)]
  exact gauss_le s ht x y

theorem continuous_inner_gaussL2 {t : ℝ} (ht : 0 < t) (f : L2 K) :
    Continuous fun x => ⟪hB.gaussL2 s t x, f⟫ := by
  have := hB.isProbabilityMeasure
  simp_rw [inner_gaussL2 s hB t _ (f := f) .rfl]
  refine continuous_of_dominated (F := fun x y => gauss s t x y * f y)
    (bound := fun y => t ^ (-(dimV / 2)) * ‖f y‖)
    (fun x => (integrable_gauss_mul s hB t x f).aestronglyMeasurable) (fun x => ?_)
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul _) ?_
  · refine .of_forall fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (gauss_pos s ht x y).le]
    exact mul_le_mul_of_nonneg_right (gauss_le s ht x y) (norm_nonneg _)
  · refine .of_forall fun y => ?_
    simp_rw [gauss_symm s t _ y]
    exact (contDiff_gauss s t y).continuous.mul continuous_const

/-- The operator with the free kernel is symmetric. -/
theorem inner_gauss_swap {t : ℝ} (ht : 0 < t) (f g : L2 K) :
    ⟪g, hB.toL2 (continuous_inner_gaussL2 s hB ht f).continuousOn⟫ =
      ⟪f, hB.toL2 (continuous_inner_gaussL2 s hB ht g).continuousOn⟫ := by
  have := hB.isProbabilityMeasure
  have h1 (f g : L2 K) : ⟪g, hB.toL2 (continuous_inner_gaussL2 s hB ht f).continuousOn⟫ =
      ∫ x, ∫ y, gauss s t x y * (g x * f y) ∂Body.vol K ∂Body.vol K := by
    rw [inner_L2 .rfl (hB.toL2_ae _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change g x * ⟪hB.gaussL2 s t x, f⟫ = _
    rw [inner_gaussL2 s hB t x .rfl, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    change g x * (gauss s t x y * f y) = gauss s t x y * (g x * f y)
    ring
  have hi : Integrable (fun p : V × V => g p.1 * f p.2) ((Body.vol K).prod (Body.vol K)) :=
    ((Lp.memLp g).integrable (by norm_num)).mul_prod ((Lp.memLp f).integrable (by norm_num))
  have hc : Continuous (Function.uncurry (gauss s t)) := by
    have := s.continuous
    unfold Function.uncurry gauss quad
    fun_prop
  have hij := hi.bdd_mul (c := t ^ (-(dimV / 2))) hc.aestronglyMeasurable
    (.of_forall fun p => by
      rw [Function.uncurry, Real.norm_of_nonneg (gauss_pos s ht p.1 p.2).le]
      exact gauss_le s ht p.1 p.2)
  rw [h1, h1, integral_integral_swap (f := fun x y => gauss s t x y * (g x * f y)) hij]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  change gauss s t x y * (g x * f y) = gauss s t y x * (f y * g x)
  rw [gauss_symm s t x y]
  ring

/-- The free kernel is an approximate identity at interior points. -/
theorem tendsto_gauss_interior {g : V → ℝ} (hg : Continuous g) {y : V} (hy : y ∈ interior K) :
    Tendsto (fun ε => ⟪hB.gaussL2 s ε y, hB.toL2 hg.continuousOn⟫) (𝓝[>] 0)
      (𝓝 (bodyMass s K * g y)) := by
  set J := ∫ z, profile s z with hJ
  have hJ0 : 0 < J := integral_profile_pos s
  have hv := hB.volume_pos
  let φ : V → ℝ := fun z => J⁻¹ * profile s z
  have h1 : Integrable (K.indicator g) :=
    (hg.continuousOn.integrableOn_compact hB.isCompact).integrable_indicator hB.measurableSet
  have h2 : ContinuousAt (K.indicator g) y := by
    refine hg.continuousAt.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    rw [indicator_of_mem (interior_subset hz)]
  have h3 := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure V)) (φ := φ)
    (fun z => mul_nonneg (inv_nonneg.2 hJ0.le) (Real.exp_nonneg _))
    (by rw [integral_const_mul, inv_mul_cancel₀ hJ0.ne'])
    (by
      have := (tendsto_profile s).const_mul J⁻¹
      rw [mul_zero] at this
      exact this.congr fun z => by simp only [φ]; ring) h1 h2
  have h4 : Tendsto (fun ε : ℝ => (√ε)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [Real.sqrt_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with ε hε using Real.sqrt_pos.2 hε
  have h5 := (h3.comp h4).const_mul (bodyMass s K)
  rw [indicator_of_mem (interior_subset hy)] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [inner_gaussL2 s hB ε y (hB.toL2_ae _), integral_vol, ← integral_indicator hB.measurableSet,
    bodyMass, mul_assoc]
  congr 1
  simp only [Function.comp]
  rw [← hJ, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change J * (((√ε)⁻¹ ^ Module.finrank ℝ V * (J⁻¹ * profile s ((√ε)⁻¹ • (y - x)))) •
    K.indicator g x) = K.indicator (fun x => gauss s ε y x * g x) x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem hx, gauss_symm, gauss_eq s hε, smul_eq_mul]
    field_simp
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero, mul_zero]

/-- The free kernel is an approximate identity in `L²(ν)` on continuous functions. -/
theorem tendsto_gauss_L2 {g : V → ℝ} (hg : Continuous g) :
    Tendsto (fun ε => hB.toL2 (f := fun y => if 0 < ε then
        ⟪hB.gaussL2 s ε y, hB.toL2 hg.continuousOn⟫ else 0) (by
          split_ifs with h
          · exact (continuous_inner_gaussL2 s hB h _).continuousOn
          · exact continuousOn_const)) (𝓝[>] 0)
      (𝓝 (bodyMass s K • hB.toL2 hg.continuousOn)) := by
  have := hB.isProbabilityMeasure
  have hM := bodyMass_pos s hB
  obtain ⟨B, hBd⟩ := hB.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hB0 : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hB.nonempty_interior
    exact (norm_nonneg _).trans (hBd x (interior_subset hx))
  have hbd (ε : ℝ) (hε : 0 < ε) (y : V) :
      |⟪hB.gaussL2 s ε y, hB.toL2 hg.continuousOn⟫| ≤ bodyMass s K * B := by
    rw [inner_gaussL2 s hB ε y (hB.toL2_ae _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun x => gauss s ε y x * B)
      (((hB.memLp (contDiff_gauss s ε y).continuous.continuousOn).integrable
        (by norm_num)).mul_const B) ?_).trans ?_
    · filter_upwards [hB.ae_mem] with x hx
      rw [norm_mul, Real.norm_of_nonneg (gauss_pos s hε y x).le]
      exact mul_le_mul_of_nonneg_left (hBd x hx) (gauss_pos s hε y x).le
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_gauss_vol_le s hε y) hB0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have key : Tendsto (fun ε => ∫ y, (⟪hB.gaussL2 s ε y, hB.toL2 hg.continuousOn⟫ -
      bodyMass s K * g y) ^ 2 ∂Body.vol K) (𝓝[>] 0) (𝓝 (∫ _, 0 ∂Body.vol K)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => (bodyMass s K * B + bodyMass s K * B) ^ 2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (((continuous_inner_gaussL2 s hB hε _).sub
        (continuous_const.mul hg)).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hB.ae_mem] with y hy
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) 2
      · exact hbd ε hε y
      · rw [norm_mul, Real.norm_of_nonneg hM.le]
        exact mul_le_mul_of_nonneg_left (hBd y hy) hM.le
    · filter_upwards [ae_mem_interior K hB.convex hB.measurableSet] with y hy
      have := ((tendsto_gauss_interior s hB hg hy).sub_const (bodyMass s K * g y)).pow 2
      rwa [sub_self, zero_pow two_ne_zero] at this
  rw [integral_zero] at key
  have h6 := key.sqrt
  rw [Real.sqrt_zero] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  rw [← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  refine (norm_sq_eq_integral _ ?_).symm
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hB.toL2_ae (f := fun y => if 0 < ε then
      ⟪hB.gaussL2 s ε y, hB.toL2 hg.continuousOn⟫ else 0) (by
        simp only [hε', ite_true]
        exact (continuous_inner_gaussL2 s hB hε' _).continuousOn),
    Lp.coeFn_smul (bodyMass s K) (hB.toL2 hg.continuousOn), hB.toL2_ae hg.continuousOn]
    with y h7 h8 h9
  exact congrArg₂ (· - ·) (h7.trans (ite_eq_left hε')) (h8.trans (congrArg (bodyMass s K * ·) h9))

end Mass

/-! ### The lower bound -/

section Lower

variable (hB : IsBody K) (hC : Body.IsPosDef C) {s : V ≃L[ℝ] V}
  (hs : ∀ v w, ⟪s v, s (C w)⟫ = ⟪v, w⟫) (hd : Contract.SmoothDense K)

include hs hd in
/-- **Gaussian lower bound** for the reflected semigroup, at all positive times. -/
theorem gauss_le_heat {t : ℝ} (ht : 0 < t) {f : L2 K} (hf : 0 ≤ f) :
    ∀ᵐ x ∂Body.vol K, ⟪hB.gaussL2 s t x, f⟫ ≤
      bodyMass s K * (reflectedForm K hC.symm hC.pos).heat t f x := by
  have hT := symmetricMarkov_heat hB hC hd
  set T := (reflectedForm K hC.symm hC.pos).heat with hTdef
  have key : hB.toL2 (continuous_inner_gaussL2 s hB ht f).continuousOn ≤
      bodyMass s K • T t f := by
    refine hB.le_of_continuous_test fun g hg hpos => ?_
    have hg0 : 0 ≤ hB.toL2 hg.continuousOn :=
      (Lp.coeFn_nonneg _).1 ((hB.toL2_ae hg.continuousOn).mono fun x hx => by
        rw [hx]; exact hpos x)
    have h1 : Tendsto (fun ε => T (t - ε) f) (𝓝[>] 0) (𝓝 (T t f)) := by
      have h2 := (hT.continuousOn f).continuousAt (Ici_mem_nhds ht)
      have h3 : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] 0) (𝓝 t) := by
        have : Continuous fun ε : ℝ => t - ε := by fun_prop
        simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact h2.tendsto.comp h3
    have h4 := h1.inner (𝕜 := ℝ) (tendsto_gauss_L2 s hB hg)
    rw [real_inner_smul_right, real_inner_comm, ← real_inner_smul_right] at h4
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with ε hε hεt
    have hε' : 0 < ε := hε
    have h5 : 0 ≤ t - ε := sub_nonneg.2 (le_of_lt hεt)
    have h6 : hB.toL2 (continuous_inner_gaussL2 s hB ht f).continuousOn ≤
        hB.toL2 (continuous_inner_gaussL2 s hB hε' (T (t - ε) f)).continuousOn := by
      rw [← Lp.coeFn_le]
      filter_upwards [hB.toL2_ae (continuous_inner_gaussL2 s hB ht f).continuousOn,
        hB.toL2_ae (continuous_inner_gaussL2 s hB hε' (T (t - ε) f)).continuousOn, hB.ae_mem]
        with x h7 h8 hx
      have h9 := gauss_compare hB hC hs hd hx h5 hε' hf
      rw [sub_add_cancel] at h9
      rw [h7, h8, real_inner_comm, real_inner_comm (T (t - ε) f)]
      exact h9
    refine (inner_mono_right hg0 h6).trans_eq ?_
    rw [inner_gauss_swap s hB hε']
    congr 1
    refine Lp.ext ((hB.toL2_ae _).trans (EventuallyEq.trans ?_ (hB.toL2_ae _).symm))
    exact .of_forall fun y => by simp only [hε', ite_true]
  rw [← Lp.coeFn_le] at key
  filter_upwards [key, hB.toL2_ae (continuous_inner_gaussL2 s hB ht f).continuousOn,
    Lp.coeFn_smul (bodyMass s K) (T t f)] with x h1 h2 h3
  rwa [h2, h3, Pi.smul_apply, smul_eq_mul] at h1

include hB in
/-- For times up to one a fixed amount of the free kernel stays in `K`, uniformly up to the
boundary. -/
theorem exists_gauss_mass (s : V ≃L[ℝ] V) : ∃ m > 0, ∀ t, 0 < t → t ≤ 1 → ∀ x ∈ K,
    m ≤ ∫ y, gauss s t x y ∂Body.vol K := by
  have := hB.isProbabilityMeasure
  have hc : Continuous (Function.uncurry (gauss s 1)) := by
    have := s.continuous
    unfold Function.uncurry gauss quad
    fun_prop
  obtain ⟨z, hz⟩ := hB.nonempty_interior
  have hz := interior_subset hz
  obtain ⟨p, -, hmin⟩ := (hB.isCompact.prod hB.isCompact).exists_isMinOn ⟨(z, z), hz, hz⟩
    hc.continuousOn
  refine ⟨gauss s 1 p.1 p.2, gauss_pos s one_pos _ _, fun t ht ht1 x hx => ?_⟩
  have h1 : gauss s 1 p.1 p.2 ≤ ∫ y, gauss s 1 x y ∂Body.vol K := by
    have := integral_mono_ae (μ := Body.vol K) (integrable_const (gauss s 1 p.1 p.2))
      ((hB.memLp (contDiff_gauss s 1 x).continuous.continuousOn).integrable (by norm_num))
      (hB.ae_mem.mono fun y hy => isMinOn_iff.1 hmin (x, y) ⟨hx, hy⟩)
    simpa using this
  have h2 := dilation_integral_le hB hx (Real.sqrt_nonneg t) (Real.sqrt_le_one.2 ht1)
    (contDiff_gauss s t x).continuous (fun y => (gauss_pos s ht x y).le)
  refine h1.trans (le_of_eq_of_le ?_ h2)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h3 : 0 < √t := Real.sqrt_pos.2 ht
  change gauss s 1 x y = √t ^ Module.finrank ℝ V * gauss s t x (√t • (y - x) + x)
  rw [gauss_eq s ht, gauss_eq s one_pos, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h3.ne',
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h3.ne']
  simp

include hs hd in
/-- The free kernel is a `LowerKernel` for the reflected semigroup. -/
theorem lowerKernel_heat : ∃ m, LowerKernel (reflectedForm K hC.symm hC.pos).heat
    (fun t x => (bodyMass s K)⁻¹ • hB.gaussL2 s t x) (dimV / 2) (bodyMass s K)⁻¹ m := by
  have hM := bodyMass_pos s hB
  obtain ⟨m, hm, h⟩ := exists_gauss_mass hB s
  refine ⟨min ((bodyMass s K)⁻¹ * m) (1 / 2), ?_⟩
  exact
    { pos := lt_min (by positivity) (by norm_num)
      lt_one := (min_le_right _ _).trans_lt (by norm_num)
      continuousOn := fun t ht _ f => by
        simp_rw [real_inner_smul_left]
        exact (continuous_const.mul (continuous_inner_gaussL2 s hB ht f)).continuousOn
      norm_le := fun t ht _ x _ => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_gaussL2_le s hB ht x) (by positivity)
      mass := fun t ht ht1 x hx => by
        refine (min_le_left _ _).trans ?_
        rw [real_inner_smul_left, inner_gaussL2 s hB t x unit_ae]
        simp only [mul_one]
        exact mul_le_mul_of_nonneg_left (h t ht ht1 x hx) (by positivity)
      le := fun t ht _ f hf => by
        filter_upwards [gauss_le_heat hB hC hs hd ht hf] with x hx
        rw [real_inner_smul_left, inv_mul_le_iff₀ hM]
        exact hx }

/-! ### Second moments and the initial condition -/

include hs hd in
/-- The second moment grows at most linearly, also from points of the boundary. -/
theorem heat_quad_le {x : V} (hx : x ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    (reflectedForm K hC.symm hC.pos).heat t (hB.toL2 (contDiff_quad s x).continuous.continuousOn) ≤
      hB.toL2 (contDiff_quad s x).continuous.continuousOn + (2 * dimV * t) • unit K := by
  have hT := symmetricMarkov_heat hB hC hd
  set T := (reflectedForm K hC.symm hC.pos).heat with hTdef
  set q := hB.toL2 (contDiff_quad s x).continuous.continuousOn with hq
  refine le_of_test fun f hf => ?_
  let F : ℝ → ℝ := fun r => ⟪T r f, q⟫
  have hF : ContinuousOn F (Icc 0 t) :=
    ContinuousOn.inner (𝕜 := ℝ) ((hT.continuousOn f).mono fun r hr => hr.1) continuousOn_const
  have hder (r : ℝ) (hr : r ∈ interior (Icc 0 t)) :
      ∃ l, HasDerivAt F l r ∧ l ≤ 2 * dimV * ⟪f, unit K⟫ := by
    rw [interior_Icc] at hr
    obtain ⟨v, z, hv, h1, h2, h3⟩ := exists_orbit hB hC hd hr.1 f
    refine ⟨_, h1.inner ℝ (hasDerivAt_const r q), ?_⟩
    have hcc : Continuous fun y => (1 : ℝ) • (y - x) := by fun_prop
    have hc := (hB.memLp_of_continuous hcc).coeFn_toLp
    have h4 := form_smooth_eq hB hC v (κ := 2) (contDiff_quad s x) (φ := fun _ => 1) (x := x)
      (fun y w => by rw [fderiv_quad, hs, one_mul]) hc
    have h5 := radial_nonneg hB hx (h3 hf) (φ := fun _ => 1) contDiff_const (fun _ => zero_le_one)
      (b := dimV • unit K) (by
        filter_upwards [smul_unit_ae (K := K) dimV] with y hy
        rw [hy, inner_gradient]
        simp) hc
    have h6 := h2 (hB.smooth (contDiff_quad s x))
    rw [hB.incl_smooth] at h6
    have h7 : ⟪incl K v, unit K⟫ = ⟪f, unit K⟫ := by
      rw [hv, hT.symm hr.1.le, hT.unit hr.1.le]
    rw [real_inner_smul_right, h7] at h5
    rw [inner_zero_right, zero_add, hq, h6, h4]
    linarith
  have h := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hF
    (fun r hr => (hder r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr => by
      obtain ⟨l, hl, hn⟩ := hder r hr
      rwa [hl.deriv]) 0 (left_mem_Icc.2 ht) t (right_mem_Icc.2 ht) ht
  simp only [F, sub_zero, hT.zero] at h
  rw [← hT.symm ht, inner_add_right, real_inner_smul_right]
  change ⟪T t f, q⟫ - ⟪f, q⟫ ≤ _ at h
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
include hB in
/-- A quadratic modulus of continuity. -/
theorem exists_quad_modulus (s : V ≃L[ℝ] V) {g : V → ℝ} (hg : ContinuousOn g K) {ε : ℝ}
    (hε : 0 < ε) : ∃ A, 0 ≤ A ∧ ∀ x ∈ K, ∀ y ∈ K, |g y - g x| ≤ ε + A * quad s x y := by
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    (hB.isCompact.uniformContinuousOn_of_continuous hg) ε hε
  obtain ⟨M, hM⟩ := hB.isCompact.exists_bound_of_continuousOn hg
  set N := ‖(s.symm : V →L[ℝ] V)‖ with hN
  refine ⟨2 * |M| * (N / δ) ^ 2, by positivity, fun x hx y hy => ?_⟩
  by_cases h : dist y x < δ
  · rw [← Real.dist_eq]
    exact (h1 y hy x hx h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (quad_nonneg s x y)))
  have h2 : δ ≤ N * ‖s (y - x)‖ := by
    have := (s.symm : V →L[ℝ] V).le_opNorm (s (y - x))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    exact (not_lt.1 h).trans ((dist_eq_norm y x).le.trans this)
  have h3 : 1 ≤ (N / δ) ^ 2 * quad s x y := by
    rw [quad, ← mul_pow, div_mul_eq_mul_div]
    exact one_le_pow₀ ((one_le_div hδ).2 h2)
  have h4 : |g y - g x| ≤ 2 * |M| := by
    rw [← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ((add_le_add (hM y hy) (hM x hx)).trans ?_)
    linarith [le_abs_self M]
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * |M| by positivity)
  linarith

include hB in
/-- A countable dense set of centers gives a common null set. -/
theorem ae_all_centers {F : V → V → ℝ} (hc : ∀ y, ContinuousOn (F y) K)
    (h : ∀ x ∈ K, ∀ᵐ y ∂Body.vol K, F y x ≤ 0) : ∀ᵐ y ∂Body.vol K, ∀ x ∈ K, F y x ≤ 0 := by
  have : Nonempty K := (hB.nonempty_interior.mono interior_subset).to_subtype
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq K
  filter_upwards [ae_all_iff.2 fun n => h (u n) (u n).2] with y hy x hx
  exact hu.induction_on (p := fun z : K => F y z ≤ 0) ⟨x, hx⟩
    (isClosed_le (continuousOn_iff_continuous_domRestrict.1 (hc y)) continuous_const) hy

include hs hd in
/-- **Uniform convergence to continuous initial values.** -/
theorem uniformInitial_heat : UniformInitial hB (reflectedForm K hC.symm hC.pos).heat := by
  intro g hg ε hε
  have hT := symmetricMarkov_heat hB hC hd
  set T := (reflectedForm K hC.symm hC.pos).heat with hTdef
  obtain ⟨A, hA, hm⟩ := exists_quad_modulus hB s hg (half_pos hε)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ε / 2 + A * (2 * dimV * t) < ε := by
    have h : Continuous fun t : ℝ => ε / 2 + A * (2 * dimV * t) := by fun_prop
    refine ((h.tendsto 0).eventually (gt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    simpa using half_lt_self hε
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  let F : V → V → ℝ := fun y x =>
    |T t (hB.toL2 hg) y - g x| - (ε / 2 + A * (quad s x y + 2 * dimV * t))
  have hF (y : V) : ContinuousOn (F y) K := by
    have h1 : Continuous fun x => quad s x y := by
      simp_rw [quad_symm s _ y]
      exact (contDiff_quad s y).continuous
    exact ((continuousOn_const.sub hg).abs).sub
      (continuous_const.add (continuous_const.mul (h1.add continuous_const))).continuousOn
  have h (x : V) (hx : x ∈ K) : ∀ᵐ y ∂Body.vol K, F y x ≤ 0 := by
    set q := hB.toL2 (contDiff_quad s x).continuous.continuousOn with hq
    have h1 : |hB.toL2 hg - g x • unit K| ≤ (ε / 2) • unit K + A • q := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_abs (hB.toL2 hg - g x • unit K),
        Lp.coeFn_sub (hB.toL2 hg) (g x • unit K), smul_unit_ae (K := K) (g x), hB.toL2_ae hg,
        Lp.coeFn_add ((ε / 2) • unit K) (A • q), smul_unit_ae (K := K) (ε / 2), Lp.coeFn_smul A q,
        hB.toL2_ae (contDiff_quad s x).continuous.continuousOn, hB.ae_mem]
        with y a1 a2 a3 a4 a5 a6 a7 a8 hy
      rw [a1, a2, Pi.sub_apply, a3, a4, a5, Pi.add_apply, a6, a7, Pi.smul_apply, hq, a8,
        smul_eq_mul]
      exact hm x hx y hy
    have h2 := hT.abs_le ht0.le h1
    rw [map_sub, map_add, map_smul, map_smul, map_smul, hT.unit ht0.le, ← Lp.coeFn_le] at h2
    have h3 := heat_quad_le hB hC hs hd hx ht0.le
    rw [← Lp.coeFn_le] at h3
    filter_upwards [h2, h3, Lp.coeFn_abs (T t (hB.toL2 hg) - g x • unit K),
      Lp.coeFn_sub (T t (hB.toL2 hg)) (g x • unit K), smul_unit_ae (K := K) (g x),
      Lp.coeFn_add ((ε / 2) • unit K) (A • T t q), smul_unit_ae (K := K) (ε / 2),
      Lp.coeFn_smul A (T t q), Lp.coeFn_add q ((2 * dimV * t) • unit K),
      smul_unit_ae (K := K) (2 * dimV * t),
      hB.toL2_ae (contDiff_quad s x).continuous.continuousOn]
      with y b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    rw [b3, b4, Pi.sub_apply, b5, b6, Pi.add_apply, b7, b8, Pi.smul_apply, smul_eq_mul] at b1
    rw [b9, Pi.add_apply, b10, b11] at b2
    have b12 := mul_le_mul_of_nonneg_left b2 hA
    exact sub_nonpos.2 (b1.trans (add_le_add le_rfl b12))
  filter_upwards [hB.ae_mem, ae_all_centers hB hF h] with y hy hy'
  have h1 := hy' y hy
  have h2 : quad s y y = 0 := by simp [quad]
  simp only [F, h2, zero_add, sub_nonpos] at h1
  exact h1.trans ht.le

include hB hd in
/-- **The reflected semigroup is smoothing up to the boundary.** -/
theorem smoothing_heat : Smoothing (reflectedForm K hC.symm hC.pos).heat := by
  obtain ⟨s, hs⟩ := exists_rootInv hC
  obtain ⟨m, hm⟩ := lowerKernel_heat hB hC hs hd
  exact hm.smoothing (symmetricMarkov_heat hB hC hd) hB (inv_nonneg.2 (bodyMass_pos s hB).le)
    (uniformInitial_heat hB hC hs hd)

end Lower

end ReflectedFiber.NeumannKernel
