module

public import ReflectedFiber.NeumannKernel.Density
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Neumann heat kernel: weak positivity and the radial inequality

Everything here has `Contract.SmoothDense K` as an explicit hypothesis where needed.

* `mem_closure_posCone`: a resolvent `u = R_α f` with `⟪f, u⟫ ≤ ⟪f, |u|⟫` is a limit in `H¹(K)` of
  nonnegative `C¹` functions.
* `symmetricMarkov_heat`: the reflected semigroup preserves nonnegative functions.
* `radial_nonneg`: for `x ∈ K` and nonnegative `u` in that closure,
  `0 ≤ ∫ u (d φ + ⟪∇φ, y - x⟫) + φ ⟪∇u, y - x⟫ dν`. This is the sign of the conormal flux at the
  boundary of a convex body, obtained from `x + r (K - x) ⊆ K` without traces or surface measure.
  The point `x` may be a vertex.

The radial inequality follows `heat_radial_form` in BirkhoffMix (`satoof2/sharp-mixing-birkhoff`,
commit 23f9bca3, `lean/BirkhoffMix/Neumann.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-! ### Smooth functions as elements of `H¹(K)` -/

theorem IsBody.memLp_of_continuous (hB : IsBody K) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : V → E} (hf : Continuous f) : MemLp f 2 (Body.vol K) := by
  have := hB.isProbabilityMeasure
  obtain ⟨B, h⟩ := hB.isCompact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (hB.ae_mem.mono h)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_gradient {g : V → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

omit [MeasurableSpace V] [BorelSpace V] in
theorem inner_gradient (g : V → ℝ) (x v : V) : ⟪gradient g x, v⟫ = fderiv ℝ g x v :=
  InnerProductSpace.toDual_symm_apply

/-- A `C¹` function on `V` as an element of `H¹(K)`. -/
noncomputable def IsBody.smooth (hB : IsBody K) {g : V → ℝ} (hg : ContDiff ℝ 1 g) : sobolev K :=
  ⟨WithLp.toLp 2 ((hB.memLp hg.continuous.continuousOn).toLp g,
    (hB.memLp_of_continuous (continuous_gradient hg)).toLp (gradient g)),
    toLp_mem_sobolev (hB.memLp hg.continuous.continuousOn)
      (hB.memLp_of_continuous (continuous_gradient hg))
      fun φ hφ w => weakGrad_of_contDiff hg φ hφ w⟩

theorem IsBody.incl_smooth (hB : IsBody K) {g : V → ℝ} (hg : ContDiff ℝ 1 g) :
    incl K (hB.smooth hg) = hB.toL2 hg.continuous.continuousOn := rfl

theorem IsBody.incl_smooth_ae (hB : IsBody K) {g : V → ℝ} (hg : ContDiff ℝ 1 g) :
    incl K (hB.smooth hg) =ᵐ[Body.vol K] g := hB.toL2_ae hg.continuous.continuousOn

theorem IsBody.grad_smooth_ae (hB : IsBody K) {g : V → ℝ} (hg : ContDiff ℝ 1 g) :
    grad K (hB.smooth hg) =ᵐ[Body.vol K] gradient g :=
  (hB.memLp_of_continuous (continuous_gradient hg)).coeFn_toLp

theorem norm_sq_L2V (F : L2V K) {F' : V → V} (h : F =ᵐ[Body.vol K] F') :
    ‖F‖ ^ 2 = ∫ x, ‖F' x‖ ^ 2 ∂Body.vol K := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- `Contract.SmoothDense` in the norm of `sobolev K`. -/
theorem IsBody.exists_smooth_near (hB : IsBody K) (hd : Contract.SmoothDense K) (u : sobolev K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : V → ℝ) (hg : ContDiff ℝ 1 g), ‖hB.smooth hg - u‖ ^ 2 < ε := by
  obtain ⟨g, hg, h⟩ := hd _ _ (hasWeakGrad_sobolev u) ε hε
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  refine ⟨g, hg1, ?_⟩
  rw [norm_sq_sobolev, map_sub, map_sub]
  refine lt_of_eq_of_lt (congrArg₂ (· + ·) ?_ ?_) h
  · refine norm_sq_eq_integral _ ?_
    filter_upwards [Lp.coeFn_sub (incl K (hB.smooth hg1)) (incl K u), hB.incl_smooth_ae hg1]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  · refine norm_sq_L2V _ ?_
    filter_upwards [Lp.coeFn_sub (grad K (hB.smooth hg1)) (grad K u), hB.grad_smooth_ae hg1]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]

/-- Nonnegative `C¹` functions in `H¹(K)`. -/
def IsBody.posCone (hB : IsBody K) : Set (sobolev K) :=
  {w | ∃ (g : V → ℝ) (hg : ContDiff ℝ 1 g), (∀ x, 0 ≤ g x) ∧ w = hB.smooth hg}

/-! ### Smoothed absolute values -/

section SmoothAbs

variable {g : V → ℝ} {δ : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem contDiff_smoothAbs (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) :
    ContDiff ℝ 1 fun x => √(g x ^ 2 + δ ^ 2) :=
  ((hg.pow 2).add contDiff_const).sqrt fun x => by positivity

omit [MeasurableSpace V] [BorelSpace V] in
theorem gradient_smoothAbs (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) (x : V) :
    gradient (fun x => √(g x ^ 2 + δ ^ 2)) x = (g x / √(g x ^ 2 + δ ^ 2)) • gradient g x := by
  have hp : 0 < g x ^ 2 + δ ^ 2 := by positivity
  have h1 := (hg.differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((h1.pow 2).add_const (δ ^ 2)).sqrt hp.ne'
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient, real_inner_smul_left, inner_gradient, h2.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have := (Real.sqrt_pos.2 hp).ne'
  field_simp
  norm_num

theorem abs_div_smoothAbs_le (a : ℝ) (hδ : 0 < δ) : |a / √(a ^ 2 + δ ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (div_le_one (by positivity)).2 ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem abs_smoothAbs_sub_le (a : ℝ) (hδ : 0 < δ) : |√(a ^ 2 + δ ^ 2) - (|a|)| ≤ δ := by
  have h1 : |a| ≤ √(a ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(a ^ 2 + δ ^ 2) ≤ |a| + δ :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs a, abs_nonneg a]⟩
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

variable (hB : IsBody K) (hC : Body.IsPosDef C)

/-- Smoothed absolute values do not increase the energy. -/
theorem energy_smoothAbs_le (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) :
    (reflectedForm K hC.symm hC.pos).a (hB.smooth (contDiff_smoothAbs hg hδ))
        (hB.smooth (contDiff_smoothAbs hg hδ)) ≤
      (reflectedForm K hC.symm hC.pos).a (hB.smooth hg) (hB.smooth hg) := by
  rw [reflectedForm_apply, reflectedForm_apply]
  have hi (u : sobolev K) : Integrable (fun x => ⟪C (grad K u x), grad K u x⟫) (Body.vol K) :=
    Body.integrable_inner_of_memLp (C.comp_memLp' (Lp.memLp _)) (Lp.memLp _)
  refine integral_mono_ae (hi _) (hi _) ?_
  filter_upwards [hB.grad_smooth_ae hg, hB.grad_smooth_ae (contDiff_smoothAbs hg hδ)] with x h1 h2
  rw [h1, h2, gradient_smoothAbs hg hδ, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc]
  have h3 := abs_div_smoothAbs_le (g x) hδ
  have h4 : 0 ≤ ⟪C (gradient g x), gradient g x⟫ := by
    rcases eq_or_ne (gradient g x) 0 with h | h
    · simp [h]
    · exact (hC.pos _ h).le
  refine mul_le_of_le_one_left h4 ?_
  rw [← sq, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h3

theorem norm_smoothAbs_sub_le (hg : ContDiff ℝ 1 g) (hδ : 0 < δ) :
    ‖incl K (hB.smooth (contDiff_smoothAbs hg hδ)) - |incl K (hB.smooth hg)|‖ ≤ δ := by
  refine norm_le_of_ae_le hB hδ.le ?_
  filter_upwards [Lp.coeFn_sub (incl K (hB.smooth (contDiff_smoothAbs hg hδ)))
    |incl K (hB.smooth hg)|, Lp.coeFn_abs (incl K (hB.smooth hg)), hB.incl_smooth_ae hg,
    hB.incl_smooth_ae (contDiff_smoothAbs hg hδ)] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4]
  exact abs_smoothAbs_sub_le _ hδ

end SmoothAbs

theorem norm_abs_L2 (f : L2 K) : ‖|f|‖ = ‖f‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
  · filter_upwards [Lp.coeFn_abs f] with x hx
    simp [hx]

/-- **Approximation by nonnegative smooth functions.** The hypothesis on `f` holds if `0 ≤ f` and
also if the resolvent itself is nonnegative. The proof compares the variational functional of the
resolvent at smoothed absolute values; no chain rule for weak gradients is used. -/
theorem mem_closure_posCone (hB : IsBody K) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K)
    {α : ℝ} (hα : 0 < α) {f : L2 K}
    (hf : ⟪f, (reflectedForm K hC.symm hC.pos).res α f⟫ ≤
      ⟪f, |(reflectedForm K hC.symm hC.pos).res α f|⟫) :
    (reflectedForm K hC.symm hC.pos).sol α f ∈ closure hB.posCone := by
  set Q := reflectedForm K hC.symm hC.pos with hQ
  set u := Q.sol α f with hu
  have hδ (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose g hg hgu using fun n : ℕ => hB.exists_smooth_near hd u (hδ n)
  let s : ℕ → sobolev K := fun n => hB.smooth (hg n)
  let w : ℕ → sobolev K := fun n => hB.smooth (contDiff_smoothAbs (hg n) (hδ n))
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hs : Tendsto s atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ‖s n - u‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) (fun n => (hgu n).le) h0
    simpa [Real.sqrt_sq (norm_nonneg _)] using h1.sqrt
  have hw : Tendsto (fun n => Q.ι (w n)) atTop (𝓝 |Q.ι u|) := by
    have h1 : Tendsto (fun n => Q.ι (w n) - |Q.ι (s n)|) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => norm_smoothAbs_sub_le hB (hg n) (hδ n)) h0
    have h2 : Tendsto (fun n => |Q.ι (s n)|) atTop (𝓝 |Q.ι u|) :=
      ((continuous_abs_L2.comp Q.ι.continuous).tendsto u).comp hs
    simpa using h1.add h2
  -- the functional at `w n` is at most `J n`, which tends to at most the minimum
  let J : ℕ → ℝ := fun n => Q.a (s n) (s n) + α * ‖Q.ι (w n)‖ ^ 2 - 2 * ⟪f, Q.ι (w n)⟫
  let m : ℝ := Q.a u u + α * ‖Q.res α f‖ ^ 2 - 2 * ⟪f, Q.res α f⟫
  let l : ℝ := Q.a u u + α * ‖|Q.ι u|‖ ^ 2 - 2 * ⟪f, |Q.ι u|⟫
  have hl : l ≤ m := by
    have h1 : Q.ι u = Q.res α f := rfl
    simp only [l, m, norm_abs_L2, h1]
    linarith
  have hJ : Tendsto J atTop (𝓝 l) := by
    have h1 : Tendsto (fun n => Q.a (s n) (s n)) atTop (𝓝 (Q.a u u)) :=
      ((Q.a.continuous.clm_apply continuous_id).tendsto u).comp hs
    exact (h1.add ((hw.norm.pow 2).const_mul α)).sub ((tendsto_const_nhds.inner hw).const_mul 2)
  have key (n : ℕ) : Q.shift α (w n - u) (w n - u) ≤ J n - l := by
    have h1 := ClosedForm.functional_eq hα (Q := Q) f (w n)
    have h2 : Q.a (w n) (w n) ≤ Q.a (s n) (s n) := energy_smoothAbs_le hB hC (hg n) (hδ n)
    have h3 : ‖Q.ι (w n) - Q.res α f‖ ^ 2 = ⟪Q.ι (w n - u), Q.ι (w n - u)⟫ := by
      rw [real_inner_self_eq_norm_sq, map_sub]; rfl
    rw [ClosedForm.shift_apply, ← h3]
    simp only [J]
    linarith
  obtain ⟨c, hc, hcoer⟩ := Q.isCoercive_shift hα
  have hw' : Tendsto w atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => c⁻¹ * (J n - l)) atTop (𝓝 0) := by
      simpa using (hJ.sub_const l).const_mul c⁻¹
    have h2 : Tendsto (fun n => ‖w n - u‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) h1
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      have := (hcoer (w n - u)).trans (key n)
      linarith [sq (‖w n - u‖)]
    simpa [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt
  exact mem_closure_of_tendsto hw' (.of_forall fun n =>
    ⟨_, contDiff_smoothAbs (hg n) (hδ n), fun x => Real.sqrt_nonneg _, rfl⟩)

/-! ### Weak positivity -/

theorem incl_nonneg_of_mem_closure (hB : IsBody K) {u : sobolev K}
    (hu : u ∈ closure hB.posCone) : 0 ≤ incl K u := by
  have hcl : IsClosed {u : sobolev K | 0 ≤ incl K u} :=
    isClosed_le continuous_const (incl K).continuous
  refine closure_minimal ?_ hcl hu
  rintro _ ⟨g, hg, hpos, rfl⟩
  exact (Lp.coeFn_nonneg _).1 ((hB.incl_smooth_ae hg).mono fun x hx => by
    rw [hx]; exact hpos x)

/-- Resolvents preserve nonnegative functions. -/
theorem res_nonneg_of_nonneg (hB : IsBody K) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K)
    {α : ℝ} (hα : 0 < α) {f : L2 K} (hf : 0 ≤ f) :
    0 ≤ (reflectedForm K hC.symm hC.pos).res α f :=
  incl_nonneg_of_mem_closure hB
    (mem_closure_posCone hB hC hd hα (inner_mono_right hf (le_abs_self _)))

theorem smul_nonneg_L2 {c : ℝ} (hc : 0 ≤ c) {f : L2 K} (hf : 0 ≤ f) : 0 ≤ c • f := by
  refine (Lp.coeFn_nonneg _).1 ?_
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, Lp.coeFn_smul c f] with x h1 h2
  rw [h2]
  exact mul_nonneg hc h1

/-- **Weak positivity of the reflected semigroup**, from density of smooth functions. -/
theorem symmetricMarkov_heat (hB : IsBody K) (hC : Body.IsPosDef C)
    (hd : Contract.SmoothDense K) : SymmetricMarkov (reflectedForm K hC.symm hC.pos).heat where
  toL2Semigroup := l2Semigroup_heat hB hC
  nonneg {t} ht {f} hf := by
    have hcl : IsClosed {f : L2 K | 0 ≤ f} := isClosed_le continuous_const continuous_id
    have hcv : Convex ℝ {f : L2 K | 0 ≤ f} := fun f hf g hg a b ha hb _ =>
      add_nonneg (smul_nonneg_L2 ha hf) (smul_nonneg_L2 hb hg)
    exact ClosedForm.heat_mem_of_res_mem (Q := reflectedForm K hC.symm hC.pos)
      (denseRange_incl hB.convex hB.measurableSet) hcl hcv
      (fun l hl f hf => smul_nonneg_L2 hl.le (res_nonneg_of_nonneg hB hC hd hl hf)) ht hf

/-- Orbits at positive times: the strong derivative, and for nonnegative data the approximation by
nonnegative smooth functions. -/
theorem exists_orbit (hB : IsBody K) (hC : Body.IsPosDef C) (hd : Contract.SmoothDense K)
    {t : ℝ} (ht : 0 < t) (f : L2 K) :
    ∃ (v : sobolev K) (z : L2 K), incl K v = (reflectedForm K hC.symm hC.pos).heat t f ∧
      HasDerivAt (fun s => (reflectedForm K hC.symm hC.pos).heat s f) (incl K v - z) t ∧
      (∀ w, ⟪incl K v - z, incl K w⟫ = -(reflectedForm K hC.symm hC.pos).a v w) ∧
      (0 ≤ f → v ∈ closure hB.posCone) := by
  set Q := reflectedForm K hC.symm hC.pos with hQ
  have hdr : DenseRange Q.ι := denseRange_incl hB.convex hB.measurableSet
  have hr : 0 < t / 2 := by positivity
  have ht2 : 0 < t - t / 2 := by linarith
  obtain ⟨g, hg⟩ := ClosedForm.exists_heat_eq_res hdr hr f
  have h1 {s : ℝ} (hs : t / 2 < s) : Q.heat s f = Q.heat (s - t / 2) (Q.res 1 g) := by
    rw [← hg, ← ClosedForm.heat_add hdr (sub_nonneg.2 hs.le) hr.le, sub_add_cancel]
  set z := Q.heat (t - t / 2) g with hz
  have h2 : Q.res 1 z = Q.heat t f := by
    rw [hz, ← ClosedForm.heat_res hdr ht2.le one_pos, h1 (by linarith)]
  refine ⟨Q.sol 1 z, z, h2, ?_, fun w => ?_, fun hf => ?_⟩
  · have h3 := (ClosedForm.hasDerivAt_heat_res hdr ht2 g).scomp t
      ((hasDerivAt_id t).sub_const (t / 2))
    rw [one_smul] at h3
    refine (h3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs using h1 hs
    · rw [map_sub, ClosedForm.heat_res hdr ht2.le one_pos, neg_sub]
      rfl
  · have h4 := ClosedForm.sol_spec one_pos (Q := Q) z w
    rw [inner_sub_left]
    change ⟪Q.res 1 z, Q.ι w⟫ - ⟪z, Q.ι w⟫ = _
    linarith
  · refine mem_closure_posCone hB hC hd one_pos ?_
    have h5 : 0 ≤ Q.res 1 z := by
      rw [h2]
      exact (symmetricMarkov_heat hB hC hd).nonneg ht.le hf
    rw [← hQ, abs_of_nonneg h5]

/-! ### The radial inequality -/

/-- Contraction towards a point of a convex set, with the Jacobian. -/
theorem dilation_measure_le (hB : IsBody K) {x : V} (hx : x ∈ K) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) :
    (ENNReal.ofReal (r ^ Module.finrank ℝ V) • Body.vol K).map (fun y => r • (y - x) + x) ≤
      Body.vol K := by
  let H : V → V := fun y => r • (y - x) + x
  have hH : Continuous H := by unfold H; fun_prop
  have hmaps : MapsTo H K K := by
    intro y hy
    have he : H y = (1 - r) • x + r • y := by unfold H; module
    rw [he]
    exact hB.convex hx hy (sub_nonneg.2 hr1) hr (by ring)
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hH.measurable hs, Body.vol, ProbabilityTheory.cond, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, Measure.restrict_apply (hH.measurable hs),
    Measure.restrict_apply hs, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have he : volume (H '' (H ⁻¹' s ∩ K)) =
      ENNReal.ofReal (r ^ Module.finrank ℝ V) * volume (H ⁻¹' s ∩ K) := by
    have hH' : H = ⇑(AffineMap.homothety x r) := by
      ext1 y
      rw [AffineMap.homothety_apply]
      rfl
    rw [hH', Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg hr _)]
  rw [← he]
  gcongr
  exact image_subset_iff.2 fun y hy => ⟨hy.1, hmaps hy.2⟩

theorem dilation_integral_le (hB : IsBody K) {x : V} (hx : x ∈ K) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) {f : V → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    r ^ Module.finrank ℝ V * ∫ y, f (r • (y - x) + x) ∂Body.vol K ≤ ∫ y, f y ∂Body.vol K := by
  have := hB.isProbabilityMeasure
  have hint := (hB.memLp hf.continuousOn).integrable (by norm_num)
  have h := integral_mono_measure (dilation_measure_le hB hx hr hr1) (.of_forall hn) hint
  have hm : Continuous fun y : V => r • (y - x) + x := by fun_prop
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr _), smul_eq_mul] at h
  exact h

theorem hasDerivAt_dilation (hB : IsBody K) (x : V) {f : V → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun r : ℝ => r ^ Module.finrank ℝ V * ∫ y, f (r • (y - x) + x) ∂Body.vol K)
      ((Module.finrank ℝ V : ℝ) * ∫ y, f y ∂Body.vol K +
        ∫ y, ⟪gradient f y, y - x⟫ ∂Body.vol K) 1 := by
  have := hB.isProbabilityMeasure
  have hfc := hf.continuous
  have hgc := continuous_gradient hf
  let F := fun (r : ℝ) (y : V) => f (r • (y - x) + x)
  let G := fun (r : ℝ) (y : V) => ⟪gradient f (r • (y - x) + x), y - x⟫
  have hF (r) : Continuous (F r) := by unfold F; fun_prop
  have hG : Continuous (fun p : ℝ × V => G p.1 p.2) := by unfold G; fun_prop
  obtain ⟨B, hBd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.prod
    hB.isCompact).exists_bound_of_continuousOn hG.continuousOn
  have hd (y : V) (r : ℝ) : HasDerivAt (fun u => F u y) (G r y) r := by
    have h : HasDerivAt (fun u : ℝ => u • (y - x) + x) (y - x) r := by
      simpa using ((hasDerivAt_id' r).smul_const (y - x)).add_const x
    have h2 := (hf.differentiable one_ne_zero (r • (y - x) + x)).hasFDerivAt.comp_hasDerivAt r h
    exact h2.congr_deriv (inner_gradient f _ _).symm
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := Body.vol K) (F := F) (F' := G) (bound := fun _ => B)
    (Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
    (.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hB.memLp (hF 1).continuousOn).integrable (by norm_num))
    (show Continuous (G 1) by unfold G; fun_prop).aestronglyMeasurable
    (hB.ae_mem.mono fun y hy r hr => hBd (r, y) ⟨hr, hy⟩) (integrable_const B)
    (.of_forall fun y r _ => hd y r)).2
  have h := (hasDerivAt_pow (Module.finrank ℝ V) (1 : ℝ)).mul hderiv
  refine h.congr_deriv ?_
  simp only [F, G, one_smul, sub_add_cancel, one_pow, mul_one, one_mul]

/-- The radial inequality for a nonnegative `C¹` function. -/
theorem radial_smooth (hB : IsBody K) {x : V} (hx : x ∈ K) {f : V → ℝ} (hf : ContDiff ℝ 1 f)
    (hn : ∀ y, 0 ≤ f y) :
    0 ≤ (Module.finrank ℝ V : ℝ) * ∫ y, f y ∂Body.vol K +
      ∫ y, ⟪gradient f y, y - x⟫ ∂Body.vol K := by
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.1 (hasDerivAt_dilation hB x hf)).1
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  have hr1 : r < 1 := hr
  have h1 := dilation_integral_le hB hx hr' hr1.le hf.continuous hn
  simp only [slope_def_field, one_pow, one_smul, sub_add_cancel, one_mul]
  exact div_nonneg_of_nonpos (sub_nonpos.2 h1) (sub_nonpos.2 hr1.le)

/-- **The radial inequality** in `H¹(K)`. -/
theorem radial_nonneg (hB : IsBody K) {x : V} (hx : x ∈ K) {u : sobolev K}
    (hu : u ∈ closure hB.posCone) {φ : V → ℝ} (hφ : ContDiff ℝ 1 φ) (hn : ∀ y, 0 ≤ φ y)
    {b : L2 K} {c : L2V K}
    (hb : b =ᵐ[Body.vol K] fun y => (Module.finrank ℝ V : ℝ) * φ y + ⟪gradient φ y, y - x⟫)
    (hc : c =ᵐ[Body.vol K] fun y => φ y • (y - x)) :
    0 ≤ ⟪incl K u, b⟫ + ⟪grad K u, c⟫ := by
  have := hB.isProbabilityMeasure
  have hcl : IsClosed {u : sobolev K | 0 ≤ ⟪incl K u, b⟫ + ⟪grad K u, c⟫} :=
    isClosed_le continuous_const (((incl K).continuous.inner continuous_const).add
      ((grad K).continuous.inner continuous_const))
  refine closure_minimal ?_ hcl hu
  rintro _ ⟨g, hg, hpos, rfl⟩
  have hp : ContDiff ℝ 1 (fun y => g y * φ y) := hg.mul hφ
  have h1 := radial_smooth hB hx hp fun y => mul_nonneg (hpos y) (hn y)
  have hi := (hB.memLp hp.continuous.continuousOn).integrable (by norm_num)
  have hj : Integrable (fun y => ⟪gradient (fun y => g y * φ y) y, y - x⟫) (Body.vol K) :=
    (hB.memLp (((continuous_gradient hp).inner (𝕜 := ℝ)
      (continuous_id.sub (continuous_const (y := x)))).continuousOn)).integrable (by norm_num)
  change 0 ≤ ⟪incl K (hB.smooth hg), b⟫ + ⟪grad K (hB.smooth hg), c⟫
  refine h1.trans_eq ?_
  rw [← integral_const_mul, ← integral_add (hi.const_mul _) hj, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hB.incl_smooth_ae hg, hB.grad_smooth_ae hg, hb, hc] with y h2 h3 h4 h5
  have h6 : fderiv ℝ (fun y => g y * φ y) y (y - x) =
      g y * fderiv ℝ φ y (y - x) + φ y * fderiv ℝ g y (y - x) := by
    change fderiv ℝ (g * φ) y (y - x) = _
    rw [((hg.differentiable one_ne_zero y).hasFDerivAt.mul
      (hφ.differentiable one_ne_zero y).hasFDerivAt).fderiv]
    simp
  rw [h2, h3, h4, h5, real_inner_smul_right, inner_gradient, inner_gradient, inner_gradient, h6,
    show ⟪g y, (Module.finrank ℝ V : ℝ) * φ y + fderiv ℝ φ y (y - x)⟫ =
      ((Module.finrank ℝ V : ℝ) * φ y + fderiv ℝ φ y (y - x)) * g y from rfl]
  ring

/-- The energy against a smooth function `Ψ` with `C ∇Ψ = κ φ (y - x)`. -/
theorem form_smooth_eq (hB : IsBody K) (hC : Body.IsPosDef C) (u : sobolev K) {x : V} {κ : ℝ}
    {φ ψ : V → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (h : ∀ y v, fderiv ℝ ψ y (C v) = κ * (φ y * ⟪y - x, v⟫)) {c : L2V K}
    (hc : c =ᵐ[Body.vol K] fun y => φ y • (y - x)) :
    (reflectedForm K hC.symm hC.pos).a u (hB.smooth hψ) = κ * ⟪grad K u, c⟫ := by
  rw [reflectedForm_apply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hB.grad_smooth_ae hψ, hc] with y h1 h2
  rw [h1, h2, real_inner_comm, inner_gradient, h, real_inner_smul_right,
    real_inner_comm (y - x) (grad K u y)]

end ReflectedFiber.NeumannKernel
