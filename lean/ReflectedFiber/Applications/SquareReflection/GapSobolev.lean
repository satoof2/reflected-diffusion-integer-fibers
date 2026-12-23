/- The weighted first-order Sobolev space obtained by closing compactly supported tests. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapShift
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : E → ℝ} {b : E → E} {L : ℝ}

/-- Continuously differentiable functions with compact support. -/
def IsTest (φ : E → ℝ) : Prop := ContDiff ℝ 1 φ ∧ HasCompactSupport φ

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem IsTest.differentiable {φ : E → ℝ} (h : IsTest φ) : Differentiable ℝ φ :=
  h.1.differentiable (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_grad {φ : E → ℝ} (h : ContDiff ℝ 1 φ) : Continuous (∇ φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] in
theorem IsTest.grad_support {φ : E → ℝ} (h : IsTest φ) : HasCompactSupport (∇ φ) :=
  (h.2.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)

theorem IsTest.memLp {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) : MemLp φ 2 (wm ρ) :=
  have := hρ.locallyFinite
  h.1.continuous.memLp_of_hasCompactSupport h.2

theorem IsTest.memLp_grad {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) :
    MemLp (∇ φ) 2 (wm ρ) :=
  have := hρ.locallyFinite
  (continuous_grad h.1).memLp_of_hasCompactSupport h.grad_support

/-- Pairs consisting of a function and a candidate gradient. -/
abbrev Pair (ρ : E → ℝ) := WithLp 2 (Lp ℝ 2 (wm ρ) × Lp E 2 (wm ρ))

/-- The pairs of a test function with its gradient. -/
def testSpace (ρ : E → ℝ) : Submodule ℝ (Pair ρ) where
  carrier := {z | ∃ φ, IsTest φ ∧ z.fst =ᵐ[wm ρ] φ ∧ z.snd =ᵐ[wm ρ] ∇ φ}
  zero_mem' := by
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero⟩, Lp.coeFn_zero _ _ _, ?_⟩
    have h : ∇ (0 : E → ℝ) = 0 := by
      funext x
      simp [gradient]
    rw [h]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro z w ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
    refine ⟨φ + ψ, ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩, ?_, ?_⟩
    · exact (Lp.coeFn_add z.fst w.fst).trans (h1.add h3)
    · refine (Lp.coeFn_add z.snd w.snd).trans ((h2.add h4).trans (Eventually.of_forall fun x => ?_))
      simp [gradient, fderiv_add (hφ.differentiable x) (hψ.differentiable x)]
  smul_mem' := by
    rintro c z ⟨φ, hφ, h1, h2⟩
    refine ⟨c • φ, ⟨hφ.1.const_smul c, hφ.2.comp_left (g := fun t : ℝ => c • t) (smul_zero c)⟩,
      ?_, ?_⟩
    · exact (Lp.coeFn_smul c z.fst).trans (h1.const_smul c)
    · refine (Lp.coeFn_smul c z.snd).trans ((h2.const_smul c).trans
        (Eventually.of_forall fun x => ?_))
      simp [gradient, fderiv_const_smul (hφ.differentiable x)]

/-- The closure of the test pairs. -/
def sob (ρ : E → ℝ) : Submodule ℝ (Pair ρ) := (testSpace ρ).topologicalClosure

/-- The pair attached to a test function. -/
def IsTest.jet {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) : Pair ρ :=
  WithLp.toLp 2 ((h.memLp hρ).toLp φ, (h.memLp_grad hρ).toLp (∇ φ))

theorem IsTest.jet_mem {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) :
    h.jet hρ ∈ testSpace ρ :=
  ⟨φ, h, (h.memLp hρ).coeFn_toLp, (h.memLp_grad hρ).coeFn_toLp⟩

theorem mem_testSpace (hρ : Density ρ b L) {z : Pair ρ} :
    z ∈ testSpace ρ ↔ ∃ φ, ∃ h : IsTest φ, z = h.jet hρ := by
  constructor
  · rintro ⟨φ, h, h1, h2⟩
    refine ⟨φ, h, ?_⟩
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (Lp.ext (h1.trans (h.memLp hρ).coeFn_toLp.symm))
      (Lp.ext (h2.trans (h.memLp_grad hρ).coeFn_toLp.symm))
  · rintro ⟨φ, h, rfl⟩
    exact h.jet_mem hρ

/-- A closed condition on `sob` may be checked on test pairs. -/
theorem sob_induction (hρ : Density ρ b L) {p : Pair ρ → Prop} (hp : IsClosed {z | p z})
    (h : ∀ φ, ∀ hφ : IsTest φ, p (hφ.jet hρ)) {z : Pair ρ} (hz : z ∈ sob ρ) : p z := by
  have hs : (testSpace ρ : Set (Pair ρ)) ⊆ {z | p z} := by
    intro w hw
    obtain ⟨φ, hφ, rfl⟩ := (mem_testSpace hρ).mp hw
    exact h φ hφ
  exact closure_minimal hs hp (show z ∈ closure (testSpace ρ : Set (Pair ρ)) from hz)

/-- The component of a field in a fixed direction. -/
def dir (ρ : E → ℝ) (e : E) : Lp E 2 (wm ρ) →L[ℝ] Lp ℝ 2 (wm ρ) :=
  (innerSL ℝ e).compLpL 2 (wm ρ)

theorem coeFn_dir (e : E) (f : Lp E 2 (wm ρ)) : ∀ᵐ x ∂wm ρ, dir ρ e f x = ⟪e, f x⟫ :=
  (innerSL ℝ e).coeFn_compLpL f

theorem norm_dir_le (e : E) (f : Lp E 2 (wm ρ)) : ‖dir ρ e f‖ ≤ ‖e‖ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_dir e f] with x hx
  rw [hx]
  exact norm_inner_le_norm _ _

theorem dir_T (hρ : Density ρ b L) (e h : E) (f : Lp E 2 (wm ρ)) :
    dir ρ e (hρ.T h f) = hρ.T h (dir ρ e f) := by
  apply Lp.ext
  filter_upwards [coeFn_dir e (hρ.T h f), hρ.coeFn_T h f, hρ.coeFn_T h (dir ρ e f),
    hρ.ae_shift h (fun y => dir ρ e f y = ⟪e, f y⟫) (coeFn_dir e f)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Directional difference quotients of a test converge in weighted `L²`. -/
theorem IsTest.hasDerivAt_zero {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) (e : E) :
    HasDerivAt (fun t : ℝ => hρ.T (t • e) ((h.memLp hρ).toLp φ))
      (dir ρ e ((h.memLp_grad hρ).toLp (∇ φ))) 0 := by
  have := hρ.locallyFinite
  let K := Metric.cthickening ‖e‖ (tsupport φ)
  have hK : IsCompact K := h.2.isCompact.cthickening
  have hKm : (wm ρ) K ^ (1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  let m := ((wm ρ) K ^ (1 / (2 : ℝ≥0∞).toReal)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have huc : UniformContinuous (fderiv ℝ φ) :=
    (h.2.fderiv (𝕜 := ℝ)).uniformContinuous_of_continuous (h.1.continuous_fderiv (by norm_num))
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp huc (c / ((m + 1) * (‖e‖ + 1)))
    (by positivity)
  have hr : 0 < min 1 (δ / (‖e‖ + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at ht
  have hte : ‖t • e‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |t| * (‖e‖ + 1) := by gcongr; linarith
      _ < _ := (lt_div_iff₀ (by positivity)).mp ht.2
  have hte' : ‖t • e‖ ≤ ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.1.le
  let f := fun x => φ (x + t • e)
  let g := fun x => φ x + t * ⟪e, ∇ φ x⟫
  have hg : Continuous g := by
    have := continuous_grad h.1
    have := h.1.continuous
    fun_prop
  have hf : Continuous f := h.1.continuous.comp (by fun_prop)
  have hsupp : Function.support g ⊆ K := by
    intro x hx
    apply Metric.self_subset_cthickening
    by_contra hn
    apply hx
    have h2 : ∇ φ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero]
    change φ x + t * ⟪e, ∇ φ x⟫ = 0
    rw [h2, inner_zero_right, mul_zero, add_zero, image_eq_zero_of_notMem_tsupport hn]
  have hsupf : Function.support f ⊆ K := by
    intro x hx
    refine Metric.mem_cthickening_of_dist_le x (x + t • e) _ _ (subset_tsupport _ hx) ?_
    simpa [dist_eq_norm] using hte'
  have hd (x : E) : dist (f x) (g x) ≤ c / ((m + 1) * (‖e‖ + 1)) * ‖t • e‖ := by
    have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (s := Metric.ball x δ)
      (f := φ) (f' := fderiv ℝ φ) (φ := fderiv ℝ φ x) (x := x) (y := x + t • e)
      (C := c / ((m + 1) * (‖e‖ + 1)))
      (fun y _ => (h.differentiable y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by rw [← dist_eq_norm]; exact (hu hy).le) (convex_ball x δ)
      (Metric.mem_ball_self hδ) (by simpa [Metric.mem_ball, dist_eq_norm] using hte)
    rw [add_sub_cancel_left] at hc
    rw [dist_eq_norm]
    convert hc using 2
    simp only [f, g]
    rw [map_smul, smul_eq_mul, real_inner_comm, inner_gradient_left]
    ring
  have hb := eLpNorm_sub_le_of_dist_bdd (wm ρ) (p := 2) (by norm_num)
    hK.isClosed.measurableSet.nullMeasurableSet (by positivity)
    (hf.sub hg).aestronglyMeasurable hd hsupf hsupp
  rw [zero_add, zero_smul]
  have he : hρ.T (t • e) ((h.memLp hρ).toLp φ) - hρ.T 0 ((h.memLp hρ).toLp φ) -
      t • dir ρ e ((h.memLp_grad hρ).toLp (∇ φ)) =ᵐ[wm ρ] f - g := by
    filter_upwards [Lp.coeFn_sub (hρ.T (t • e) ((h.memLp hρ).toLp φ) -
        hρ.T 0 ((h.memLp hρ).toLp φ)) (t • dir ρ e ((h.memLp_grad hρ).toLp (∇ φ))),
      Lp.coeFn_sub (hρ.T (t • e) ((h.memLp hρ).toLp φ)) (hρ.T 0 ((h.memLp hρ).toLp φ)),
      Lp.coeFn_smul t (dir ρ e ((h.memLp_grad hρ).toLp (∇ φ))),
      coeFn_dir e ((h.memLp_grad hρ).toLp (∇ φ)), (h.memLp_grad hρ).coeFn_toLp,
      hρ.coeFn_T (t • e) ((h.memLp hρ).toLp φ), hρ.coeFn_T 0 ((h.memLp hρ).toLp φ),
      hρ.ae_shift (t • e) (fun y => (h.memLp hρ).toLp φ y = φ y) (h.memLp hρ).coeFn_toLp,
      hρ.ae_shift 0 (fun y => (h.memLp hρ).toLp φ y = φ y) (h.memLp hρ).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, h7, h8, h9]
    simp only [f, g, Pi.sub_apply, add_zero, smul_eq_mul]
    ring
  rw [Lp.norm_def, eLpNorm_congr_ae he]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKm) hb).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), norm_smul]
  change c / ((m + 1) * (‖e‖ + 1)) * (‖t‖ * ‖e‖) * m ≤ c * ‖t‖
  have h1 : c / ((m + 1) * (‖e‖ + 1)) * (‖t‖ * ‖e‖) * m =
      c * ‖t‖ * ((m * ‖e‖) / ((m + 1) * (‖e‖ + 1))) := by
    field_simp
  rw [h1]
  refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
  nlinarith [norm_nonneg e]

theorem IsTest.hasDerivAt {φ : E → ℝ} (h : IsTest φ) (hρ : Density ρ b L) (e : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => hρ.T (t • e) ((h.memLp hρ).toLp φ))
      (hρ.T (s • e) (dir ρ e ((h.memLp_grad hρ).toLp (∇ φ)))) s := by
  have h0 : HasDerivAt (fun t : ℝ => hρ.T (t • e) ((h.memLp hρ).toLp φ))
      (dir ρ e ((h.memLp_grad hρ).toLp (∇ φ))) (s - s) := by
    rw [sub_self]
    exact h.hasDerivAt_zero hρ e
  have h1 := (hρ.T (F := ℝ) (s • e)).hasFDerivAt.comp_hasDerivAt s (h0.comp_sub_const s s)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply]
  rw [hρ.T_T, ← add_smul, add_sub_cancel]

theorem norm_T_sub_le (hρ : Density ρ b L) (h : E) {z : Pair ρ} (hz : z ∈ sob ρ) :
    ‖hρ.T h z.fst - z.fst‖ ≤ Real.exp (L * ‖h‖) * ‖h‖ * ‖z.snd‖ := by
  refine sob_induction hρ (p := fun z => ‖hρ.T h z.fst - z.fst‖ ≤
    Real.exp (L * ‖h‖) * ‖h‖ * ‖z.snd‖) ?_ ?_ hz
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro φ hφ
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => hρ.T (t • h) ((hφ.memLp hρ).toLp φ))
    (C := Real.exp (L * ‖h‖) * ‖h‖ * ‖(hφ.memLp_grad hρ).toLp (∇ φ)‖)
    (fun s _ => (hφ.hasDerivAt hρ h s).hasDerivWithinAt) (by
      intro s hs
      refine (hρ.norm_T_le _ _).trans ?_
      rw [mul_assoc]
      gcongr
      · exact hρ.nonneg
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
      · exact norm_dir_le _ _)
  have h0 : hρ.T 0 ((hφ.memLp hρ).toLp φ) = (hφ.memLp hρ).toLp φ := by
    apply Lp.ext
    filter_upwards [hρ.coeFn_T 0 ((hφ.memLp hρ).toLp φ)] with x hx
    rw [hx, add_zero]
  simp only [one_smul, zero_smul, h0] at hm
  exact hm

theorem norm_snd_le' (z : Pair ρ) : ‖z.snd‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Difference quotients of Sobolev pairs converge to the directional derivative. -/
theorem tendsto_quotient (hρ : Density ρ b L) (e : E) {z : Pair ρ} (hz : z ∈ sob ρ) :
    Tendsto (fun t : ℝ => t⁻¹ • (hρ.T (t • e) z.fst - z.fst)) (𝓝[>] 0) (𝓝 (dir ρ e z.snd)) := by
  let M := Real.exp (L * ‖e‖) * ‖e‖ + ‖e‖
  have hM : 0 ≤ M := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.mp
    (show z ∈ closure (testSpace ρ : Set (Pair ρ)) from hz) (ε / (2 * (M + 1))) (by positivity)
  obtain ⟨φ, hφ, rfl⟩ := (mem_testSpace hρ).mp hw
  have hlim := (hφ.hasDerivAt_zero hρ e).tendsto_slope_zero_right
  have h0 (f : Lp ℝ 2 (wm ρ)) : hρ.T 0 f = f := by
    apply Lp.ext
    filter_upwards [hρ.coeFn_T 0 f] with x hx
    rw [hx, add_zero]
  simp only [zero_add, zero_smul, h0] at hlim
  have hsnd : ‖(z - hφ.jet hρ).snd‖ ≤ ε / (2 * (M + 1)) := by
    refine (norm_snd_le' _).trans ?_
    rw [← dist_eq_norm]
    exact hd.le
  have hmem : z - hφ.jet hρ ∈ sob ρ :=
    (sob ρ).sub_mem hz ((testSpace ρ).le_topologicalClosure (hφ.jet_mem hρ))
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h1 h2 h3
  change 0 < t at h2
  change t < 1 at h3
  have h4 := norm_T_sub_le hρ (t • e) hmem
  have h5 : ‖t⁻¹ • (hρ.T (t • e) (z - hφ.jet hρ).fst - (z - hφ.jet hρ).fst) -
      dir ρ e (z - hφ.jet hρ).snd‖ ≤ M * ‖(z - hφ.jet hρ).snd‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (norm_dir_le _ _)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h2, inv_mul_le_iff₀ h2]
    refine h4.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
    calc _ ≤ Real.exp (L * ‖e‖) * (t * ‖e‖) * ‖(z - hφ.jet hρ).snd‖ := by
          gcongr
          · exact hρ.nonneg
          · exact mul_le_of_le_one_left (norm_nonneg _) h3.le
      _ = _ := by ring
  have h6 : M * ‖(z - hφ.jet hρ).snd‖ < ε / 2 := by
    calc _ ≤ M * (ε / (2 * (M + 1))) := by gcongr
      _ < _ := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  rw [dist_eq_norm]
  rw [dist_eq_norm] at h1
  have h7 : t⁻¹ • (hρ.T (t • e) z.fst - z.fst) - dir ρ e z.snd =
      (t⁻¹ • (hρ.T (t • e) (z - hφ.jet hρ).fst - (z - hφ.jet hρ).fst) -
        dir ρ e (z - hφ.jet hρ).snd) +
      (t⁻¹ • (hρ.T (t • e) ((hφ.memLp hρ).toLp φ) - (hφ.memLp hρ).toLp φ) -
        dir ρ e ((hφ.memLp_grad hρ).toLp (∇ φ))) := by
    have e1 : (z - hφ.jet hρ).fst = z.fst - (hφ.memLp hρ).toLp φ := rfl
    have e2 : (z - hφ.jet hρ).snd = z.snd - (hφ.memLp_grad hρ).toLp (∇ φ) := rfl
    rw [e1, e2]
    simp only [map_sub, smul_sub]
    abel
  rw [h7]
  exact (norm_add_le _ _).trans_lt (by linarith)

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_shift (φ : E → ℝ) (h x : E) : ∇ (fun x => φ (x + h)) x = ∇ φ (x + h) := by
  rw [gradient, gradient, fderiv_comp_add_right]

theorem IsTest.shift {φ : E → ℝ} (hφ : IsTest φ) (h : E) : IsTest fun x => φ (x + h) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight h)⟩

/-- Translation acts on Sobolev pairs. -/
theorem shift_mem (hρ : Density ρ b L) (h : E) {z : Pair ρ} (hz : z ∈ sob ρ) :
    (WithLp.toLp 2 (hρ.T h z.fst, hρ.T h z.snd) : Pair ρ) ∈ sob ρ := by
  refine sob_induction hρ (p := fun z => (WithLp.toLp 2 (hρ.T h z.fst, hρ.T h z.snd) : Pair ρ)
    ∈ sob ρ) ?_ ?_ hz
  · refine IsClosed.preimage ?_ (testSpace ρ).isClosed_topologicalClosure
    fun_prop
  intro φ hφ
  apply (testSpace ρ).le_topologicalClosure
  refine ⟨fun x => φ (x + h), hφ.shift h, ?_, ?_⟩
  · change hρ.T h ((hφ.memLp hρ).toLp φ) =ᵐ[wm ρ] _
    filter_upwards [hρ.coeFn_T h ((hφ.memLp hρ).toLp φ),
      hρ.ae_shift h (fun y => (hφ.memLp hρ).toLp φ y = φ y) (hφ.memLp hρ).coeFn_toLp] with x h1 h2
    rw [h1, h2]
  · change hρ.T h ((hφ.memLp_grad hρ).toLp (∇ φ)) =ᵐ[wm ρ] _
    filter_upwards [hρ.coeFn_T h ((hφ.memLp_grad hρ).toLp (∇ φ)),
      hρ.ae_shift h (fun y => (hφ.memLp_grad hρ).toLp (∇ φ) y = ∇ φ y)
        (hφ.memLp_grad hρ).coeFn_toLp] with x h1 h2
    rw [h1, h2, grad_shift]

/-- A function invariant under every translation is almost everywhere constant. -/
theorem const_of_shift (hρ : Density ρ b L) (f : Lp ℝ 2 (wm ρ)) (h : ∀ v, hρ.T v f = f) :
    ∃ c : ℝ, ∀ᵐ x ∂wm ρ, f x = c := by
  obtain ⟨g, hg, hfg⟩ := (Lp.aestronglyMeasurable f)
  have hs (v : E) : ∀ᵐ x : E, g (x + v) = g x := by
    apply hρ.ae_iff.mp
    filter_upwards [hρ.coeFn_T v f, hρ.ae_shift v (fun y => f y = g y) hfg, hfg] with x h1 h2 h3
    rw [← h2, ← h1, h v, h3]
  have hm : MeasurableSet {p : E × E | g (p.2 + p.1) = g p.2} :=
    measurableSet_eq_fun (hg.measurable.comp (measurable_snd.add measurable_fst))
      (hg.measurable.comp measurable_snd)
  have hp : ∀ᵐ p : E × E ∂(volume.prod volume), g (p.2 + p.1) = g p.2 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr (Eventually.of_forall hs)
  have hq : ∀ᵐ x : E, ∀ᵐ v : E, g (x + v) = g x := by
    exact (Measure.ae_ae_comm (μ := (volume : Measure E)) (ν := (volume : Measure E))
      (p := fun v x => g (x + v) = g x) hm).mp (Eventually.of_forall hs)
  obtain ⟨x, hx⟩ := hq.exists
  refine ⟨g x, ?_⟩
  have hy : ∀ᵐ y : E, g y = g x := by
    have h2 := (measurePreserving_add_left (volume : Measure E) (-x)).quasiMeasurePreserving.ae hx
    filter_upwards [h2] with y hy
    rwa [add_neg_cancel_left] at hy
  filter_upwards [hfg, hρ.ae_iff.mpr hy] with y h1 h2
  rw [h1, h2]

theorem const_of_grad_zero (hρ : Density ρ b L) {z : Pair ρ} (hz : z ∈ sob ρ) (h : z.snd = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂wm ρ, z.fst x = c := by
  refine const_of_shift hρ z.fst fun v => ?_
  have := norm_T_sub_le hρ v hz
  rw [h, norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end ReflectedFiber.SquareReflection.Weighted
