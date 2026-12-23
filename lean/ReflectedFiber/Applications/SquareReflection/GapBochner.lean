/- A Bochner estimate by difference quotients, and the resulting spectral gap. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapSobolev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : E → ℝ} {b : E → E} {L : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of a translated test after compensating the change of density. -/
theorem hasGradientAt_compensated (ρ φ : E → ℝ) (b : E → E) (h y : E) (g : E)
    (h0 : ρ y ≠ 0) (h1 : HasGradientAt ρ (-(ρ y • b y)) y)
    (h2 : HasGradientAt ρ (-(ρ (y - h) • b (y - h))) (y - h))
    (h3 : HasGradientAt φ g (y - h)) :
    HasGradientAt (fun y => ρ (y - h) * φ (y - h) * (ρ y)⁻¹)
      ((ρ (y - h) * (ρ y)⁻¹) • (g + φ (y - h) • (b y - b (y - h)))) y := by
  have hs : HasFDerivAt (fun y : E => y - h) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const h
  have e2 := h2.hasFDerivAt.comp y hs
  have e3 := h3.hasFDerivAt.comp y hs
  have e1 := (hasDerivAt_inv h0).hasFDerivAt.comp y h1.hasFDerivAt
  have e := (e2.mul e3).mul e1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine e.congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, inner_neg_left, real_inner_smul_left, inner_add_left, inner_sub_left, Pi.mul_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  field_simp
  ring

/-- The weak equation after a translation. The change of drift is a zeroth-order term. -/
theorem weak_shift (hρ : Density ρ b L) {u : Lp E 2 (wm ρ)} {v : Lp ℝ 2 (wm ρ)}
    (hw : ∀ z ∈ sob ρ, ⟪u, z.snd⟫ = ⟪v, z.fst⟫) (h : E) (C : ℝ)
    (hG : Continuous fun x => b (x + h) - b x) (hC : ∀ x, ‖b (x + h) - b x‖ ≤ C)
    {z : Pair ρ} (hz : z ∈ sob ρ) :
    ⟪hρ.T h u, z.snd + mul (wm ρ) (fun x => b (x + h) - b x) hG C hC z.fst⟫ =
      ⟪hρ.T h v, z.fst⟫ := by
  refine sob_induction hρ (p := fun z => ⟪hρ.T h u, z.snd +
    mul (wm ρ) (fun x => b (x + h) - b x) hG C hC z.fst⟫ = ⟪hρ.T h v, z.fst⟫) ?_ ?_ hz
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  intro φ hφ
  let χ := fun y => ρ (y - h) * φ (y - h) * (ρ y)⁻¹
  have hgrad (y : E) := hasGradientAt_compensated ρ φ b h y (∇ φ (y - h)) (hρ.pos y).ne'
    (hρ.grad y) (hρ.grad _) (hφ.differentiable _).hasGradientAt
  have hsm : ContDiff ℝ 1 fun y : E => y - h := contDiff_id.sub contDiff_const
  have hχ : IsTest χ := by
    refine ⟨((hρ.smooth.comp hsm).mul (hφ.1.comp hsm)).mul
      (hρ.smooth.inv fun x => (hρ.pos x).ne'), ?_⟩
    have hs : HasCompactSupport fun y => φ (y - h) := by
      simpa only [sub_eq_add_neg] using (hφ.shift (-h)).2
    exact (hs.mul_left (f := fun y => ρ (y - h))).mul_right (f' := fun y => (ρ y)⁻¹)
  have hk := hw _ ((testSpace ρ).le_topologicalClosure (hχ.jet_mem hρ))
  rw [L2.inner_def, L2.inner_def, hρ.integral_eq, hρ.integral_eq] at hk ⊢
  have e1 : (∫ x, ρ x * ⟪hρ.T h u x, ((hφ.jet hρ).snd +
        mul (wm ρ) (fun x => b (x + h) - b x) hG C hC (hφ.jet hρ).fst : Lp E 2 (wm ρ)) x⟫) =
      ∫ x, ρ x * ⟪u (x + h), ∇ φ x + φ x • (b (x + h) - b x)⟫ := by
    apply integral_congr_ae
    apply hρ.ae_iff.mp
    filter_upwards [hρ.coeFn_T h u, Lp.coeFn_add (hφ.jet hρ).snd
        (mul (wm ρ) (fun x => b (x + h) - b x) hG C hC (hφ.jet hρ).fst),
      coeFn_mul (wm ρ) (fun x => b (x + h) - b x) hG C hC (hφ.jet hρ).fst,
      (hφ.memLp hρ).coeFn_toLp, (hφ.memLp_grad hρ).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3]
    change _ * ⟪_, (hφ.memLp_grad hρ).toLp (∇ φ) x + (hφ.memLp hρ).toLp φ x • _⟫ = _
    rw [h4, h5]
  have e2 : (∫ x, ρ x * ⟪hρ.T h v x, (hφ.jet hρ).fst x⟫) = ∫ x, ρ x * ⟪v (x + h), φ x⟫ := by
    apply integral_congr_ae
    apply hρ.ae_iff.mp
    filter_upwards [hρ.coeFn_T h v, (hφ.memLp hρ).coeFn_toLp] with x h1 h2
    rw [h1]
    change _ * ⟪_, (hφ.memLp hρ).toLp φ x⟫ = _
    rw [h2]
  have e3 : (∫ x, ρ x * ⟪u x, (hχ.jet hρ).snd x⟫) =
      ∫ x, ρ (x - h) * ⟪u (x - h + h), ∇ φ (x - h) + φ (x - h) • (b (x - h + h) - b (x - h))⟫ := by
    apply integral_congr_ae
    apply hρ.ae_iff.mp
    filter_upwards [(hχ.memLp_grad hρ).coeFn_toLp] with x h1
    change _ * ⟪_, (hχ.memLp_grad hρ).toLp (∇ χ) x⟫ = _
    rw [h1, (hgrad x).gradient, real_inner_smul_right, sub_add_cancel]
    have := (hρ.pos x).ne'
    field_simp
  have e4 : (∫ x, ρ x * ⟪v x, (hχ.jet hρ).fst x⟫) =
      ∫ x, ρ (x - h) * ⟪v (x - h + h), φ (x - h)⟫ := by
    apply integral_congr_ae
    apply hρ.ae_iff.mp
    filter_upwards [(hχ.memLp hρ).coeFn_toLp] with x h1
    change _ * ⟪_, (hχ.memLp hρ).toLp χ x⟫ = _
    rw [h1, sub_add_cancel]
    simp only [χ, RCLike.inner_apply, conj_trivial]
    have := (hρ.pos x).ne'
    field_simp
  rw [e3, e4, integral_sub_right_eq_self
      (fun x => ρ x * ⟪u (x + h), ∇ φ x + φ x • (b (x + h) - b x)⟫),
    integral_sub_right_eq_self (fun x => ρ x * ⟪v (x + h), φ x⟫)] at hk
  rw [e1, e2, hk]

/-- Strong continuity of translations on scalar functions. -/
theorem tendsto_T (hρ : Density ρ b L) (e : E) (f : Lp ℝ 2 (wm ρ)) :
    Tendsto (fun t : ℝ => hρ.T (t • e) f) (𝓝[>] 0) (𝓝 f) := by
  have := hρ.locallyFinite
  let M := Real.exp (L * ‖e‖)
  have hM : 0 < M := Real.exp_pos _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hd, φ, hg, hφc, hφ⟩ := Metric.dense_iff.mp
    (Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := wm ρ) (p := 2) (by norm_num)) f
    (ε / (2 * (M + 1))) (by positivity)
  have ht : IsTest φ := ⟨hφ.of_le (by simp), hφc⟩
  have hgj : g = (ht.jet hρ).fst := Lp.ext (hg.trans (ht.memLp hρ).coeFn_toLp.symm)
  have hj := (testSpace ρ).le_topologicalClosure (ht.jet_mem hρ)
  have hlim : Tendsto (fun t : ℝ => M * (t * ‖e‖) * ‖(ht.jet hρ).snd‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => M * (t * ‖e‖) * ‖(ht.jet hρ).snd‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.mem_ball, dist_eq_norm] at hd
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)),
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t h1 h2 h3
  change 0 < t at h2
  change t < 1 at h3
  have hte : ‖t • e‖ = t * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
  have hexp : Real.exp (L * ‖t • e‖) ≤ M := by
    rw [hte]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h3.le) hρ.nonneg
  have h4 := norm_T_sub_le hρ (t • e) hj
  rw [← hgj] at h4
  have h5 : ‖hρ.T (t • e) (f - g)‖ ≤ M * ‖g - f‖ := by
    rw [norm_sub_rev g f]
    exact (hρ.norm_T_le _ _).trans (by gcongr)
  have h6 : ‖hρ.T (t • e) g - g‖ < ε / 2 := by
    refine h4.trans_lt (lt_of_le_of_lt ?_ h1)
    rw [hte] at hexp ⊢
    gcongr
  have h7 : (M + 1) * ‖g - f‖ < ε / 2 := by
    calc _ < (M + 1) * (ε / (2 * (M + 1))) := by gcongr
      _ = _ := by field_simp
  rw [dist_eq_norm]
  have h8 : hρ.T (t • e) f - f = hρ.T (t • e) (f - g) + (hρ.T (t • e) g - g) + (g - f) := by
    rw [map_sub]; abel
  rw [h8]
  refine (norm_add_le _ _).trans_lt ?_
  have := norm_add_le (hρ.T (t • e) (f - g)) (hρ.T (t • e) g - g)
  linarith

/-- The second derivative of the potential is diagonal in a Parseval frame. -/
structure Hessian {ι : Type*} [Fintype ι] (b : E → E) (e : ι → E) (q : ι → E → ℝ) (Q : ℝ) :
    Prop where
  parseval : ∀ w, ∑ c, ⟪e c, w⟫ • e c = w
  cont : ∀ c, Continuous (q c)
  le : ∀ c x, ‖q c x‖ ≤ Q
  bound : ∀ v, ∃ C, ∀ x, ‖b (x + v) - b x‖ ≤ C
  deriv : ∀ i, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
    ‖t⁻¹ • (b (x + t • e i) - b x) - ∑ c, (q c x * ⟪e c, e i⟫) • e c‖ ≤ ε

variable {ι : Type*} [Fintype ι] {e : ι → E} {q : ι → E → ℝ} {Q : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Hessian.sum_inner (h : Hessian b e q Q) (v w : E) :
    ∑ c, ⟪e c, v⟫ * ⟪e c, w⟫ = ⟪v, w⟫ := by
  conv_rhs => rw [← h.parseval v]
  rw [_root_.sum_inner]
  simp_rw [real_inner_smul_left]

theorem Hessian.sum_dir (h : Hessian b e q Q) (f g : Lp E 2 (wm ρ)) :
    ∑ c, ⟪dir ρ (e c) f, dir ρ (e c) g⟫ = ⟪f, g⟫ := by
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun c _ => L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun c => coeFn_dir (e c) f,
    ae_all_iff.mpr fun c => coeFn_dir (e c) g] with x h1 h2
  simp_rw [h1, h2, RCLike.inner_apply, conj_trivial]
  rw [← h.sum_inner]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- The matrix column of the second derivative. -/
def column (e : ι → E) (q : ι → E → ℝ) (i : ι) (x : E) : E := ∑ c, (q c x * ⟪e c, e i⟫) • e c

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Hessian.column_cont (h : Hessian b e q Q) (i : ι) : Continuous (column e q i) :=
  continuous_finsetSum _ fun c _ => ((h.cont c).mul continuous_const).smul continuous_const

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Hessian.column_le (h : Hessian b e q Q) (i : ι) (x : E) :
    ‖column e q i x‖ ≤ ∑ c, Q * ‖⟪e c, e i⟫‖ * ‖e c‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_smul, norm_mul]
  gcongr
  exact h.le c x

theorem inner_column (h : Hessian b e q Q) (i : ι) (g : Lp E 2 (wm ρ)) (f : Lp ℝ 2 (wm ρ)) :
    ⟪g, mul (wm ρ) (column e q i) (h.column_cont i) _ (h.column_le i) f⟫ =
      ∑ c, ⟪e c, e i⟫ * ⟪dir ρ (e c) g, mul (wm ρ) (q c) (h.cont c) Q (h.le c) f⟫ := by
  have hc (c : ι) : ⟪e c, e i⟫ * ⟪dir ρ (e c) g, mul (wm ρ) (q c) (h.cont c) Q (h.le c) f⟫ =
      ∫ x, ⟪e c, e i⟫ * ⟪dir ρ (e c) g x, mul (wm ρ) (q c) (h.cont c) Q (h.le c) f x⟫ ∂wm ρ := by
    rw [L2.inner_def, integral_const_mul]
  rw [Finset.sum_congr rfl fun c _ => hc c, L2.inner_def,
    ← integral_finsetSum _ (fun c _ => (L2.integrable_inner _ _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun c => coeFn_dir (e c) g,
    ae_all_iff.mpr fun c => coeFn_mul (wm ρ) (q c) (h.cont c) Q (h.le c) f,
    coeFn_mul (wm ρ) (column e q i) (h.column_cont i) _ (h.column_le i) f] with x h1 h2 h3
  rw [h3, column, real_inner_smul_right, _root_.inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h1, h2, real_inner_smul_right, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    real_inner_comm (e c) (g x)]
  ring

/-- A Hardy inequality with the diagonal curvature term for one frame vector. -/
def Hardy (ρ : E → ℝ) (q : E → ℝ) (C : ℝ) : Prop :=
  ∀ φ, IsTest φ → ∫ x, φ x ^ 2 ∂wm ρ ≤
    C * ((∫ x, ‖∇ φ x‖ ^ 2 ∂wm ρ) + ∫ x, q x * φ x ^ 2 ∂wm ρ)

theorem Hardy.sob (hρ : Density ρ b L) {q : E → ℝ} {C : ℝ} (hq : Continuous q)
    (hQ : ∀ x, ‖q x‖ ≤ Q) (h : Hardy ρ q C) {z : Pair ρ} (hz : z ∈ sob ρ) :
    ⟪z.fst, z.fst⟫ ≤ C * (⟪z.snd, z.snd⟫ + ⟪z.fst, mul (wm ρ) q hq Q hQ z.fst⟫) := by
  refine sob_induction hρ (p := fun z => ⟪z.fst, z.fst⟫ ≤
    C * (⟪z.snd, z.snd⟫ + ⟪z.fst, mul (wm ρ) q hq Q hQ z.fst⟫)) ?_ ?_ hz
  · exact isClosed_le (by fun_prop) (by fun_prop)
  intro φ hφ
  convert h φ hφ using 1
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hφ.memLp hρ).coeFn_toLp] with x h1
    change ⟪(hφ.memLp hρ).toLp φ x, (hφ.memLp hρ).toLp φ x⟫ = _
    rw [h1, RCLike.inner_apply, conj_trivial, sq]
  · congr 2
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hφ.memLp_grad hρ).coeFn_toLp] with x h1
      change ⟪(hφ.memLp_grad hρ).toLp (∇ φ) x, (hφ.memLp_grad hρ).toLp (∇ φ) x⟫ = _
      rw [h1, real_inner_self_eq_norm_sq]
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hφ.memLp hρ).coeFn_toLp,
        coeFn_mul (wm ρ) q hq Q hQ ((hφ.memLp hρ).toLp φ)] with x h1 h2
      change ⟪(hφ.memLp hρ).toLp φ x, mul (wm ρ) q hq Q hQ ((hφ.memLp hρ).toLp φ) x⟫ = _
      rw [h2, h1, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring

theorem norm_scaled_mul_sub_le (G H : E → E) (hG : Continuous G) (hH : Continuous H) (C C' : ℝ)
    (hC : ∀ x, ‖G x‖ ≤ C) (hC' : ∀ x, ‖H x‖ ≤ C') (s ε : ℝ) (h : ∀ x, ‖s • G x - H x‖ ≤ ε)
    (f : Lp ℝ 2 (wm ρ)) :
    ‖s • mul (wm ρ) G hG C hC f - mul (wm ρ) H hH C' hC' f‖ ≤ ε * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (s • mul (wm ρ) G hG C hC f) (mul (wm ρ) H hH C' hC' f),
    Lp.coeFn_smul s (mul (wm ρ) G hG C hC f), coeFn_mul (wm ρ) G hG C hC f,
    coeFn_mul (wm ρ) H hH C' hC' f] with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_comm s, ← smul_sub, norm_smul, mul_comm]
  gcongr
  exact h x

/-- One coordinate of the Bochner estimate, obtained from difference quotients. -/
theorem coordinate_estimate (hρ : Density ρ b L) (hH : Hessian b e q Q) {C : ℝ}
    {u s : Pair ρ} (hu : u ∈ sob ρ) (hs : s ∈ sob ρ)
    (hw : ∀ z ∈ sob ρ, ⟪u.snd, z.snd⟫ = ⟪s.fst, z.fst⟫) (i : ι) (hi : Hardy ρ (q i) C) :
    ⟪dir ρ (e i) u.snd, dir ρ (e i) u.snd⟫ ≤
      C * (⟪dir ρ (e i) s.snd, dir ρ (e i) u.snd⟫ -
        ∑ c, ⟪e c, e i⟫ * ⟪dir ρ (e c) u.snd,
          mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) (dir ρ (e i) u.snd)⟫ +
        ⟪dir ρ (e i) u.snd,
          mul (wm ρ) (q i) (hH.cont i) Q (hH.le i) (dir ρ (e i) u.snd)⟫) := by
  let D := fun t : ℝ => t⁻¹ • (hρ.T (t • e i) u.fst - u.fst)
  let S := fun t : ℝ => t⁻¹ • (hρ.T (t • e i) s.fst - s.fst)
  let R := mul (wm ρ) (column e q i) (hH.column_cont i) _ (hH.column_le i)
  have hD : Tendsto D (𝓝[>] 0) (𝓝 (dir ρ (e i) u.snd)) := tendsto_quotient hρ (e i) hu
  have hS : Tendsto S (𝓝[>] 0) (𝓝 (dir ρ (e i) s.snd)) := tendsto_quotient hρ (e i) hs
  choose B hB using fun t : ℝ => hH.bound (t • e i)
  have hG (t : ℝ) : Continuous fun x => b (x + t • e i) - b x := by
    have := hρ.cont
    fun_prop
  let X := fun t : ℝ => t⁻¹ • mul (wm ρ) (fun x => b (x + t • e i) - b x) (hG t) (B t) (hB t) (D t)
  have hXR : Tendsto (fun t => X t - R (D t)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let N := ‖dir ρ (e i) u.snd‖ + 1
    have hN : 0 < N := by positivity
    filter_upwards [hH.deriv i (ε / (2 * N)) (by positivity),
      hD.norm.eventually (gt_mem_nhds (show ‖dir ρ (e i) u.snd‖ < N by simp [N]))] with t h1 h2
    rw [dist_zero_right]
    refine (norm_scaled_mul_sub_le _ _ (hG t) (hH.column_cont i) (B t) _ (hB t)
      (hH.column_le i) t⁻¹ _ h1 (D t)).trans_lt ?_
    calc _ ≤ ε / (2 * N) * N := by gcongr
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hXlim : Tendsto X (𝓝[>] 0) (𝓝 (R (dir ρ (e i) u.snd))) := by
    simpa using hXR.add ((R.continuous.tendsto _).comp hD)
  -- the energy of the quotient
  have hen (t : ℝ) (ht : 0 < t) :
      ⟪t⁻¹ • (hρ.T (t • e i) u.snd - u.snd), t⁻¹ • (hρ.T (t • e i) u.snd - u.snd)⟫ =
        ⟪S t, D t⟫ - ⟪hρ.T (t • e i) u.snd, X t⟫ := by
    let z : Pair ρ := t⁻¹ • ((WithLp.toLp 2 (hρ.T (t • e i) u.fst, hρ.T (t • e i) u.snd) : Pair ρ) - u)
    have hz : z ∈ sob ρ := (sob ρ).smul_mem _ ((sob ρ).sub_mem (shift_mem hρ _ hu) hu)
    have h1 := weak_shift hρ hw (t • e i) (B t) (hG t) (hB t) hz
    have h2 := hw z hz
    rw [inner_add_right] at h1
    have hz1 : z.fst = D t := rfl
    have hz2 : z.snd = t⁻¹ • (hρ.T (t • e i) u.snd - u.snd) := rfl
    rw [hz1] at h1 h2
    rw [← hz2]
    have h3 : ⟪z.snd, z.snd⟫ = t⁻¹ * (⟪hρ.T (t • e i) u.snd, z.snd⟫ - ⟪u.snd, z.snd⟫) := by
      conv_lhs => rw [hz2, real_inner_smul_left, inner_sub_left, ← hz2]
    rw [h3, h2, eq_sub_of_add_eq h1]
    simp only [S, X, real_inner_smul_left, real_inner_smul_right, inner_sub_left]
    ring
  have hHardy (t : ℝ) (ht : 0 < t) : ⟪D t, D t⟫ ≤ C * (⟪S t, D t⟫ -
      ⟪hρ.T (t • e i) u.snd, X t⟫ + ⟪D t, mul (wm ρ) (q i) (hH.cont i) Q (hH.le i) (D t)⟫) := by
    have hz : t⁻¹ • ((WithLp.toLp 2 (hρ.T (t • e i) u.fst, hρ.T (t • e i) u.snd) : Pair ρ) - u) ∈
        sob ρ := (sob ρ).smul_mem _ ((sob ρ).sub_mem (shift_mem hρ _ hu) hu)
    have h := hi.sob hρ (hH.cont i) (hH.le i) hz
    rw [← hen t ht]
    exact h
  have hpair : Tendsto (fun t : ℝ => ⟪hρ.T (t • e i) u.snd, X t⟫) (𝓝[>] 0)
      (𝓝 (∑ c, ⟪e c, e i⟫ * ⟪dir ρ (e c) u.snd,
        mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) (dir ρ (e i) u.snd)⟫)) := by
    have h1 : Tendsto (fun t : ℝ => ⟪hρ.T (t • e i) u.snd, R (D t)⟫) (𝓝[>] 0)
        (𝓝 (∑ c, ⟪e c, e i⟫ * ⟪dir ρ (e c) u.snd,
          mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) (dir ρ (e i) u.snd)⟫)) := by
      simp only [R, inner_column hH]
      refine tendsto_finsetSum _ fun c _ => Tendsto.const_mul _ ?_
      simp only [dir_T]
      exact (tendsto_T hρ (e i) _).inner
        (((mul (wm ρ) (q c) (hH.cont c) Q (hH.le c)).continuous.tendsto _).comp hD)
    have h2 : Tendsto (fun t : ℝ => ⟪hρ.T (t • e i) u.snd, X t - R (D t)⟫) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun t : ℝ => Real.exp (L * ‖e i‖) * ‖u.snd‖ * ‖X t - R (D t)‖)
          (𝓝[>] 0) (𝓝 0) := by simpa using hXR.norm.const_mul (Real.exp (L * ‖e i‖) * ‖u.snd‖)
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t h2 h3
      change 0 < t at h2
      change t < 1 at h3
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      refine (hρ.norm_T_le _ _).trans ?_
      gcongr
      · exact hρ.nonneg
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2]
        exact mul_le_of_le_one_left (norm_nonneg _) h3.le
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun t => ?_
    rw [← inner_add_right, add_sub_cancel]
  refine le_of_tendsto_of_tendsto (hD.inner hD)
    ((((hS.inner hD).sub hpair).add (hD.inner
      (((mul (wm ρ) (q i) (hH.cont i) Q (hH.le i)).continuous.tendsto _).comp hD))).const_mul C) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hHardy t ht

/-- Bochner estimate: the gradient is controlled by the generator. -/
theorem bochner (hρ : Density ρ b L) (hH : Hessian b e q Q) {C : ℝ}
    (hi : ∀ i, Hardy ρ (q i) C) {u s : Pair ρ} (hu : u ∈ sob ρ) (hs : s ∈ sob ρ)
    (hw : ∀ z ∈ sob ρ, ⟪u.snd, z.snd⟫ = ⟪s.fst, z.fst⟫) :
    ⟪u.snd, u.snd⟫ ≤ C * ⟪s.fst, s.fst⟫ := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    coordinate_estimate hρ hH hu hs hw i (hi i)
  rw [hH.sum_dir, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hH.sum_dir,
    Finset.sum_comm] at h
  have hd (c : ι) : ∑ i, ⟪e c, e i⟫ • dir ρ (e i) u.snd = dir ρ (e c) u.snd := by
    apply Lp.ext
    have hae : ∀ᵐ x ∂wm ρ, (∑ i, ⟪e c, e i⟫ • dir ρ (e i) u.snd : Lp ℝ 2 (wm ρ)) x =
        ∑ i, (⟪e c, e i⟫ • dir ρ (e i) u.snd : Lp ℝ 2 (wm ρ)) x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun i => ⟪e c, e i⟫ • dir ρ (e i) u.snd)] with x hx
      rw [hx, Finset.sum_apply]
    filter_upwards [hae, ae_all_iff.mpr fun i => Lp.coeFn_smul ⟪e c, e i⟫ (dir ρ (e i) u.snd),
      ae_all_iff.mpr fun i => coeFn_dir (e i) u.snd] with x h1 h2 h3
    rw [h1, h3 c, ← hH.sum_inner (e c)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2, Pi.smul_apply, h3, smul_eq_mul, real_inner_comm]
  have hc (c : ι) : ∑ i, ⟪e c, e i⟫ * ⟪dir ρ (e c) u.snd,
      mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) (dir ρ (e i) u.snd)⟫ =
      ⟪dir ρ (e c) u.snd, mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) (dir ρ (e c) u.snd)⟫ := by
    have h1 := congrArg (fun f => ⟪dir ρ (e c) u.snd,
      mul (wm ρ) (q c) (hH.cont c) Q (hH.le c) f⟫) (hd c)
    simpa only [map_sum, map_smul, _root_.inner_sum, real_inner_smul_right] using h1
  rw [Finset.sum_congr rfl fun c _ => hc c, sub_add_cancel] at h
  rwa [show ⟪s.snd, u.snd⟫ = ⟪s.fst, s.fst⟫ from (real_inner_comm _ _).trans (hw s hs)] at h

instance (ρ : E → ℝ) : CompleteSpace (sob ρ) :=
  (testSpace ρ).isClosed_topologicalClosure.completeSpace_coe

/-- The resolvent pair: the projection of `(f, 0)` onto the Sobolev space. -/
def res (ρ : E → ℝ) (f : Lp ℝ 2 (wm ρ)) : Pair ρ :=
  (sob ρ).starProjection (WithLp.toLp 2 (f, 0))

theorem res_mem (f : Lp ℝ 2 (wm ρ)) : res ρ f ∈ sob ρ := (sob ρ).starProjection_apply_mem _

theorem res_inner (f : Lp ℝ 2 (wm ρ)) {z : Pair ρ} (hz : z ∈ sob ρ) :
    ⟪(res ρ f).fst, z.fst⟫ + ⟪(res ρ f).snd, z.snd⟫ = ⟪f, z.fst⟫ := by
  have h := (sob ρ).starProjection_inner_eq_zero (WithLp.toLp 2 (f, 0)) z hz
  rw [inner_sub_left, sub_eq_zero, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  change ⟪f, z.fst⟫ + ⟪(0 : Lp E 2 (wm ρ)), z.snd⟫ = _ at h
  rw [inner_zero_left, add_zero] at h
  exact h.symm

/-- The bounded part of the generator, `f - (1 - L)⁻¹ f`. -/
def gen (ρ : E → ℝ) (f : Lp ℝ 2 (wm ρ)) : Lp ℝ 2 (wm ρ) := f - (res ρ f).fst

theorem gen_weak (f : Lp ℝ 2 (wm ρ)) {z : Pair ρ} (hz : z ∈ sob ρ) :
    ⟪(res ρ f).snd, z.snd⟫ = ⟪gen ρ f, z.fst⟫ := by
  rw [gen, inner_sub_left, ← res_inner f hz]
  ring

theorem gen_symm (f g : Lp ℝ 2 (wm ρ)) : ⟪gen ρ f, g⟫ = ⟪f, gen ρ g⟫ := by
  have h1 := res_inner f (res_mem g)
  have h2 := res_inner g (res_mem f)
  rw [gen, gen, inner_sub_left, inner_sub_right, ← h1, real_inner_comm g (res ρ f).fst, ← h2,
    real_inner_comm (res ρ f).fst, real_inner_comm (res ρ f).snd]

theorem res_add (f g : Lp ℝ 2 (wm ρ)) : res ρ (f + g) = res ρ f + res ρ g := by
  rw [res, res, res, ← map_add]
  congr 1
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl (add_zero (0 : Lp E 2 (wm ρ))).symm

theorem res_smul (c : ℝ) (f : Lp ℝ 2 (wm ρ)) : res ρ (c • f) = c • res ρ f := by
  rw [res, res, ← map_smul]
  congr 1
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext rfl (smul_zero c).symm

theorem gen_add (f g : Lp ℝ 2 (wm ρ)) : gen ρ (f + g) = gen ρ f + gen ρ g := by
  rw [gen, gen, gen, res_add]
  change f + g - ((res ρ f).fst + (res ρ g).fst) = _
  abel

theorem gen_smul (c : ℝ) (f : Lp ℝ 2 (wm ρ)) : gen ρ (c • f) = c • gen ρ f := by
  rw [gen, gen, res_smul, smul_sub]
  rfl

theorem gen_continuous : Continuous (gen ρ) := by
  unfold gen res
  have h : Continuous fun f : Lp ℝ 2 (wm ρ) =>
      (WithLp.toLp 2 (f, (0 : Lp E 2 (wm ρ))) : Pair ρ) := by fun_prop
  exact continuous_id.sub
    ((WithLp.prod_continuous_ofLp 2 _ _).fst.comp ((sob ρ).starProjection.continuous.comp h))

/-- Energy of the resolvent. -/
theorem res_energy (f : Lp ℝ 2 (wm ρ)) :
    ⟪(res ρ f).snd, (res ρ f).snd⟫ = ⟪gen ρ f, f⟫ - ⟪gen ρ f, gen ρ f⟫ := by
  rw [gen_weak f (res_mem f), ← inner_sub_right]
  congr 1
  rw [gen, sub_sub_cancel]

theorem gen_nonneg (f : Lp ℝ 2 (wm ρ)) : 0 ≤ ⟪gen ρ f, f⟫ := by
  have h1 := res_energy f
  have h2 : 0 ≤ ⟪(res ρ f).snd, (res ρ f).snd⟫ := real_inner_self_nonneg
  have h3 : 0 ≤ ⟪gen ρ f, gen ρ f⟫ := real_inner_self_nonneg
  linarith

/-- The Bochner bound extends to all square-integrable data. -/
theorem gen_le (hρ : Density ρ b L) (hH : Hessian b e q Q) {C : ℝ}
    (hi : ∀ i, Hardy ρ (q i) C) (f : Lp ℝ 2 (wm ρ)) :
    ⟪gen ρ f, f⟫ ≤ (1 + C) * ⟪gen ρ f, gen ρ f⟫ := by
  have := hρ.locallyFinite
  have hc : IsClosed {f : Lp ℝ 2 (wm ρ) | ⟪gen ρ f, f⟫ ≤ (1 + C) * ⟪gen ρ f, gen ρ f⟫} :=
    isClosed_le (gen_continuous.inner continuous_id)
      (continuous_const.mul (gen_continuous.inner gen_continuous))
  have hd := (Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := wm ρ) (p := 2) (by norm_num))
  refine closure_minimal ?_ hc (hd f)
  rintro g ⟨φ, hg, hφc, hφ⟩
  have ht : IsTest φ := ⟨hφ.of_le (by simp), hφc⟩
  have hgj : g = (ht.jet hρ).fst := Lp.ext (hg.trans (ht.memLp hρ).coeFn_toLp.symm)
  have hj := (testSpace ρ).le_topologicalClosure (ht.jet_mem hρ)
  have hs : ht.jet hρ - res ρ g ∈ sob ρ := (sob ρ).sub_mem hj (res_mem g)
  have hv : (ht.jet hρ - res ρ g).fst = gen ρ g := by
    exact congrArg (fun f => f - (res ρ g).fst) hgj.symm
  have h := bochner hρ hH hi (res_mem g) hs fun z hz => by rw [gen_weak g hz, hv]
  rw [hv, res_energy] at h
  change _ ≤ _
  linarith

theorem gen_range_le (hρ : Density ρ b L) (hH : Hessian b e q Q) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ i, Hardy ρ (q i) C) (w : Lp ℝ 2 (wm ρ)) :
    ⟪gen ρ w, gen ρ w⟫ ≤ (1 + C) * ⟪gen ρ (gen ρ w), gen ρ w⟫ := by
  have h1 := gen_le hρ hH hi w
  have h2 := gen_nonneg (w + (-(1 + C)) • gen ρ w)
  rw [gen_add, gen_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, gen_symm (gen ρ w) w] at h2
  have h3 : 0 < 1 + C := by linarith
  have h4 : (1 + C) * ⟪gen ρ w, gen ρ w⟫ ≤ (1 + C) * ((1 + C) * ⟪gen ρ (gen ρ w), gen ρ w⟫) := by
    linarith
  exact le_of_mul_le_mul_left h4 h3

/-- Spectral gap for the weighted measure, uniform in every parameter except the Hardy constant. -/
theorem exists_const_poincare (hρ : Density ρ b L) (hH : Hessian b e q Q) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ i, Hardy ρ (q i) C) {φ : E → ℝ} (hφ : IsTest φ) :
    ∃ c : ℝ, MemLp (fun x => φ x - c) 2 (wm ρ) ∧
      ∫ x, (φ x - c) ^ 2 ∂wm ρ ≤ (1 + C) * ∫ x, ‖∇ φ x‖ ^ 2 ∂wm ρ := by
  let G : Lp ℝ 2 (wm ρ) →ₗ[ℝ] Lp ℝ 2 (wm ρ) :=
    { toFun := gen ρ, map_add' := gen_add, map_smul' := gen_smul }
  let K : Submodule ℝ (Lp ℝ 2 (wm ρ)) := G.range.topologicalClosure
  have : CompleteSpace K := G.range.isClosed_topologicalClosure.completeSpace_coe
  let f := (hφ.jet hρ).fst
  let y := K.starProjection f
  let a := f - y
  have hy : y ∈ K := K.starProjection_apply_mem f
  have hyle : ⟪y, y⟫ ≤ (1 + C) * ⟪gen ρ y, y⟫ := by
    have hc : IsClosed {y : Lp ℝ 2 (wm ρ) | ⟪y, y⟫ ≤ (1 + C) * ⟪gen ρ y, y⟫} :=
      isClosed_le (continuous_id.inner continuous_id)
        (continuous_const.mul (gen_continuous.inner continuous_id))
    refine closure_minimal ?_ hc (show y ∈ closure (G.range : Set (Lp ℝ 2 (wm ρ))) from hy)
    rintro _ ⟨w, rfl⟩
    exact gen_range_le hρ hH hC hi w
  have ha : gen ρ a = 0 := by
    refine ext_inner_right ℝ fun w => ?_
    rw [gen_symm, inner_zero_left]
    exact K.starProjection_inner_eq_zero f _ (G.range.le_topologicalClosure ⟨w, rfl⟩)
  have hfa : f = a + y := (sub_add_cancel f y).symm
  have hge : ⟪gen ρ y, y⟫ = ⟪gen ρ f, f⟫ := by
    rw [hfa, gen_add, ha, zero_add, inner_add_right, gen_symm y a, ha, inner_zero_right, zero_add]
  have hj := (testSpace ρ).le_topologicalClosure (hφ.jet_mem hρ)
  have hfe : ⟪gen ρ f, f⟫ ≤ ⟪(hφ.jet hρ).snd, (hφ.jet hρ).snd⟫ := by
    have h1 := gen_weak f hj
    have h2 := res_energy f
    have h3 : 0 ≤ ⟪gen ρ f, gen ρ f⟫ := real_inner_self_nonneg
    have h4 : 0 ≤ ⟪(res ρ f).snd - (hφ.jet hρ).snd, (res ρ f).snd - (hφ.jet hρ).snd⟫ :=
      real_inner_self_nonneg
    rw [real_inner_sub_sub_self] at h4
    change ⟪_, _⟫ = ⟪gen ρ f, f⟫ at h1
    linarith
  -- the kernel consists of constants
  have hafst : (res ρ a).fst = a := (sub_eq_zero.mp ha).symm
  have hasnd : (res ρ a).snd = 0 := by
    have h := res_energy a
    rw [ha, inner_zero_left, inner_zero_left, sub_zero] at h
    exact inner_self_eq_zero.mp h
  obtain ⟨c, hc⟩ := const_of_grad_zero hρ (res_mem a) hasnd
  rw [hafst] at hc
  have hyc : y =ᵐ[wm ρ] fun x => φ x - c := by
    have : y = f - a := by simp [a]
    rw [this]
    filter_upwards [Lp.coeFn_sub f a, hc, (hφ.memLp hρ).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2]
    change (hφ.memLp hρ).toLp φ x - c = _
    rw [h3]
  refine ⟨c, (memLp_congr_ae hyc).mp (Lp.memLp y), ?_⟩
  have e1 : ⟪y, y⟫ = ∫ x, (φ x - c) ^ 2 ∂wm ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hyc] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have e2 : ⟪(hφ.jet hρ).snd, (hφ.jet hρ).snd⟫ = ∫ x, ‖∇ φ x‖ ^ 2 ∂wm ρ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hφ.memLp_grad hρ).coeFn_toLp] with x hx
    change ⟪(hφ.memLp_grad hρ).toLp (∇ φ) x, (hφ.memLp_grad hρ).toLp (∇ φ) x⟫ = _
    rw [hx, real_inner_self_eq_norm_sq]
  rw [← e1, ← e2]
  refine hyle.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [hge]
  exact hfe

end ReflectedFiber.SquareReflection.Weighted
