/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Gap.lean. Used with permission. -/
module

public import ReflectedFiber.Applications.SquareReflection.Base
public import ReflectedFiber.Applications.SquareReflection.Concavity
public import ReflectedFiber.Applications.SquareReflection.HeatAPI
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Order.Filter.ENNReal

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge MeasureTheory Filter Set
open scoped ENNReal Topology

theorem scaled_isotropic_cheeger (hK : IsotropicCheegerBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      ∃ c : ℝ, 0 < c ∧ c ≤ 4 ∧ CovOn k c ∧
        InverseCheegerLE ((relativeUniform k k).map (isotropicScale k c))
          (C * Real.sqrt (Real.log (d k))) := by
  obtain ⟨C, hC, hb⟩ := isotropic_relativeUniform_cheeger hK
  refine ⟨C, hC, fun k hk => ?_⟩
  have hp : 0 < k := by omega
  obtain ⟨v, _, _, hv, hc, hu⟩ :=
    scaled_covariance (show 2 ≤ k by omega) (bodySurvivalLogConcave hp)
  have hd : 2 ≤ d k := by
    unfold d
    nlinarith [show 2 ≤ k - 1 by omega]
  exact ⟨_, hc, hu, hv, hb k k _ hp (by positivity) hd (hv.isotropic hp hc)⟩


variable {k : ℕ} {μ : Measure (V k)} [IsProbabilityMeasure μ]

private def gapTail (μ : Measure (V k)) (f : V k → ℝ) (t : ℝ) :=
  μ {x | t < f x}

private theorem gapTail_meas (μ : Measure (V k)) (f : V k → ℝ) :
    Measurable (gapTail μ f) :=
  (show Antitone (gapTail μ f) from fun _ _ h =>
    measure_mono fun _ hx => lt_of_le_of_lt h hx).measurable

omit [IsProbabilityMeasure μ] in
private theorem gapTail_integral {f : V k → ℝ} (hf : Integrable f μ)
    (hp : ∀ x, 0 ≤ f x) :
    (∫⁻ t in Ioi (0 : ℝ), gapTail μ f t) = ENNReal.ofReal (∫ x, f x ∂μ) := by
  have hn : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  rw [ofReal_integral_eq_lintegral_ofReal hf hn,
    lintegral_eq_lintegral_meas_lt μ hn hf.aemeasurable]
  rfl

/-- Integrate the outer boundary inequality using a measurable upper envelope
for the increments of the level sets. -/
theorem gap_layer_bound {R : ℝ} (hr : 0 ≤ R) (h : InverseCheegerLE μ R)
    {f b : V k → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (hp : ∀ x, 0 ≤ f x) (hb : Integrable b μ) (hb0 : ∀ x, 0 ≤ b x)
    (half : μ {x | 0 < f x} ≤ μ {x | 0 < f x}ᶜ)
    (inc : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ, ∀ y, dist x y < ε →
      f y ≤ f x + ε * b x) :
    (∫ x, f x ∂μ) ≤ R * ∫ x, b x ∂μ := by
  let F := fun ε : ℝ => fun x => f x + ε * b x
  let D := fun ε t : ℝ => (ENNReal.ofReal ε)⁻¹ *
    (gapTail μ (F ε) t - gapTail μ f t)
  have hd (ε : ℝ) : Measurable (D ε) :=
    measurable_const.mul ((gapTail_meas μ (F ε)).sub (gapTail_meas μ f))
  have hl (t : ℝ) (ht : 0 < t) :
      gapTail μ f t ≤ ENNReal.ofReal R * liminf (fun ε => D ε t) (𝓝[>] 0) := by
    let A := {x | t < f x}
    have ha : MeasurableSet A := measurableSet_lt measurable_const hm
    have hs : A ⊆ {x | 0 < f x} := fun _ hx => ht.trans hx
    have hh := h A ha
    rw [min_eq_left ((measure_mono hs).trans (half.trans
      (measure_mono (compl_subset_compl.mpr hs))))] at hh
    refine hh.trans (mul_le_mul_right ?_ _)
    unfold outerBoundaryMass
    refine liminf_le_liminf ?_
    filter_upwards [inc, self_mem_nhdsWithin] with ε he he0
    change 0 < ε at he0
    have hsub : A ⊆ {x | t < F ε x} := fun x hx =>
      lt_of_lt_of_le hx (le_add_of_nonneg_right (mul_nonneg he0.le (hb0 x)))
    unfold D gapTail
    rw [← measure_sdiff hsub ha.nullMeasurableSet (measure_ne_top μ A), div_eq_mul_inv,
      mul_comm (ENNReal.ofReal ε)⁻¹]
    apply mul_le_mul_left
    apply measure_mono_ae
    filter_upwards [he] with x hx
    intro hmem
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hmem.1
    exact ⟨lt_of_lt_of_le hy (hx y hxy), hmem.2⟩
  have hu : liminf (fun ε => ∫⁻ t in Ioi (0 : ℝ), D ε t) (𝓝[>] 0) ≤
      ENNReal.ofReal (∫ x, b x ∂μ) := by
    apply liminf_le_of_le (by isBoundedDefault)
    intro z hz
    obtain ⟨ε, he, he0⟩ := (hz.and self_mem_nhdsWithin).exists
    change 0 < ε at he0
    refine he.trans ?_
    have hs : gapTail μ f ≤ gapTail μ (F ε) := fun t => measure_mono fun x hx =>
      lt_of_lt_of_le hx (le_add_of_nonneg_right (mul_nonneg he0.le (hb0 x)))
    have hn : ∀ x, 0 ≤ F ε x := fun x => add_nonneg (hp x) (mul_nonneg he0.le (hb0 x))
    have hfin : (∫⁻ t in Ioi (0 : ℝ), gapTail μ f t) ≠ ∞ := by
      rw [gapTail_integral hf hp]; exact ENNReal.ofReal_ne_top
    have hi : Integrable (F ε) μ := hf.add (hb.const_mul ε)
    unfold D
    rw [lintegral_const_mul _ (f := fun t => gapTail μ (F ε) t - gapTail μ f t) ((gapTail_meas μ _).sub (gapTail_meas μ _)),
      lintegral_sub (gapTail_meas μ f) hfin (Eventually.of_forall hs),
      gapTail_integral hi hn, gapTail_integral hf hp]
    unfold F
    rw [integral_add hf (hb.const_mul ε), integral_const_mul,
      ENNReal.ofReal_add (integral_nonneg hp) (mul_nonneg he0.le (integral_nonneg hb0)),
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul he0.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr he0).ne' ENNReal.ofReal_ne_top, one_mul]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr (integral_nonneg hb0))).mp
  rw [← gapTail_integral hf hp, ENNReal.ofReal_mul hr]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono hl)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right ((lintegral_liminf_le hd).trans hu) _

private theorem gap_half {A : Set (V k)} (ha : MeasurableSet A) :
    μ A ≤ μ Aᶜ ↔ μ A ≤ 1 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_two,
    ← prob_add_prob_compl (μ := μ) ha, ENNReal.add_le_add_iff_left (measure_ne_top μ A)]

private theorem gap_median {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {f : V k → ℝ} (hf : Continuous f) :
    ∃ m : ℝ, μ {x | f x < m} ≤ 1 / 2 ∧ μ {x | m < f x} ≤ 1 / 2 := by
  let S := {t : ℝ | μ {x | f x < t} ≤ 1 / 2}
  obtain ⟨a, ha⟩ := (hK.image hf).bddBelow
  obtain ⟨b, hb⟩ := (hK.image hf).bddAbove
  have hn : S.Nonempty := by
    refine ⟨a, ?_⟩
    have he : μ {x | f x < a} = 0 := by
      apply measure_mono_null (t := Kᶜ) _ (ae_iff.mp hk)
      exact fun x hx hmem => (not_lt.mpr (ha ⟨x, hmem, rfl⟩)) hx
    exact he.le.trans bot_le
  have hu : BddAbove S := by
    refine ⟨b, fun t ht => le_of_not_gt fun h => ?_⟩
    have he : μ {x | f x < t} = 1 := by
      apply (prob_compl_eq_zero_iff (measurableSet_lt hf.measurable measurable_const)).mp
      apply ae_iff.mp
      exact hk.mono fun x hx => lt_of_le_of_lt (hb ⟨x, hx, rfl⟩) h
    change μ {x | f x < t} ≤ 1 / 2 at ht
    rw [he, ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)] at ht
    norm_num at ht
  let m := sSup S
  refine ⟨m, ?_, ?_⟩
  · let A := fun q : {q : ℚ // (q : ℝ) < m} => {x | f x < (q.val : ℝ)}
    have he : {x | f x < m} = ⋃ q, A q := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hx
        exact ⟨⟨q,hq'⟩, hq⟩
      · rintro ⟨q,hq⟩
        exact lt_trans hq q.property
    have hd : Directed (· ⊆ ·) A := by
      intro i j
      rcases le_total i.val j.val with h | h
      · exact ⟨j, fun x hx => lt_of_lt_of_le hx (by exact_mod_cast h : (i.val : ℝ) ≤ j.val), Subset.rfl⟩
      · exact ⟨i, Subset.rfl, fun x hx => lt_of_lt_of_le hx (by exact_mod_cast h : (j.val : ℝ) ≤ i.val)⟩
    rw [he, hd.measure_iUnion]
    refine iSup_le fun q => ?_
    obtain ⟨t, ht, hqt⟩ := exists_lt_of_lt_csSup hn q.property
    exact (measure_mono (show A q ⊆ {x | f x < t} from fun x hx => lt_trans hx hqt)).trans ht
  · let A := fun q : {q : ℚ // m < (q : ℝ)} => {x | (q.val : ℝ) < f x}
    have he : {x | m < f x} = ⋃ q, A q := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hx
        exact ⟨⟨q,hq⟩, hq'⟩
      · rintro ⟨q,hq⟩
        exact lt_trans q.property hq
    have hd : Directed (· ⊆ ·) A := by
      intro i j
      rcases le_total i.val j.val with h | h
      · exact ⟨i, Subset.rfl, fun x hx => lt_of_le_of_lt (by exact_mod_cast h : (i.val : ℝ) ≤ j.val) hx⟩
      · exact ⟨j, fun x hx => lt_of_le_of_lt (by exact_mod_cast h : (j.val : ℝ) ≤ i.val) hx, Subset.rfl⟩
    rw [he, hd.measure_iUnion]
    refine iSup_le fun q => ?_
    let L := {x | f x < (q.val : ℝ)}
    have hm : MeasurableSet L := measurableSet_lt hf.measurable measurable_const
    have hl : ¬ μ L ≤ 1 / 2 := fun h => q.property.not_ge (le_csSup hu h)
    rw [← gap_half hm] at hl
    have hc := (gap_half (μ := μ) hm.compl).mp (by rw [compl_compl]; exact (not_le.mp hl).le)
    exact (measure_mono (show A q ⊆ Lᶜ from fun x hx hlt => lt_asymm (show (q.val : ℝ) < f x from hx) hlt)).trans hc

private theorem gap_cont_int {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {f : V k → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact hK
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hk] at hi

private theorem gap_L1 {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {R : ℝ} (hr : 0 ≤ R) (h : InverseCheegerLE μ R)
    {f : V k → ℝ} {g : V k → V k} (hf : SmoothGradient f g)
    (hp : ∀ x, 0 ≤ f x) (half : μ {x | 0 < f x} ≤ 1 / 2) :
    (∫ x, f x ∂μ) ≤ R * ∫ x, ‖g x‖ ∂μ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.2 x).continuousAt
  have hi := gap_cont_int hK hk hf.1.norm
  have ht : Tendsto (fun δ : ℝ => R * ((∫ x, ‖g x‖ ∂μ) + δ)) (𝓝[>] 0)
      (𝓝 (R * ∫ x, ‖g x‖ ∂μ)) := by
    simpa using (tendsto_const_nhds (x := R)).mul
      ((tendsto_const_nhds (x := ∫ x, ‖g x‖ ∂μ)).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  have he : (∫ x, ‖g x‖ + δ ∂μ) = (∫ x, ‖g x‖ ∂μ) + δ := by
    rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← he]
  refine gap_layer_bound hr h (gap_cont_int hK hk hc) hc.measurable hp
    (b := fun x => ‖g x‖ + δ) (hi.add (integrable_const δ)) (fun _ => by positivity)
    ((gap_half (measurableSet_lt measurable_const hc.measurable)).mpr half) ?_
  obtain ⟨r, hr0, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.cthickening (r := 1)).uniformContinuousOn_of_continuous hf.1.norm.continuousOn) δ hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr0),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε her he1
  filter_upwards [hk] with x hx
  intro y hxy
  have hb (z : V k) (hz : z ∈ Metric.ball x ε) : ‖innerSL ℝ (g z)‖ ≤ ‖g x‖ + δ := by
    have hz' := Metric.mem_ball.mp hz
    have hv := hu z (Metric.mem_cthickening_of_dist_le z x 1 K hx (hz'.trans he1).le)
      x (Metric.mem_cthickening_of_dist_le x x 1 K hx (by simp)) (hz'.trans her)
    rw [Real.dist_eq] at hv
    rw [innerSL_apply_norm]
    linarith [(abs_lt.mp hv).2]
  have hy := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (y := y) (f' := fun z => innerSL ℝ (g z)) (fun z _ => (hf.2 z).hasFDerivWithinAt) hb
    (convex_ball x ε) (Metric.mem_ball_self hε) (Metric.mem_ball.mpr (by rwa [dist_comm y x]))
  rw [Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x] at hy
  linarith [le_abs_self (f y - f x),
    mul_le_mul_of_nonneg_left hxy.le (show 0 ≤ ‖g x‖ + δ by positivity)]

private theorem posSq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) x := by
  have h (hx : 0 ≤ x) :
      HasDerivWithinAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) (Ici 0) x := by
    rw [max_eq_left hx]
    have he : HasDerivAt (fun t : ℝ => t^2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact he.hasDerivWithinAt.congr (fun y hy => by rw [max_eq_left hy]) (by rw [max_eq_left hx])
  have h' (hx : x ≤ 0) :
      HasDerivWithinAt (fun t : ℝ => (max t 0)^2) (2 * max x 0) (Iic 0) x := by
    rw [max_eq_right hx, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy => by rw [max_eq_right hy]; norm_num) (by rw [max_eq_right hx]; norm_num)
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · exact (h' hn.le).hasDerivAt (Iic_mem_nhds hn)
  · have he := (h' le_rfl).union (h le_rfl)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at he
  · exact (h hp.le).hasDerivAt (Ici_mem_nhds hp)

private theorem posSq_grad {f : V k → ℝ} {g : V k → V k} (hf : SmoothGradient f g) :
    SmoothGradient (fun x => (max (f x) 0)^2) (fun x => (2 * max (f x) 0) • g x) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.2 x).continuousAt
  refine ⟨(continuous_const.mul (hc.max continuous_const)).smul hf.1, fun x => ?_⟩
  have he := (posSq_deriv (f x)).comp_hasFDerivAt x (hf.2 x)
  rw [map_smulₛₗ]
  exact he

private theorem gap_median_sq {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {R : ℝ} (hr : 0 ≤ R) (h : InverseCheegerLE μ R)
    {f : V k → ℝ} {g : V k → V k} (hf : SmoothGradient f g)
    (hl : μ {x | f x < 0} ≤ 1 / 2) (hu : μ {x | 0 < f x} ≤ 1 / 2) :
    (∫ x, (f x)^2 ∂μ) ≤ 4 * R^2 * ∫ x, ‖g x‖^2 ∂μ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.2 x).continuousAt
  have hg := hf.1
  have hn : SmoothGradient (fun x => -f x) (fun x => -g x) := by
    refine ⟨hg.neg, fun x => ?_⟩
    rw [map_neg]
    exact (hf.2 x).neg
  have hp := gap_L1 hK hk hr h (posSq_grad hf) (fun _ => sq_nonneg _) (by
    refine (measure_mono ?_).trans hu
    intro x hx
    change 0 < (max (f x) 0)^2 at hx
    change 0 < f x
    by_contra! he
    simp [max_eq_right he] at hx)
  have hm := gap_L1 hK hk hr h (posSq_grad hn) (fun _ => sq_nonneg _) (by
    refine (measure_mono ?_).trans hl
    intro x hx
    change 0 < (max (-f x) 0)^2 at hx
    change f x < 0
    by_contra! he
    simp [max_eq_right (neg_nonpos.mpr he)] at hx)
  have hs := add_le_add hp hm
  rw [← integral_add (gap_cont_int hK hk (by fun_prop)) (gap_cont_int hK hk (by fun_prop)),
    ← mul_add, ← integral_add (gap_cont_int hK hk (by fun_prop)) (gap_cont_int hK hk (by fun_prop)),
    ← integral_const_mul] at hs
  have he (x : V k) : (max (f x) 0)^2 + (max (-f x) 0)^2 = (f x)^2 := by
    rcases le_total 0 (f x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  simp_rw [he] at hs
  have ht : (∫ x, (f x)^2 ∂μ) ≤
      ∫ x, (1/2 : ℝ) * (f x)^2 + (2 * R^2) * ‖g x‖^2 ∂μ := by
    refine hs.trans (integral_mono (gap_cont_int hK hk (by fun_prop))
      (gap_cont_int hK hk (by fun_prop)) ?_)
    intro x
    simp only [norm_smul, Real.norm_eq_abs, norm_neg,
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_max_right _ _))]
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      nlinarith [sq_nonneg (f x - 2 * R * ‖g x‖)]
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      nlinarith [sq_nonneg (f x + 2 * R * ‖g x‖)]
  rw [integral_add (gap_cont_int hK hk (by fun_prop)) (gap_cont_int hK hk (by fun_prop)),
    integral_const_mul, integral_const_mul] at ht
  linarith

private theorem gap_center {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {f : V k → ℝ} (hf : Continuous f) (m : ℝ) :
    (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) ≤ ∫ x, (f x - m)^2 ∂μ := by
  have he (a : ℝ) : (∫ x, (f x - a)^2 ∂μ) =
      (∫ x, (f x)^2 ∂μ) - 2 * a * (∫ x, f x ∂μ) + a^2 := by
    simp_rw [show ∀ x, (f x - a)^2 = (f x)^2 - 2 * a * f x + a^2 from fun x => by ring]
    rw [integral_add (gap_cont_int hK hk (by fun_prop)) (integrable_const _),
      integral_sub (gap_cont_int hK hk (by fun_prop)) (gap_cont_int hK hk (by fun_prop)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [he, he]
  nlinarith [sq_nonneg ((∫ x, f x ∂μ) - m)]

theorem inverseCheeger_gapPI {K : Set (V k)} (hK : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {R : ℝ} (hr : 0 ≤ R) (h : InverseCheegerLE μ R) : GapPI μ (4 * R^2) := by
  intro f g hf
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.2 x).continuousAt
  obtain ⟨m, hl, hu⟩ := gap_median hK hk hc
  have hs : SmoothGradient (fun x => f x - m) g :=
    ⟨hf.1, fun x => (hf.2 x).sub_const m⟩
  exact (gap_center hK hk hc m).trans (gap_median_sq hK hk hr h hs
    (by simpa only [sub_neg] using hl) (by simpa only [sub_pos] using hu))

open Asymptotics

theorem gap_bounds (hK : IsotropicCheegerBound) :
    ∃ B : ℕ → ℝ, (∀ k ≥ 2, GapPI (relativeUniform k k) (B k) ∧
      GapPI (relativeUniform k 1) (B k / (k : ℝ)^2)) ∧
      B =O[atTop] (fun k : ℕ => Real.log k) ∧
      (fun k : ℕ => B k / (k : ℝ)^2) =O[atTop]
        (fun k : ℕ => Real.log k / (k : ℝ)^2) := by
  obtain ⟨C, hC, h⟩ := scaled_isotropic_cheeger hK
  let B : ℕ → ℝ := fun k => if k = 2 then 4 * (4 * Real.sqrt (2 * 2 * 2^2))^2
    else 32 * C^2 * Real.log k
  have hb (n : ℕ) (hn : 2 ≤ n) : GapPI (relativeUniform n n) (B n) := by
    have hp : 0 < n := by omega
    have ha : 0 < (n : ℝ) := by positivity
    have hprob := relativeUniform_prob hp ha
    have hmem : ∀ᵐ x ∂relativeUniform n n, x ∈ relativeBody n n :=
      Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody n n).measurableSet) _
    by_cases e : n = 2
    · subst n
      simpa [B] using inverseCheeger_gapPI (compact_relativeBody 2 2) hmem (by positivity : 0 ≤ 4 * Real.sqrt
        (2 * (2 : ℕ) * ((2 : ℕ) : ℝ)^2)) (relativeUniform_inverseCheeger hp ha)
    obtain ⟨c, hc, hu, _, hi⟩ := h n (by omega)
    have hm : IsProbabilityMeasure ((relativeUniform n n).map (isotropicScale n c)) :=
      inferInstance
    have hmap : ∀ᵐ x ∂(relativeUniform n n).map (isotropicScale n c),
        x ∈ isotropicScale n c '' relativeBody n n := by
      apply (ae_map_iff (isotropicScale n c).continuous.aemeasurable
        ((compact_relativeBody n n).image (isotropicScale n c).continuous).measurableSet).mpr
      exact hmem.mono fun x hx => ⟨x, hx, rfl⟩
    have ht := GapPI.from_isotropic hc (inverseCheeger_gapPI
      ((compact_relativeBody n n).image (isotropicScale n c).continuous) hmap (by positivity) hi)
    apply ht.mono
    have hd : 1 ≤ (d n : ℝ) := by
      exact_mod_cast (show 1 ≤ d n by unfold d; exact Nat.one_le_pow _ _ (by omega))
    have hd' : (d n : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show d n ≤ n^2 from Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have hl := Real.log_le_log (by linarith : 0 < (d n : ℝ)) hd'
    rw [Real.log_pow] at hl
    have hl0 := Real.log_nonneg hd
    simp only [B, ite_eq_right e, mul_pow, Real.sq_sqrt hl0]
    push_cast at hl
    calc
      _ ≤ 4 * (C^2 * Real.log (d n)) * 4 := by gcongr
      _ ≤ 4 * (C^2 * (2 * Real.log n)) * 4 := by gcongr
      _ = _ := by ring
  refine ⟨B, fun n hn => ⟨hb n hn, (hb n hn).unit (by omega)⟩, ?_, ?_⟩
  · refine isBigO_iff.mpr ⟨‖32 * C^2‖, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp [B, show n ≠ 2 by omega, norm_mul]
  · refine isBigO_iff.mpr ⟨‖32 * C^2‖, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp [B, show n ≠ 2 by omega, mul_div_assoc, norm_mul]

end ReflectedFiber.SquareReflection
