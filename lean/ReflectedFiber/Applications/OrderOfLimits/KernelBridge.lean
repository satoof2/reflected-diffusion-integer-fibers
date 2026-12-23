import ReflectedFiber.Applications.SquareMixing
import ReflectedFiber.Applications.SquareProfile.Profile
import ReflectedFiber.NeumannSobolev.Density
import ReflectedFiber.NeumannKernel.Existence

/-!
# The two constructions of the heat flow on the Birkhoff polytope agree

SquareMixing locates the threshold for the transition kernels `NeumannSpec` (chapter 57). SquareProfile
computes the limit of the walk with the density `SquareProfile.heat` (chapter 59). Both solve the
weak Neumann problem of `Δ` on the same body. The two forms of `H¹` coincide (`heatSobolev_iff`),
hence the density solves the problem of SquareReflection (`weakNeumann_heat`) and the laws agree at every
starting point (`law_eq`). No limit is involved here.

* `F_eq_heatTV`: the profile `F_k(x,t)` for all `t ≥ 0`.
* `tau_identity`: the threshold from `I`. `worst_mixTime`: the worst threshold.
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Filter Set MeasureTheory Topology
open SquareBridge (relativeBody relativeUniform translate)
open SquareReflection (HeatKernel NeumannSpec WeakNeumann HeatSobolev SmoothGradient heatTV
  identityTV identityStart hit hitSet)
open scoped RealInnerProductSpace NNReal ContDiff

variable {k : ℕ}

theorem vol_eq (k : ℕ) : Body.vol (relativeBody k 1) = relativeUniform k 1 := rfl

/-- `L²` convergence implies convergence of the integrals against a fixed function. -/
private theorem tendsto_integral_inner {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {us : ℕ → α → E} {u v : α → E}
    (hus : ∀ n, MemLp (us n) 2 μ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (h : Tendsto (fun n => eLpNorm (us n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪us n x, v x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u x, v x⟫ ∂μ)) := by
  have key {w : α → E} (hw : MemLp w 2 μ) :
      inner ℝ (hw.toLp w) (hv.toLp v) = ∫ x, ⟪w x, v x⟫ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' us hus u hu).2 h
  have h2 := h1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hv.toLp v))
  simpa only [key] using h2

/-! ### The two forms of `H¹` -/

private theorem contDiff_of_smoothGradient {f : SquareBridge.V k → ℝ}
    {g : SquareBridge.V k → SquareBridge.V k} (h : SmoothGradient f g) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.2 ⟨fun x => (h.2 x).differentiableAt, ?_⟩
  have e : fderiv ℝ f = fun x => innerSL ℝ (g x) := funext fun x => (h.2 x).fderiv
  rw [e]
  exact (innerSL ℝ).continuous.comp h.1

/-- The graph closure of `C¹` functions consists of functions with a weak gradient. -/
theorem hasWeakGrad_of_heatSobolev (hk : 0 < k) {f : SquareBridge.V k → ℝ}
    {g : SquareBridge.V k → SquareBridge.V k} (h : HeatSobolev 1 f g) :
    Body.HasWeakGrad (relativeBody k 1) f g := by
  obtain ⟨hf, hg, fs, gs, hs, h1, h2⟩ := h
  have hK := SquareBridge.compact_relativeBody k 1
  have hi : (interior (relativeBody k 1)).Nonempty :=
    ⟨0, SquareBridge.zero_mem_interior_relativeBody hk one_pos⟩
  have hprob := SquareBridge.relativeUniform_prob hk one_pos
  have mem {E : Type} [NormedAddCommGroup E] {u : SquareBridge.V k → E}
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (hu : Continuous u) :
      MemLp u 2 (relativeUniform k 1) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
    exact MemLp.of_bound hu.aestronglyMeasurable B ((Body.ae_mem_vol hK).mono hB)
  refine ⟨hf, hg, fun φ a1 a2 a3 w => ?_⟩
  have c1 : Continuous fun x => fderiv ℝ φ x w :=
    (a1.continuous_fderiv (by simp)).clm_apply continuous_const
  have c2 : Continuous fun x => φ x • w := a1.continuous.smul continuous_const
  have l1 := tendsto_integral_inner (fun n => mem (contDiff_of_smoothGradient (hs n)).continuous)
    hf (mem c1) h1
  have l2 := tendsto_integral_inner (fun n => mem (hs n).1) hg (mem c2) h2
  have hinner (c : ℝ) (v : SquareBridge.V k) : ⟪v, c • w⟫ = c * ⟪v, w⟫ :=
    real_inner_smul_right v w c
  have e (n : ℕ) : ∫ x, ⟪fs n x, fderiv ℝ φ x w⟫ ∂relativeUniform k 1 =
      -∫ x, ⟪gs n x, φ x • w⟫ ∂relativeUniform k 1 := by
    have h3 := Neumann.weakGrad_of_contDiff (K := relativeBody k 1)
      (contDiff_of_smoothGradient (hs n)) φ ⟨a1, a2, a3⟩ w
    have h4 (x : SquareBridge.V k) : (InnerProductSpace.toDual ℝ (SquareBridge.V k)).symm
        (fderiv ℝ (fs n) x) = gs n x := by
      rw [((hs n).2 x).fderiv]
      exact (InnerProductSpace.toDual ℝ (SquareBridge.V k)).symm_apply_apply (gs n x)
    simp only [h4] at h3
    simp only [hinner, RCLike.inner_apply, conj_trivial, mul_comm (fderiv ℝ φ _ w)]
    exact h3
  simp only [e] at l1
  have h5 := tendsto_nhds_unique l1 l2.neg
  simp only [hinner, RCLike.inner_apply, conj_trivial, mul_comm (fderiv ℝ φ _ w)] at h5
  exact h5

/-- Functions with a weak gradient on the convex body are limits of smooth functions. -/
theorem heatSobolev_of_hasWeakGrad (hk : 0 < k) {f : SquareBridge.V k → ℝ}
    {g : SquareBridge.V k → SquareBridge.V k} (h : Body.HasWeakGrad (relativeBody k 1) f g) :
    HeatSobolev 1 f g := by
  have hη (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  choose fs h1 h2 h3 using fun n => Neumann.exists_smooth_approx
    (SquareBridge.compact_relativeBody k 1) (SquareBridge.convex_relativeBody k 1)
    ⟨0, SquareBridge.zero_mem_interior_relativeBody hk one_pos⟩ h (hη n)
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨h.memLp, h.memLp_grad, fs, fun n => gradient (fs n), fun n => ⟨?_, fun x => ?_⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) h2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) h3⟩
  · exact (InnerProductSpace.toDual ℝ (SquareBridge.V k)).symm.continuous.comp
      ((h1 n).continuous_fderiv (by simp))
  · exact (((h1 n).differentiable (by simp)) x).hasGradientAt.hasFDerivAt

theorem heatSobolev_iff (hk : 0 < k) {f : SquareBridge.V k → ℝ}
    {g : SquareBridge.V k → SquareBridge.V k} :
    HeatSobolev 1 f g ↔ Body.HasWeakGrad (relativeBody k 1) f g :=
  ⟨hasWeakGrad_of_heatSobolev hk, heatSobolev_of_hasWeakGrad hk⟩

/-! ### The density solves the weak problem of SquareReflection -/

section Kernel

variable [Nontrivial (Fin k)]

open SquareProfile (heat heat_spec k_pos interior_nonempty)

/-- The flow of the density of SquareProfile, with the initial value at time zero. -/
def flow (k : ℕ) [Nontrivial (Fin k)] (f : SquareBridge.V k → ℝ) (t : ℝ)
    (x : SquareBridge.V k) : ℝ :=
  if 0 < t then Body.heatOp (relativeBody k 1) (heat k) t f x else f x

theorem weakNeumann_heat (f : BoundedContinuousFunction (SquareBridge.V k) ℝ) :
    WeakNeumann 1 f (flow k f) := by
  have hK := SquareBridge.compact_relativeBody k 1
  have hi := interior_nonempty k
  have hf := f.continuous.continuousOn (s := relativeBody k 1)
  have hq := heat_spec k
  obtain ⟨G, h1, h2⟩ := hq.weak f hf
  refine ⟨fun x _ => by simp [flow], fun t ht => ?_, G, fun t ht => ?_, fun φ ψ hφ => ?_⟩
  · rcases ht.lt_or_eq with h | rfl
    · refine ((hq.continuousOn_heatOp hK hi hf).comp (f := fun x => (t, x)) (by fun_prop)
        fun x hx => ⟨h, hx⟩).congr fun x _ => ?_
      simp [flow, h]
    · exact hf.congr fun x _ => by simp [flow]
  · refine heatSobolev_of_hasWeakGrad (k_pos k) ?_
    have e : flow k f t = Body.heatOp (relativeBody k 1) (heat k) t f := by
      funext x; simp [flow, show 0 < t from ht]
    rw [e]
    exact h1 t ht
  · have hw := hasWeakGrad_of_heatSobolev (k_pos k) hφ
    have hd (t : ℝ) (ht : 0 < t) : HasDerivAt
        (fun s => ∫ x, flow k f s x * φ x ∂relativeUniform k 1)
        (-(∫ x, ⟪G t x, ψ x⟫ ∂relativeUniform k 1)) t := by
      refine (h2 φ ψ hw t ht).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [flow, hs, vol_eq]
    refine ⟨fun t ht => ?_, hd⟩
    rcases (mem_Ici.1 ht).lt_or_eq with h | rfl
    · exact (hd t h).continuousAt.continuousWithinAt
    -- continuity at time zero follows from the convergence in `L²`
    have hfm := Body.memLp_of_continuousOn hK hi hf 2
    have h3 : Tendsto (fun t => ∫ x, flow k f t x * φ x ∂relativeUniform k 1) (𝓝[>] 0)
        (𝓝 (∫ x, f x * φ x ∂relativeUniform k 1)) := by
      have h4 := (hq.initial f hf).mul_const (∫ x, φ x ^ 2 ∂Body.vol (relativeBody k 1))
      rw [zero_mul] at h4
      have h5 : Tendsto (fun t => (∫ x, flow k f t x * φ x ∂relativeUniform k 1) -
          ∫ x, f x * φ x ∂relativeUniform k 1) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using h4.sqrt)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        refine Real.abs_le_sqrt ?_
        have h6 := Compact.integral_mul_sq_le ((h1 t ht).memLp.sub hfm) hw.memLp
        refine le_trans (le_of_eq ?_) h6
        congr 1
        rw [← vol_eq]
        have h7 := integral_sub ((h1 t ht).memLp.integrable_mul hw.memLp)
          (hfm.integrable_mul hw.memLp)
        simp only [Pi.mul_apply] at h7
        simp only [flow, ht, ite_true, Pi.sub_apply, sub_mul]
        exact h7.symm
      simpa using h5.add_const (∫ x, f x * φ x ∂relativeUniform k 1)
    refine continuousWithinAt_Ioi_iff_Ici.1 ?_
    simpa [ContinuousWithinAt, flow] using h3

/-- The transition law of SquareReflection has the density of SquareProfile, from every starting point. -/
theorem integral_eq {P : HeatKernel k} (hP : NeumannSpec k 1 P) {t : ℝ} (ht : 0 < t)
    {x : SquareBridge.V k} (hx : x ∈ relativeBody k 1)
    (f : BoundedContinuousFunction (SquareBridge.V k) ℝ) :
    ∫ y, f y ∂P t.toNNReal x = ∫ y, heat k t x y * f y ∂relativeUniform k 1 := by
  have h := SquareReflection.neumannUnique (k_pos k) one_pos f _ _ (hP.weak f)
    (weakNeumann_heat f) t ht.le hx
  simpa [flow, ht, Body.heatOp, vol_eq] using h

/-- **The law is the density.** -/
theorem law_eq {P : HeatKernel k} (hP : NeumannSpec k 1 P) {t : ℝ} (ht : 0 < t)
    {x : SquareBridge.V k} (hx : x ∈ relativeBody k 1) :
    P t.toNNReal x = (relativeUniform k 1).withDensity fun y => ENNReal.ofReal (heat k t x y) := by
  have hK := SquareBridge.compact_relativeBody k 1
  have hi := interior_nonempty k
  have hprob := SquareBridge.relativeUniform_prob (k_pos k) one_pos
  have := hP.markov t.toNNReal
  have hp := NeumannKernel.kernelProperties_heatKernel hK (SquareBridge.convex_relativeBody k 1) hi
    (SquareProfile.isPosDef_id k) (heat_spec k)
  have hq : MemLp (heat k t x) 1 (relativeUniform k 1) :=
    Body.memLp_of_continuousOn hK hi ((heat_spec k).continuousOn_section ht hx) 1
  have := isFiniteMeasure_withDensity (hq.integrable le_rfl).lintegral_lt_top.ne
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_eq hP ht hx f, integral_withDensity_eq_integral_toReal_smul₀
    hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol hK] with y hy
  rw [ENNReal.toReal_ofReal (hp.pos t ht x hx y hy).le, smul_eq_mul]

/-- The two distances agree at every positive time, also for starting points on the boundary. -/
theorem tv_eq_heatTV {P : HeatKernel k} (hP : NeumannSpec k 1 P) {t : ℝ} (ht : 0 < t)
    {x : SquareBridge.V k} (hx : x ∈ relativeBody k 1) :
    Body.tv (relativeBody k 1) (heat k) t x = heatTV P 1 t.toNNReal x := by
  have hK := SquareBridge.compact_relativeBody k 1
  have hi := interior_nonempty k
  have hprob := SquareBridge.relativeUniform_prob (k_pos k) one_pos
  have := hP.markov t.toNNReal
  have hp := NeumannKernel.kernelProperties_heatKernel hK (SquareBridge.convex_relativeBody k 1) hi
    (SquareProfile.isPosDef_id k) (heat_spec k)
  have hq : MemLp (heat k t x) 1 (relativeUniform k 1) :=
    Body.memLp_of_continuousOn hK hi ((heat_spec k).continuousOn_section ht hx) 1
  have hl := law_eq hP ht hx
  have hac : P t.toNNReal x ≪ relativeUniform k 1 := hl ▸ withDensity_absolutelyContinuous _ _
  have hd : (P t.toNNReal x).rnDeriv (relativeUniform k 1) =ᵐ[relativeUniform k 1]
      fun y => ENNReal.ofReal (heat k t x y) := by
    rw [hl]
    exact Measure.rnDeriv_withDensity₀ _ hq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [heatTV, SquareBridge.tv_density hac, Body.tv, one_div, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd, Body.ae_mem_vol hK] with y h1 hy
  rw [h1, ENNReal.toReal_ofReal (hp.pos t ht x hx y hy).le, abs_sub_comm]

/-! ### Profiles and thresholds -/

open SquareProfile (F tau rel rel_mem rel_translate)

/-- `F_k(x,t)` of SquareProfile is the distance used in SquareMixing, for all `t ≥ 0`. -/
theorem F_eq_heatTV {P : HeatKernel k} (hP : NeumannSpec k 1 P) {x : SquareBridge.E k}
    (hx : x ∈ SquareBridge.Body k 1) {t : ℝ} (ht : 0 ≤ t) :
    F k x t = heatTV P 1 t.toNNReal (rel k x) := by
  rcases ht.lt_or_eq with h | rfl
  · rw [SquareProfile.F_of_pos k x h, tv_eq_heatTV hP h (rel_mem k hx)]
  · rw [SquareProfile.F_zero, Real.toNNReal_zero,
      SquareMixing.heatTV_zero (SquareMesh.side k) hP (rel_mem k hx)]

theorem rel_identity (k : ℕ) : rel k (SquareBridge.identityTable k) = identityStart k := by
  have h : translate 1 (identityStart k) = SquareBridge.identityTable k := by
    simp [identityStart, translate]
  rw [← h, rel_translate]

/-- `F_k(I,t)`. -/
theorem F_identity {P : HeatKernel k} (hP : NeumannSpec k 1 P) {t : ℝ} (ht : 0 ≤ t) :
    F k (SquareBridge.identityTable k) t = identityTV P t := by
  rw [F_eq_heatTV hP (SquareBridge.identity_mem k) ht, rel_identity, identityTV]

/-- `τ_k(I,α)`. -/
theorem tau_identity {P : HeatKernel k} (hP : NeumannSpec k 1 P) (α : ℝ) :
    tau k (SquareBridge.identityTable k) α = hit (identityTV P) α := by
  rw [tau, hit, hitSet]
  congr 1
  ext t
  exact and_congr_right fun ht => by rw [F_identity hP ht]

theorem worstTV_eq {P : HeatKernel k} (hP : NeumannSpec k 1 P) {t : ℝ} (ht : 0 < t) :
    Body.worstTV (relativeBody k 1) (heat k) t = SquareMixing.worstTV P t := by
  rw [SquareMixing.worstTV_eq_iSup, Body.worstTV]
  exact iSup_congr fun x => tv_eq_heatTV hP ht x.2

/-- `τ_k^*(α)`. -/
theorem worst_mixTime {P : HeatKernel k} (hP : NeumannSpec k 1 P) {α : ℝ} (hα : α < 1) :
    Body.mixTime (relativeBody k 1) (heat k) α = hit (SquareMixing.worstTV P) α := by
  rw [Body.mixTime, hit, hitSet]
  congr 1
  ext t
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h.le, by rwa [← worstTV_eq hP h]⟩
  · rintro ⟨h, h'⟩
    rcases h.lt_or_eq with h | rfl
    · exact ⟨h, by rwa [worstTV_eq hP h]⟩
    · have h0 := SquareMixing.heatTV_le_worstTV (k_pos k) hP
        (SquareReflection.identityStart_mem k) 0
      rw [Real.toNNReal_zero, SquareMixing.heatTV_zero (SquareMesh.side k) hP
        (SquareReflection.identityStart_mem k)] at h0
      linarith

end Kernel

end ReflectedFiber.OrderOfLimits
