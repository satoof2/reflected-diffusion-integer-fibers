/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Early.lean. Used with permission. -/
module

public import ReflectedFiber.Applications.SquareReflection.Base
public import ReflectedFiber.Applications.SquareReflection.Reflect
public import ReflectedFiber.Applications.SquareReflection.Skorokhod
public import ReflectedFiber.Applications.SquareReflection.Threshold
import all ReflectedFiber.Applications.SquareTransport.Distance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section
noncomputable section

namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {k : ℕ}

/-- The starting point `I` in the centered coordinates of the Neumann kernel. -/
def identityStart (k : ℕ) : V k :=
  ⟨identityTable k - SquareBridge.center k 1, by
    constructor
    · intro i
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
      have hrow : rowSum (identityTable k) i = 1 := (identity_mem k).2.1 i
      change ∑ j : Fin k, ((identityTable k) (i, j) - (SquareBridge.center k 1) (i, j)) = 0
      rw [Finset.sum_sub_distrib]
      have hc : ∑ j : Fin k, (SquareBridge.center k 1) (i, j) = 1 := by
        simp [SquareBridge.center, hk]
      change rowSum (identityTable k) i - _ = 0
      linarith
    · intro j
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos j).ne'
      have hcol : colSum (identityTable k) j = 1 := (identity_mem k).2.2 j
      change ∑ i : Fin k, ((identityTable k) (i, j) - (SquareBridge.center k 1) (i, j)) = 0
      rw [Finset.sum_sub_distrib]
      have hc : ∑ i : Fin k, (SquareBridge.center k 1) (i, j) = 1 := by
        simp [SquareBridge.center, hk]
      change colSum (identityTable k) j - _ = 0
      linarith⟩

@[simp] theorem translate_identityStart (k : ℕ) :
    translate 1 (identityStart k) = identityTable k := by
  simp [translate, identityStart]

theorem identityStart_mem (k : ℕ) : identityStart k ∈ relativeBody k 1 := by
  change translate 1 (identityStart k) ∈ Body k 1
  rw [translate_identityStart]
  exact identity_mem k

/-- The TV distance profile from the identity vertex `I` on the unit-margin body. -/
def identityTV (P : HeatKernel k) (t : ℝ) : ℝ :=
  heatTV P 1 t.toNNReal (identityStart k)

/-- Subcritical early-separation limit: `F_k(I, c/k) → 1` for `0 < c < 1/2`. -/
def EarlyTV (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 2 →
    Tendsto (fun k => f k (c / (k : ℝ))) atTop (𝓝 1)

/-- Quantitative `O_α(k⁻²)` lower bound on the mixing threshold from `I`. -/
def EarlyTimeLower (f : ℕ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    1 / (2 * k) - C / (k : ℝ) ^ 2 ≤ hit (f k) α

namespace Early

/-- Invariance of `relativeUniform k 1` under any conservative weak Neumann semigroup. -/
theorem invariant {P : HeatKernel k} (hk : 0 < k) (hP : NeumannSpec k 1 P) (t : ℝ≥0) :
    P t ∘ₘ relativeUniform k 1 = relativeUniform k 1 := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  have htest : HeatSobolev 1 (fun _ : V k => 1) (fun _ => 0) := by
    refine ⟨memLp_const 1, memLp_const 0, fun _ _ => 1, fun _ _ => 0,
      fun _ => ⟨continuous_const, fun x => ?_⟩, ?_, ?_⟩
    · simpa using hasFDerivAt_const (1 : ℝ) x
    · simp
    · simp
      exact eLpNorm_zero
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := hP.weak f
  obtain ⟨g, _, hw⟩ := h.gradient
  let F (s : ℝ) := ∫ x, ∫ y, f y ∂P s.toNNReal x ∂relativeUniform k 1
  have hF : ContinuousOn F (Ici 0) ∧ ∀ s > 0, HasDerivAt F 0 s := by
    simpa [F] using hw _ _ htest
  have hconst : EqOn F (fun _ => F 1) (Ioi 0) := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun r hr => (hF.2 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hF.2 r hr).deriv) hs (by norm_num)
  have hall : EqOn F (fun _ => F 1) (Ici 0) :=
    hconst.of_subset_closure hF.1 continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  have hbody : ∀ᵐ x ∂relativeUniform k 1, x ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  calc
    _ = F t := by
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
      · simp only [F, Kernel.const_apply, Real.toNNReal_coe]
      · rw [← Measure.comp_eq_comp_const_apply]
        exact f.integrable _
    _ = F 0 := (hall t.coe_nonneg).trans (hall le_rfl).symm
    _ = _ := integral_congr_ae (hbody.mono h.initial)

/-- Reflected realization starting at the identity vertex `I`, using the
unconditionally constructed Skorokhod normal map. -/
theorem at_identity {P : HeatKernel k} {μ : Measure (Driver k)}
    (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (hA : RawBM μ (fun t w => w t)) (hstat : StationaryNormalLaw 1 P μ) :
    ∃ Z L, ReflectedRealization 1 P μ (identityTable k) Z L := by
  have := (hA.linear_isGaussianProcess 0).isProbabilityMeasure
  obtain ⟨S⟩ := Skorokhod.reflectionNormalMap (k := k) (by omega) one_pos
  exact reflection hk one_pos hP S hA hstat _ (identity_mem k)

/-- Monotonicity of `identityTV P` on `[0, ∞)` by semigroup contractivity and invariance. -/
theorem identityTV_antitone {P : HeatKernel k} (hk : 0 < k) (hP : NeumannSpec k 1 P) :
    AntitoneOn (identityTV P) (Ici 0) := by
  intro s hs t ht hst
  have := relativeUniform_prob hk one_pos
  have := hP.markov s.toNNReal
  have := hP.markov (t.toNNReal - s.toNNReal)
  have hadd : s.toNNReal + (t.toNNReal - s.toNNReal) = t.toNNReal :=
    add_tsub_cancel_of_le (Real.toNNReal_le_toNNReal hst)
  have hsemi : P t.toNNReal (identityStart k) =
      P (t.toNNReal - s.toNNReal) ∘ₘ P s.toNNReal (identityStart k) := by
    nth_rewrite 1 [← hadd]
    rw [hP.semigroup _ _ _ (identityStart_mem k), Kernel.comp_apply]
  have hinv := invariant hk hP (t.toNNReal - s.toNNReal)
  change tv (P t.toNNReal (identityStart k)) (relativeUniform k 1) ≤
    tv (P s.toNNReal (identityStart k)) (relativeUniform k 1)
  rw [hsemi]
  nth_rewrite 1 [← hinv]
  exact contractive (P (t.toNNReal - s.toNNReal)) (P s.toNNReal (identityStart k)) (relativeUniform k 1)

/-- Connect a reflected realization at `I` with a radial martingale moment bound
directly to a lower bound on `identityTV P t`. -/
theorem identityTV_lower_of_moment {P : HeatKernel k} {μ : Measure (Driver k)}
    {Z L : Driver k → ℝ → E k}
    (hk : 2 ≤ k) (hP : NeumannSpec k 1 P)
    (h : ReflectedRealization 1 P μ (identityTable k) Z L)
    {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2)
    {M : Driver k → ℝ}
    (hr : ∀ᵐ w ∂μ, dist (Z w t) (identityTable k) ^ 2 ≤ 2 * d k * t + M w)
    (hi : Integrable (fun w => M w ^ 2) μ)
    (hb : ∫ w, M w ^ 2 ∂μ ≤ 16 * k * t) :
    1 - 8 / A ^ 2 - 2 / A ≤ identityTV P t := by
  have := (h.noise.linear_isGaussianProcess 0).isProbabilityMeasure
  have := hP.markov t.toNNReal
  have := relativeUniform_prob (show 0 < k by omega) one_pos
  have hz : Measurable (fun w => Z w t) := by
    simpa [Real.coe_toNNReal t ht] using (h.measurable t.toNNReal).fst
  have hgap := earlyBall_gap_of_moment (μ := μ) hk hA ht ht' hz hr hi hb
  have hlaw : μ.map (fun w => Z w t) = affineHeatLaw P 1 t.toNNReal (identityStart k) := by
    obtain ⟨x, _, hx, hmar, _⟩ := h.law
    have hx_eq : x = identityStart k := by
      apply Subtype.ext
      have h1 : SquareBridge.center k 1 + x.val =
          SquareBridge.center k 1 + (identityStart k).val := by
        calc
          SquareBridge.center k 1 + x.val = translate 1 x := rfl
          _ = identityTable k := hx
          _ = translate 1 (identityStart k) := (translate_identityStart k).symm
          _ = SquareBridge.center k 1 + (identityStart k).val := rfl
      exact add_left_cancel h1
    subst hx_eq
    simpa [Real.coe_toNNReal t ht] using hmar t.toNNReal
  have hball_eq : μ.real {w | Z w t ∈ earlyBall k A} =
      (P t.toNNReal (identityStart k)).real (translate 1 ⁻¹' earlyBall k A) := by
    have hpre : {w | Z w t ∈ earlyBall k A} = (fun w => Z w t) ⁻¹' earlyBall k A := rfl
    rw [hpre, measureReal_def, measureReal_def,
      ← Measure.map_apply hz (measurableSet_earlyBall k A), hlaw, affineHeatLaw,
      Measure.map_apply continuous_translate.measurable (measurableSet_earlyBall k A)]
  have heq_eq : (bodyUniform k 1).real (earlyBall k A) =
      (relativeUniform k 1).real (translate 1 ⁻¹' earlyBall k A) := by
    rw [measureReal_def, measureReal_def, bodyUniform,
      Measure.map_apply continuous_translate.measurable (measurableSet_earlyBall k A)]
  rw [hball_eq, heq_eq] at hgap
  exact hgap.trans (event_sub_le_tv
    ((measurableSet_earlyBall k A).preimage continuous_translate.measurable))

/-- Conditional `EarlyTV` (`F_k(I, c/k) → 1` for `0 < c < 1/2`), given the radial
martingale moment bound at times `c/k`. -/
theorem earlyTV_of_radial_moment {K : (k : ℕ) → HeatKernel k}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    (hM : ∀ k, 2 ≤ k → ∀ t : ℝ, 0 ≤ t →
      ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k) (M : Driver k → ℝ),
        ReflectedRealization 1 (K k) μ (identityTable k) Z L ∧
        (∀ᵐ w ∂μ, dist (Z w t) (identityTable k) ^ 2 ≤ 2 * d k * t + M w) ∧
        Integrable (fun w => M w ^ 2) μ ∧
        ∫ w, M w ^ 2 ∂μ ≤ 16 * k * t) :
    EarlyTV (fun k => identityTV (K k)) := by
  intro c hc hc'
  have hδ : 0 < 1 / 2 - c := sub_pos.mpr hc'
  have hlower : Tendsto (fun k : ℕ => 1 - 8 / ((1 / 2 - c) * k) ^ 2 - 2 / ((1 / 2 - c) * k))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => ((1 / 2 - c) * (k : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).inv_tendsto_atTop
    have h1 : Tendsto (fun k : ℕ => 1 - 8 * (((1 / 2 - c) * (k : ℝ))⁻¹) ^ 2 -
        2 * ((1 / 2 - c) * (k : ℝ))⁻¹) atTop (𝓝 (1 - 8 * 0 ^ 2 - 2 * 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hinv.pow 2))).sub
        (tendsto_const_nhds.mul hinv)
    have h2 : (1 : ℝ) - 8 * 0 ^ 2 - 2 * 0 = 1 := by norm_num
    rw [h2] at h1
    refine h1.congr fun k => ?_
    have h8 : ∀ x : ℝ, 8 * x⁻¹ ^ 2 = 8 / x ^ 2 := fun x => by rw [div_eq_mul_inv, inv_pow]
    have h2' : ∀ x : ℝ, 2 * x⁻¹ = 2 / x := fun x => by rw [div_eq_mul_inv]
    rw [h8, h2']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk0 : (0 : ℝ) < k := by positivity
    have hA : 0 < (1 / 2 - c) * k := mul_pos hδ hk0
    have ht : 0 ≤ c / (k : ℝ) := div_nonneg hc.le hk0.le
    have ht' : c / (k : ℝ) ≤ 1 / (2 * k) - ((1 / 2 - c) * k) / (k : ℝ) ^ 2 := by
      field_simp
      linarith
    obtain ⟨μ, Z, L, M, hR, hr, hi, hb⟩ := hM k hk (c / (k : ℝ)) ht
    exact identityTV_lower_of_moment hk (hP k hk) hR hA ht ht' hr hi hb
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have := (hP k hk).markov (c / (k : ℝ)).toNNReal
    have := relativeUniform_prob (show 0 < k by omega) one_pos
    exact tv_le_one _ _

/-- Conditional quantitative threshold lower bound `τ_k^I(α) ≥ 1/(2k) - O_α(k⁻²)`,
given reachability and the radial martingale moment bound. -/
theorem earlyTimeLower_of_radial_moment {K : (k : ℕ) → HeatKernel k}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ᶠ k in atTop, (hitSet (identityTV (K k)) α).Nonempty)
    (hM : ∀ k, 2 ≤ k → ∀ t : ℝ, 0 ≤ t →
      ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k) (M : Driver k → ℝ),
        ReflectedRealization 1 (K k) μ (identityTable k) Z L ∧
        (∀ᵐ w ∂μ, dist (Z w t) (identityTable k) ^ 2 ≤ 2 * d k * t + M w) ∧
        Integrable (fun w => M w ^ 2) μ ∧
        ∫ w, M w ^ 2 ∂μ ≤ 16 * k * t) :
    EarlyTimeLower (fun k => identityTV (K k)) α := by
  let A : ℝ := 4 / (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hA : 0 < A := by unfold A; positivity
  have hA4 : 4 < A := by
    unfold A
    rw [lt_div_iff₀ h1α]
    linarith [hα.1]
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hreach,
    eventually_ge_atTop (Nat.ceil (2 * A) + 1)] with k hk hne hkA
  have hk0 : (0 : ℝ) < k := by positivity
  have h2A : 2 * A ≤ (k : ℝ) := by
    have : (Nat.ceil (2 * A) : ℝ) ≤ k := by exact_mod_cast (show Nat.ceil (2 * A) ≤ k by omega)
    exact (Nat.le_ceil _).trans this
  let t : ℝ := 1 / (2 * k) - A / (k : ℝ) ^ 2
  have ht : 0 ≤ t := by
    unfold t
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hk0) (by positivity)]
    nlinarith
  obtain ⟨μ, Z, L, M, hR, hr, hi, hb⟩ := hM k hk t ht
  have hlow := identityTV_lower_of_moment hk (hP k hk) hR hA ht le_rfl hr hi hb
  have hstrict : α < 1 - 8 / A ^ 2 - 2 / A := by
    have h8 : 8 / A ^ 2 < 2 / A := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hA) hA]
      nlinarith
    have h4 : 4 / A = 1 - α := by
      unfold A
      field_simp
    have h22 : 2 / A + 2 / A = 4 / A := by ring
    linarith
  exact le_hit (identityTV_antitone (by omega) (hP k hk)) hne ht (hstrict.trans_le hlow)

end Early

end ReflectedFiber.SquareReflection
