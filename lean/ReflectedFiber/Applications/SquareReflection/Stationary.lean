/- Reachability is adapted from satoof2/sharp-mixing-birkhoff
23f9bca3c1492cffa34dc6cb49937f84a3aa4876 BirkhoffMix/Early.lean. Used with permission.

The reflected motion, the energy identity and the early separation with every analytic input
constructed: the Neumann kernel, the driver, the stationary representation and the martingales. -/
module
public import ReflectedFiber.Applications.SquareReflection.ItoUniform
public import ReflectedFiber.Applications.SquareReflection.Maximal
public import ReflectedFiber.Applications.SquareReflection.Neumann
public import ReflectedFiber.Applications.SquareReflection.Wiener
import ReflectedFiber.Applications.SquareReflection.Harnack
import all ReflectedFiber.Applications.SquareReflection.Threshold
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ}

/-- Lemma `lem:reflection`: every Neumann kernel on the body is realized, from every starting
point, by the reflected motion driven by any matrix Brownian motion of rate two. -/
theorem reflection_of_rawBM {a : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)} (hk : 2 ≤ k)
    (ha : 0 < a) (hP : NeumannSpec k a P) (hA : RawBM μ (fun t w => w t)) :
    ∀ z ∈ Body k a, ∃ Z L, ReflectedRealization a P μ z Z L := by
  have := hA.isProbabilityMeasure
  exact reflection_of_stationaryNormalLaw hk ha hP hA
    (hP.stationaryNormalLaw (by omega) ha hA)

/-- Lemma `lem:reflection` with the kernel and the driver constructed. -/
theorem exists_reflection (hk : 2 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∃ (P : HeatKernel k) (μ : Measure (Driver k)), NeumannSpec k a P ∧ IsProbabilityMeasure μ ∧
      RawBM μ (fun t w => w t) ∧ ∀ z ∈ Body k a, ∃ Z L, ReflectedRealization a P μ z Z L := by
  obtain ⟨P, hP⟩ := exists_neumannSpec (k := k) (by omega) ha
  obtain ⟨μ, hμ, hA⟩ := exists_rawBM_driver k
  exact ⟨P, μ, hP, hμ, hA, reflection_of_rawBM hk ha hP hA⟩

/-- Starting points of the body of scale `k`; there are none in the degenerate dimensions. -/
abbrev BodyStart (k : ℕ) : Type := {z : E k // 2 ≤ k ∧ z ∈ Body k k}

/-- Lemmas `lem:reflection` and `lem:ito` together, uniformly over all starting points,
for given Neumann kernels and drivers. -/
theorem ito_of_neumann {P : (k : ℕ) → HeatKernel k} {μ : (k : ℕ) → Measure (Driver k)}
    (hP : ∀ k, 2 ≤ k → NeumannSpec k k (P k))
    (hA : ∀ k, 2 ≤ k → RawBM (μ k) (fun t w => w t)) :
    ∃ Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k,
      (∀ (k : ℕ) (x : BodyStart k), ReflectedRealization k (P k) (μ k) x.1 (Z k x) (L k x)) ∧
      ∃ N : (k : ℕ) → BodyStart k → ℝ≥0 → Driver k → ℝ,
        (∀ k x, Martingale (N k x) (driverFiltration k) (μ k) ∧
          ∀ w, Continuous (N k x · w) ∧ N k x 0 w = 0 ∧
            EnergyIdentity (fun t w => Z k x w t) (fun t w => L k x w t) (N k x) w) ∧
        UniformOp (fun k (_ : BodyStart k) => μ k) (fun k x => energySup (N k x) (3 * k))
          (fun _ => 1) ∧
        HighProb (fun k (_ : BodyStart k) => μ k)
          (fun k x => {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}) := by
  have h (k : ℕ) (x : BodyStart k) : ∃ Z L, ReflectedRealization k (P k) (μ k) x.1 Z L :=
    reflection_of_rawBM x.2.1 (Nat.cast_pos.mpr (by have := x.2.1; omega)) (hP k x.2.1)
      (hA k x.2.1) x.1 x.2.2
  choose Z L h using h
  obtain ⟨N, h1, h2, h3⟩ := ito_uniform (P := fun k _ => P k) (μ := fun k _ => μ k)
    (z := fun k (x : BodyStart k) => x.1) h
  exact ⟨Z, L, h, N, fun k x => h1 k (by have := x.2.1; omega) x, h2, h3⟩

/-- The kernels and drivers required by `ito_of_neumann` exist, and the drivers satisfy the
uniform noise bounds of the manuscript. -/
theorem exists_ito : ∃ (P : (k : ℕ) → HeatKernel k) (μ : (k : ℕ) → Measure (Driver k)),
    (∀ k, 2 ≤ k → NeumannSpec k k (P k)) ∧ (∀ k, IsProbabilityMeasure (μ k)) ∧
    (∀ k, RawBM (μ k) (fun t w => w t)) ∧
    ProjectedBounds (fun k (_ : BodyStart k) => μ k) (fun _ _ t w => w t) ∧
    ∃ Z L : (k : ℕ) → BodyStart k → Driver k → ℝ → E k,
      (∀ (k : ℕ) (x : BodyStart k), ReflectedRealization k (P k) (μ k) x.1 (Z k x) (L k x)) ∧
      ∃ N : (k : ℕ) → BodyStart k → ℝ≥0 → Driver k → ℝ,
        (∀ k x, Martingale (N k x) (driverFiltration k) (μ k) ∧
          ∀ w, Continuous (N k x · w) ∧ N k x 0 w = 0 ∧
            EnergyIdentity (fun t w => Z k x w t) (fun t w => L k x w t) (N k x) w) ∧
        UniformOp (fun k (_ : BodyStart k) => μ k) (fun k x => energySup (N k x) (3 * k))
          (fun _ => 1) ∧
        HighProb (fun k (_ : BodyStart k) => μ k)
          (fun k x => {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}) := by
  classical
  have hP (k : ℕ) : ∃ P : HeatKernel k, 2 ≤ k → NeumannSpec k k P := by
    by_cases hk : 2 ≤ k
    · obtain ⟨P, h⟩ := exists_neumannSpec (k := k) (a := k) (by omega)
        (Nat.cast_pos.mpr (by omega))
      exact ⟨P, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose P hP using hP
  choose μ hμ hA using exists_rawBM_driver
  exact ⟨P, μ, hP, hμ, hA, projectedBounds_of_rawBM fun k _ => hA k,
    ito_of_neumann hP fun k _ => hA k⟩

namespace Early

variable {P : HeatKernel k}

/-! ## Reachability for the real infimum

We only need a successful time at each fixed k. A coarse power Harnack
estimate suffices. Averaging in the second starting point and testing against
1 + α 𝟙_S controls the difference of the two probabilities on a Hahn set.
This argument uses no asymptotic late-time bound.
-/

private theorem averaged_square (hk : 0 < k) (hP : NeumannSpec k 1 P)
    (hH : DimensionFreeHarnack 1 P) {t : ℝ≥0} (ht : 0 < t)
    (hπ : P t ∘ₘ relativeUniform k 1 = relativeUniform k 1)
    {x : V k} (hx : x ∈ relativeBody k 1) {C : ℝ}
    (hC : Real.exp ((k : ℝ) / t) ≤ C)
    (f : V k → ℝ) (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (h2 : ∀ y, f y ≤ 2) :
    (∫ z, f z ∂P t x) ^ 2 ≤ (∫ z, f z ^ 2 ∂relativeUniform k 1) * C := by
  have := relativeUniform_prob hk one_pos
  have := hP.markov t
  have ht' : 0 < (t : ℝ) := ht
  have hdist (y : V k) (hy : y ∈ relativeBody k 1) : dist x y ^ 2 ≤ 2 * k := by
    have hb := body_dist_sq_le (show translate 1 x ∈ Body k 1 from hx)
      (show translate 1 y ∈ Body k 1 from hy)
    change dist x.val y.val ^ 2 ≤ 2 * (k : ℝ)
    simpa only [translate, dist_add_left, one_pow, mul_one] using hb
  have hi : Integrable (fun z => f z ^ 2) (P t ∘ₘ relativeUniform k 1) := by
    rw [hπ]
    refine (integrable_const ((2 : ℝ)^2)).mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (h0 z) (h2 z) _
  rw [Measure.comp_eq_comp_const_apply] at hi
  have hmean := Kernel.integral_comp hi
  rw [← Measure.comp_eq_comp_const_apply, hπ, Kernel.const_apply] at hmean
  rw [hmean, ← integral_mul_const]
  have hbody : ∀ᵐ y ∂relativeUniform k 1, y ∈ relativeBody k 1 :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k 1).measurableSet) _
  have hav : Integrable (fun y => ∫ z, f z ^ 2 ∂P t y) (relativeUniform k 1) := by
    simpa only [Kernel.const_apply] using hi.integral_comp
  refine le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const ((∫ z, f z ∂P t x) ^ 2))
    (hav.mul_const C) ?_)
  · simp
  · filter_upwards [hbody] with y hy
    have hh := hH t ht 2 (by norm_num) x hx y hy f hf h0 ⟨2, h2⟩
    simp only [Real.rpow_two, sq_abs] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hC)
      (integral_nonneg fun z => sq_nonneg _))
    apply Real.exp_le_exp.mpr
    field_simp
    linarith [hdist y hy]

private theorem test_integral {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {s : Set Ω} (hs : MeasurableSet s) (a : ℝ) :
    (∫ z, 1 + s.indicator (fun _ => a) z ∂ν) = 1 + ν.real s * a := by
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const, probReal_univ, one_smul, integral_indicator_const a hs, smul_eq_mul]

private theorem tv_of_square {Ω : Type*} [MeasurableSpace Ω] (ρ ν : Measure Ω)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1)
    (h : ∀ f : Ω → ℝ, Measurable f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ 2) →
      (∫ z, f z ∂ρ) ^ 2 ≤ (∫ z, f z ^ 2 ∂ν) * (1 + α ^ 2 / 4)) :
    tv ρ ν ≤ α := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition ν ρ
  rw [tv_comm, tv_hahn hs]
  let f := fun z => 1 + s.indicator (fun _ => α) z
  have hm : Measurable f := measurable_const.add (measurable_const.indicator hs.measurableSet)
  have hf (z) : 0 ≤ f z ∧ f z ≤ 2 := by
    by_cases hz : z ∈ s
    · simp only [f, indicator_of_mem hz]
      constructor <;> linarith [ha.1, ha.2]
    · norm_num [f, hz]
  have hsq : (fun z => f z ^ 2) = fun z =>
      1 + s.indicator (fun _ => 2 * α + α ^ 2) z := by
    funext z
    by_cases hz : z ∈ s <;> simp [f, hz]
    ring
  have hb := h f hm (fun z => (hf z).1) (fun z => (hf z).2)
  rw [hsq, test_integral ν hs.measurableSet] at hb
  unfold f at hb
  rw [test_integral ρ hs.measurableSet] at hb
  have hp : ν.real s ≤ 1 := (measureReal_mono (subset_univ s)).trans_eq probReal_univ
  have hupper : 1 + ν.real s * (2 * α + α ^ 2) ≤ 1 + 2 * α * ν.real s + α ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg α)]
  have hfour : 1 + ν.real s * (2 * α + α ^ 2) ≤ 4 := by
    have hα := mul_le_mul_of_nonneg_left hp ha.1.le
    linarith only [hupper, hα, ha.2, pow_le_pow_left₀ ha.1.le ha.2.le 2]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * α from mul_pos (by norm_num) ha.1)
  linarith only [hb, hupper, sq_nonneg (ρ.real s * α),
    mul_le_mul_of_nonneg_right hfour (sq_nonneg α)]

/-- A deliberately coarse time at which the target level is attained.
The constant is only used to make the set defining `hit` nonempty. -/
private theorem reaches (hk : 0 < k) (hP : NeumannSpec k 1 P)
    (hH : DimensionFreeHarnack 1 P)
    (hπ : ∀ t, P t ∘ₘ relativeUniform k 1 = relativeUniform k 1)
    {α : ℝ} (ha : α ∈ Ioo (0 : ℝ) 1) : (hitSet (identityTV P) α).Nonempty := by
  let C := 1 + α ^ 2 / 4
  have hc : 0 < Real.log C := Real.log_pos (lt_add_of_pos_right 1 (by
    have := ha.1
    positivity))
  let T := (k : ℝ) / Real.log C
  have hT : 0 < T := by unfold T; positivity
  have he : Real.exp ((k : ℝ) / (T.toNNReal : ℝ)) ≤ C := by
    rw [Real.coe_toNNReal _ hT.le, show (k : ℝ) / T = Real.log C by unfold T; field_simp,
      Real.exp_log (by unfold C; positivity)]
  have := hP.markov T.toNNReal
  have := relativeUniform_prob hk one_pos
  refine ⟨T, hT.le, tv_of_square (P T.toNNReal (identityStart k)) (relativeUniform k 1) ha ?_⟩
  exact averaged_square hk hP hH (Real.toNNReal_pos.mpr hT) (hπ _) (identityStart_mem k) he

end Early

/-- Lemma `lem:early`, both parts, for the Neumann kernels of the unscaled bodies. -/
theorem early {K : (k : ℕ) → HeatKernel k} (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k)) :
    EarlyTV (fun k => identityTV (K k)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, EarlyTimeLower (fun k => identityTV (K k)) α := by
  have hR (k : ℕ) (hk : 2 ≤ k) : ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k),
      ReflectedRealization 1 (K k) μ (identityTable k) Z L := by
    obtain ⟨μ, hμ, hA⟩ := exists_rawBM_driver k
    exact ⟨μ, Early.at_identity hk (hP k hk) hA
      ((hP k hk).stationaryNormalLaw (by omega) one_pos hA)⟩
  refine ⟨Early.earlyTV_of_realization hP hR, fun α hα =>
    Early.earlyTimeLower_of_realization hP hα ?_ hR⟩
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk' : 0 < k := by omega
  obtain ⟨μ, hμ, hA⟩ := exists_rawBM_driver k
  exact Early.reaches hk' (hP k hk) (Harnack.of_stationaryNormalLaw hk' one_pos (hP k hk) hA
    ((hP k hk).stationaryNormalLaw hk' one_pos hA)) (Early.invariant hk' (hP k hk)) hα

end ReflectedFiber.SquareReflection
