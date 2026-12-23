/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Ito.lean. Used with permission. -/
module

public import ReflectedFiber.Applications.SquareReflection.Base
public import ReflectedFiber.Applications.SquareReflection.Reflect
public import ReflectedFiber.Applications.SquareReflection.Skorokhod
public import Mathlib.Probability.Martingale.Basic
import all ReflectedFiber.Applications.SquareReflection.Uniform
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

@[expose] public section
noncomputable section

namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {k : ℕ}

/-- Reflection realization using the unconditionally constructed Skorokhod normal map. -/
theorem reflection_of_stationaryNormalLaw {a : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)}
    (hk : 2 ≤ k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (hA : RawBM μ (fun t w => w t)) (hstat : StationaryNormalLaw a P μ) :
    ∀ z ∈ Body k a, ∃ Z L, ReflectedRealization a P μ z Z L := by
  have := (hA.linear_isGaussianProcess 0).isProbabilityMeasure
  obtain ⟨S⟩ := Skorokhod.reflectionNormalMap (k := k) (by omega) ha
  exact reflection hk ha hP S hA hstat

/-- Standardized coordinate vector of the rate-two driver. -/
def driverVector (k : ℕ) (t : ℝ≥0) (w : Driver k) (i : Cell k) : ℝ :=
  (Real.sqrt 2)⁻¹ * w t i

theorem driverVector_measurable (k : ℕ) (t : ℝ≥0) : StronglyMeasurable (driverVector k t) := by
  apply Continuous.stronglyMeasurable
  unfold driverVector
  fun_prop

/-- Natural filtration of the driving Brownian motion on `Driver k`. -/
def driverFiltration (k : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Driver k)) :=
  Filtration.natural (driverVector k) (driverVector_measurable k)

/-- Freeze a continuous driver path at time `t`. -/
def freezeDriver (t : ℝ≥0) (w : Driver k) : Driver k :=
  ⟨fun s => w (min s t), by fun_prop⟩

theorem freezeDriver_measurable (k : ℕ) (t : ℝ≥0) :
    Measurable[driverFiltration k t] (freezeDriver (k := k) t) := by
  have aux {Ω : Type} {m : MeasurableSpace Ω} (f : Ω → Driver k)
      (hf : ∀ s, Measurable[m] fun w => f w s) : Measurable[m] f :=
    ContinuousMap.measurable_iff_eval.mpr hf
  refine aux (m := driverFiltration k t) _ ?_
  intro s
  have ha : StronglyAdapted (driverFiltration k) (driverVector k) :=
    Filtration.stronglyAdapted_natural (driverVector_measurable k)
  have hm : Measurable[driverFiltration k t] (driverVector k (min s t)) :=
    ((ha _).mono ((driverFiltration k).mono (min_le_right s t))).measurable
  have he : (fun w : Driver k => freezeDriver t w s) =
      (fun w => Real.sqrt 2 • (WithLp.toLp 2 (driverVector k (min s t) w) : E k)) := by
    funext w
    ext p
    change w (min s t) p = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * w (min s t) p)
    rw [mul_inv_cancel_left₀ (by positivity)]
  rw [he]
  have hc : Continuous (fun x : Cell k → ℝ => Real.sqrt 2 • (WithLp.toLp 2 x : E k)) :=
    (continuous_const (y := Real.sqrt 2)).smul (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ))
  exact hc.measurable.comp hm

/-- Running supremum of `|N|` over `[0, T]`. -/
def energySup {Ω : Type*} (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun t => |N t ω|) '' Icc 0 T)

/-- Pathwise energy identity of Lemma `lem:ito`. -/
def EnergyIdentity {Ω : Type*} (Y L : ℝ≥0 → Ω → E k) (N : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ u v : ℝ≥0, u ≤ v →
    energyQ (Y v ω) - energyQ (Y u ω) =
      2 * energyGamma k * ((v : ℝ) - u) -
        2 * (meanPush (L v ω) - meanPush (L u ω)) + N v ω - N u ω

theorem meanPush_le_of_energy {Ω : Type*} {Y L : ℝ≥0 → Ω → E k} {N : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hk : 0 < k) (hy : Y 0 ω ∈ Body k k) (hl : L 0 ω = 0) (hn : N 0 ω = 0)
    (hc : Continuous (N · ω)) (he : EnergyIdentity Y L N ω)
    (hb : energySup N (3 * k) ω ≤ 3 * (k : ℝ)) :
    meanPush (L (3 * k) ω) ≤ 5 * (k : ℝ) := by
  have h1 := he 0 (3 * k) bot_le
  have hq0 := energyQ_le hk hy
  have hq1 := energyQ_nonneg (Y (3 * k) ω)
  have hg := energyGamma_le hk
  have hl0 : meanPush (L 0 ω) = 0 := by simp [meanPush, hl]
  have hNle : |N (3 * k) ω| ≤ energySup N (3 * k) ω := by
    apply le_csSup
    · exact (isCompact_Icc.image (continuous_abs.comp hc)).bddAbove
    · exact ⟨(3 * k : ℝ≥0), ⟨bot_le, le_rfl⟩, rfl⟩
  have hN : N (3 * k) ω ≤ 3 * (k : ℝ) := (le_abs_self _).trans (hNle.trans hb)
  rw [hl0, hn, sub_zero, sub_zero] at h1
  push_cast at h1
  nlinarith

namespace ReflectedRealization
variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization k P μ z Z L)
include h

theorem stronglyAdapted :
    StronglyAdapted (driverFiltration k) (fun t w => Z w (t : ℝ)) := by
  intro t
  have he : (fun w => Z w (t : ℝ)) = (fun w => Z w (t : ℝ)) ∘ freezeDriver t := by
    funext w
    exact (h.causal w (freezeDriver t w) t fun s hs => by
      change w s = w (min s t)
      rw [min_eq_left hs.2]).1
  change StronglyMeasurable[driverFiltration k t] (fun w => Z w (t : ℝ))
  rw [he]
  exact ((h.measurable t).fst.comp (freezeDriver_measurable k t)).stronglyMeasurable

theorem energy_boundary_work (hk : 0 < k) (w : Driver k) {s t : ℝ≥0} (hst : s ≤ t) :
    (∑ p, ∫ r in Ioc (s : ℝ) (t : ℝ), «Π» k (Z w r) p ∂((h.pushes w).stieltjes p).measure) =
      -(k : ℝ) ^ 2 * (meanPush (L w t) - meanPush (L w s)) := by
  have he (u : ℝ≥0) : (WithLp.toLp 2 (fun p => (h.pushes w).stieltjes p u) : E k) = L w u := by
    ext p
    change L w (max 0 (u : ℝ)) p = L w u p
    rw [max_eq_right (show (0 : ℝ) ≤ (u : ℝ) from u.2)]
  rw [boundary_work (h.support w) hk (h.inside w) (show (s : ℝ) ≤ t from hst), he, he]

theorem energy_partition_ae :
    ∀ᵐ w ∂μ, ∀ (τ : ℕ → ℝ≥0) (n : ℕ),
      ‖Z w (τ n)‖ ^ 2 - ‖Z w (τ 0)‖ ^ 2 =
        2 * energyLeftSum (fun t => Z w t) w τ n +
        2 * energyLeftSum (fun t => Z w t) (fun t => L w t) τ n +
        energySquareSum (fun t => Z w t) τ n := by
  filter_upwards [h.equation] with w hw
  intro τ n
  refine energy_partition (Y := fun t => Z w t) (A := w) (L := fun t => L w t) ?_ τ n
  intro s t
  rw [hw, hw, map_sub, map_sub]
  abel

theorem push_continuous (w : Driver k) : Continuous (fun t : ℝ≥0 => L w t) :=
  (h.pushes w).continuous.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

end ReflectedRealization

/-- Conditional uniform `O_P(1)` and `G(3k) ≤ 5k` conclusion of Lemma `lem:ito`,
given a family of continuous martingales satisfying the pathwise energy identity
and Doob's uniform `L²` maximal bound `E[sup_{[0,3k]} |N|²] ≤ 96`. -/
theorem ito_uniform_of_energy_martingale {Start : ℕ → Type*}
    {P : (k : ℕ) → Start k → HeatKernel k}
    {μ : (k : ℕ) → Start k → Measure (Driver k)}
    {z : (k : ℕ) → Start k → E k}
    {Z L : (k : ℕ) → Start k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) (x : Start k), ReflectedRealization k (P k x) (μ k x) (z k x) (Z k x) (L k x))
    (N : (k : ℕ) → Start k → ℝ≥0 → Driver k → ℝ)
    (hN : ∀ k, 0 < k → ∀ x,
      (∀ᵐ w ∂μ k x, Continuous (N k x · w) ∧ N k x 0 w = 0 ∧
        EnergyIdentity (fun t w => Z k x w t) (fun t w => L k x w t) (N k x) w) ∧
      Integrable (fun w => energySup (N k x) (3 * k) w ^ 2) (μ k x) ∧
      ∫ w, energySup (N k x) (3 * k) w ^ 2 ∂μ k x ≤ 96) :
    UniformOp μ (fun k x => energySup (N k x) (3 * k)) (fun _ => 1) ∧
    HighProb μ (fun k x => {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}) := by
  have htail : ∀ k, 0 < k → ∀ x (R : ℝ), 0 < R →
      μ k x {w | R < |energySup (N k x) (3 * k) w|} ≤ ENNReal.ofReal (96 / R ^ 2) := by
    intro k hk x R hR
    obtain ⟨hae, hint, hbd⟩ := hN k hk x
    have hsub : {w | R < |energySup (N k x) (3 * k) w|} ⊆
        {w | R ^ 2 ≤ energySup (N k x) (3 * k) w ^ 2} := by
      intro w hw
      have hle : R ≤ |energySup (N k x) (3 * k) w| := le_of_lt hw
      have hsq := pow_le_pow_left₀ hR.le hle 2
      simpa [sq_abs] using hsq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ k x)
      (.of_forall fun _ => sq_nonneg _) hint (R ^ 2)
    have hreal : (μ k x).real {w | R ^ 2 ≤ energySup (N k x) (3 * k) w ^ 2} ≤ 96 / R ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hR)).mpr (hmarkov.trans hbd)
    have hfin : μ k x {w | R ^ 2 ≤ energySup (N k x) (3 * k) w ^ 2} ≠ ∞ := by
      have := ((h k x).noise.linear_isGaussianProcess 0).isProbabilityMeasure
      exact measure_ne_top _ _
    calc
      μ k x {w | R < |energySup (N k x) (3 * k) w|}
          ≤ μ k x {w | R ^ 2 ≤ energySup (N k x) (3 * k) w ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal ((μ k x).real {w | R ^ 2 ≤ energySup (N k x) (3 * k) w ^ 2}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (96 / R ^ 2) := ENNReal.ofReal_le_ofReal hreal
  constructor
  · intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨0, le_rfl, Eventually.of_forall fun _ _ => le_top⟩
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    let C := Real.sqrt (96 / ε.toReal)
    have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
    refine ⟨C, hC.le, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk x
    have ht := htail k hk x C hC
    have hsq : C ^ 2 = 96 / ε.toReal := Real.sq_sqrt (by positivity)
    have h96 : 96 / C ^ 2 = ε.toReal := by
      rw [hsq, div_div_cancel₀ (by norm_num : (96 : ℝ) ≠ 0)]
    rw [h96, ENNReal.ofReal_toReal hεtop] at ht
    simpa only [mul_one] using ht
  · intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact Eventually.of_forall fun _ _ => le_top
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    have htend : Tendsto (fun k : ℕ => 96 / (3 * (k : ℝ)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (96 / 9 : ℝ) * ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 ((96 / 9 : ℝ) * 0)) :=
        tendsto_const_nhds.mul ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      field_simp
      ring
    filter_upwards [eventually_gt_atTop 0, htend.eventually (gt_mem_nhds hεr)] with k hk hsmall x
    obtain ⟨hae, _, _⟩ := hN k hk x
    have hsub : {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}ᶜ ≤ᵐ[μ k x]
        {w | 3 * (k : ℝ) < |energySup (N k x) (3 * k) w|} := by
      filter_upwards [hae] with w hw hnot
      change ¬ meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ) at hnot
      have hgt : 3 * (k : ℝ) < energySup (N k x) (3 * k) w := by
        by_contra hle
        exact hnot (meanPush_le_of_energy hk ((h k x).inside w 0) ((h k x).pushes w).zero
          hw.2.1 hw.1 hw.2.2 (not_lt.mp hle))
      exact hgt.trans_le (le_abs_self _)
    calc
      μ k x {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}ᶜ
          ≤ μ k x {w | 3 * (k : ℝ) < |energySup (N k x) (3 * k) w|} := measure_mono_ae hsub
      _ ≤ ENNReal.ofReal (96 / (3 * (k : ℝ)) ^ 2) := htail k hk x (3 * k) (by positivity)
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hsmall.le
      _ = ε := ENNReal.ofReal_toReal hεtop

end ReflectedFiber.SquareReflection
