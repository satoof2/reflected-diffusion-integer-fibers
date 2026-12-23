/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/{Matrix,Body,Early,Ito,Tail,Gap,Concavity,HeatAPI}.lean. Used with permission. -/
module

public import ReflectedFiber.Applications.SquareBridge
public import ReflectedFiber.Applications.SquareTransport.TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge MeasureTheory Set
open scoped RealInnerProductSpace NNReal
section
variable {k : ℕ} {a : ℝ}
/-- Orthogonal projection onto the zero-margin subspace. -/
def «Π» (k : ℕ) : E k →L[ℝ] E k := (V k).starProjection

theorem proj_mem (x : E k) : «Π» k x ∈ V k := (V k).starProjection_apply_mem x

theorem proj_idempotent (x : E k) : «Π» k («Π» k x) = «Π» k x :=
  Submodule.starProjection_eq_self_iff.mpr (proj_mem x)

theorem proj_symmetric (x y : E k) : ⟪«Π» k x, y⟫ = ⟪x, «Π» k y⟫ := by
  have h := Submodule.starProjection_inner_eq_zero x _ (proj_mem y)
  have g := Submodule.starProjection_inner_eq_zero y _ (proj_mem x)
  rw [inner_sub_left, sub_eq_zero] at h g
  rw [real_inner_comm, g, real_inner_comm, h]
  rfl

def total (x : E k) := ∑ i, rowSum x i

theorem sum_colSum (x : E k) : ∑ j, colSum x j = total x := Finset.sum_comm

theorem proj_apply (x : E k) (i j : Fin k) :
    «Π» k x (i,j) = x (i,j) - rowSum x i / k - colSum x j / k + total x / (k : ℝ)^2 := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  let z : E k := WithLp.toLp 2 fun p =>
    x p - rowSum x p.1 / k - colSum x p.2 / k + total x / (k : ℝ)^2
  have hz : z ∈ V k := by
    constructor
    · intro a
      simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div, sum_colSum]
      unfold rowSum
      field_simp
      ring
    · intro b
      simp only [z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div]
      unfold colSum total
      field_simp
      ring
  suffices «Π» k x = z by rw [this]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hz
  intro w hw
  let r := fun a => rowSum x a / k - total x / (k : ℝ)^2
  let c := fun b => colSum x b / k
  have he (a b : Fin k) : (x - z) (a,b) = r a + c b := by
    simp [z,r,c]; ring
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [he, RCLike.inner_apply, conj_trivial, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => w (a,b) * c b)]
  simp [← Finset.sum_mul, hw.1, hw.2]

def cellUnit (i j : Fin k) : E k :=
  WithLp.toLp 2 fun p => (if p.1 = i then 1 else 0) * (if p.2 = j then 1 else 0 : ℝ)

theorem proj_cellUnit (i j a b : Fin k) :
    «Π» k (cellUnit i j) (a,b) =
      if a = i then
        if b = j then (1 - 1 / (k : ℝ))^2 else -((k : ℝ)-1) / (k : ℝ)^2
      else
        if b = j then -((k : ℝ)-1) / (k : ℝ)^2 else 1 / (k : ℝ)^2 := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have hr (t) : rowSum (cellUnit i j) t = if t = i then 1 else 0 := by
    simp [rowSum, cellUnit]
  have hc (t) : colSum (cellUnit i j) t = if t = j then 1 else 0 := by
    simp [colSum, cellUnit]
  have ht : total (cellUnit i j) = 1 := by simp [total, hr]
  rw [proj_apply, hr, hc, ht]
  simp only [cellUnit, WithLp.ofLp_toLp]
  split_ifs <;> simp <;> field_simp <;> ring

def energyQ (y : E k) : ℝ := ‖y‖ ^ 2 / (k : ℝ) ^ 2

def energyGamma (k : ℕ) : ℝ := (d k : ℝ) / (k : ℝ) ^ 2

def meanPush (l : E k) : ℝ := (∑ p, l p) / (k : ℝ) ^ 2

theorem energyQ_nonneg (y : E k) : 0 ≤ energyQ y := by unfold energyQ; positivity

theorem energyQ_le (hk : 0 < k) {y : E k} (hy : y ∈ Body k k) :
    energyQ y ≤ k :=
  (div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr (body_norm_sq_le hy)

theorem energyGamma_le (hk : 0 < k) : energyGamma k ≤ 1 := by
  rw [energyGamma, div_le_iff₀ (by positivity), one_mul]
  unfold d
  exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le k 1) 2

theorem proj_body_apply (hk : 0 < k) {y : E k} (hy : y ∈ Body k k) (p : Cell k) :
    «Π» k y p = y p - 1 := by
  obtain ⟨i,j⟩ := p
  have ht : total y = (k : ℝ)^2 := by simp [total, hy.2.1, sq]
  rw [proj_apply, hy.2.1, hy.2.2, ht, div_self (by positivity), div_self (by positivity)]
  ring

section Boundary
variable {Z : ℝ → E k} {v : Cell k → StieltjesFunction ℝ}
  (hsupp : ∀ p, (v p).measure.support ⊆ {t | Z t p = 0})
include hsupp

theorem boundary_zero (p : Cell k) (s t : ℝ) :
    ∫ r in Ioc s t, Z r p ∂(v p).measure = 0 := by
  have he : (fun r => Z r p) =ᵐ[(v p).measure] fun _ => 0 :=
    by filter_upwards [Measure.support_mem_ae] with r hr using hsupp p hr
  rw [integral_congr_ae (ae_restrict_of_ae he), integral_zero]

theorem boundary_work (hk : 0 < k) (hy : ∀ r, Z r ∈ Body k k) {s t : ℝ} (hst : s ≤ t) :
    (∑ p, ∫ r in Ioc s t, «Π» k (Z r) p ∂(v p).measure) =
      -(k : ℝ)^2 * (meanPush (WithLp.toLp 2 fun p => v p t) -
        meanPush (WithLp.toLp 2 fun p => v p s)) := by
  have he (p : Cell k) : ∫ r in Ioc s t, «Π» k (Z r) p ∂(v p).measure =
      -(v p t - v p s) := by
    have ha : (fun r => «Π» k (Z r) p) =ᵐ[(v p).measure] fun _ => (-1 : ℝ) := by
      filter_upwards [Measure.support_mem_ae] with r hr
      have hz : Z r p = 0 := hsupp p hr
      rw [proj_body_apply hk (hy r), hz, zero_sub]
    rw [integral_congr_ae (ae_restrict_of_ae ha), setIntegral_const, smul_eq_mul,
      Measure.real_def, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr
        ((v p).mono hst))]
    ring
  simp_rw [he]
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, meanPush, meanPush]
  simp only
  field_simp

end Boundary

variable {Ω : Type*}
def energyIntegrand (Y : ℝ≥0 → Ω → E k) (p : Cell k) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 / (k : ℝ)^2 * «Π» k (Y t ω) p

theorem energyIntegrand_sq_le (hk : 0 < k) (hy : ∀ t ω, Y t ω ∈ Body k k)
    (t : ℝ≥0) (ω : Ω) :
    ∑ p, energyIntegrand Y p t ω ^ 2 ≤ 4 / (k : ℝ) := by
  simp only [energyIntegrand, mul_pow, ← Finset.mul_sum, ← norm_sq]
  have hn : ‖«Π» k (Y t ω)‖ ≤ ‖Y t ω‖ := (V k).norm_starProjection_apply_le _
  have hb := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (body_norm_sq_le (hy t ω))
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (le_of_eq ?_)
  field_simp
  ring

theorem energy_projection_trace (hk : 0 < k) :
    (∑ p : Cell k, «Π» k (cellUnit p.1 p.2) p) = (d k : ℝ) := by
  have he (p : Cell k) : «Π» k (cellUnit p.1 p.2) p = (1 - 1 / (k : ℝ)) ^ 2 := by
    obtain ⟨i,j⟩ := p
    simp [proj_cellUnit]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cell,
    Fintype.card_prod, Fintype.card_fin, d, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hk, Nat.cast_one]
  field_simp

def permute (σ τ : Equiv.Perm (Fin k)) : E k →ₗ[ℝ] E k where
  toFun x := WithLp.toLp 2 fun p => x (σ p.1, τ p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_mem_V (σ τ : Equiv.Perm (Fin k)) (v : V k) :
    permute σ τ v.val ∈ V k := by
  constructor
  · intro i
    exact (Equiv.sum_comp τ (fun j => v.val (σ i,j))).trans (v.property.1 _)
  · intro j
    exact (Equiv.sum_comp σ (fun i => v.val (i,τ j))).trans (v.property.2 _)

def permuteV (σ τ : Equiv.Perm (Fin k)) : V k ≃ₗ[ℝ] V k where
  toFun v := ⟨_, permute_mem_V σ τ v⟩
  invFun v := ⟨_, permute_mem_V σ.symm τ.symm v⟩
  left_inv v := by
    ext ⟨i,j⟩
    change v.val (σ (σ.symm i), τ (τ.symm j)) = v.val (i,j)
    simp
  right_inv v := by
    ext ⟨i,j⟩
    change v.val (σ.symm (σ i), τ.symm (τ j)) = v.val (i,j)
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_bodyUniform_permute (hk : 0 < k) (ha : 0 < a) (σ τ : Equiv.Perm (Fin k)) :
    (bodyUniform k a).map (permute σ τ) = bodyUniform k a := by
  refine map_bodyUniform hk ha ha (permuteV σ τ).toContinuousLinearEquiv ?_ _
    (permute σ τ).continuous_of_finiteDimensional rfl
  ext v
  rw [mem_preimage, mem_relativeBody, mem_relativeBody]
  constructor
  · intro h
    rintro ⟨i,j⟩
    have g : 0 ≤ a / k + v.val (σ (σ.symm i), τ (τ.symm j)) := h (σ.symm i, τ.symm j)
    simpa using g
  · exact fun h p => h (σ p.1, τ p.2)

end

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The survival function uses the closed upper section, including at atoms. -/
def survival (μ : Measure Ω) (Z : Ω → ℝ) (t : ℝ) : ℝ :=
  μ.real {ω | t ≤ Z ω}

def Submultiplicative (S : ℝ → ℝ) : Prop :=
  ∀ ⦃t u : ℝ⦄, 0 ≤ t → 0 ≤ u → S (t + u) ≤ S t * S u

/-- The section log-concavity input used by square reflection, restricted to positive survival
probabilities on the nonnegative half-line. -/
def LogConcaveSurvival (S : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ {t | 0 ≤ t ∧ 0 < S t} (Real.log ∘ S)

variable {μ : Measure Ω} {Z : Ω → ℝ}

private theorem survival_antitone [IsFiniteMeasure μ] : Antitone (survival μ Z) :=
  fun _ _ h => measureReal_mono fun _ hw => h.trans hw

private theorem survival_zero [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z) :
    survival μ Z 0 = 1 := by
  have h : {ω | 0 ≤ Z ω} =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [hZ] with ω hω
    change (0 : ℝ) ≤ Z ω at hω
    simp [hω]
  simp [survival, measureReal_def, measure_congr h]

/-- Concavity of the log on its positive domain gives the survival product bound. -/
theorem survival_submultiplicative [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hlog : LogConcaveSurvival (survival μ Z)) : Submultiplicative (survival μ Z) := by
  intro t u ht hu
  let S := survival μ Z
  change S (t + u) ≤ S t * S u
  have hnonneg (s : ℝ) : 0 ≤ S s := ENNReal.toReal_nonneg
  by_cases hpos : 0 < S (t + u)
  · by_cases hsum : 0 < t + u
    · have hmem : t + u ∈ {s | 0 ≤ s ∧ 0 < S s} := ⟨hsum.le, hpos⟩
      have hzero : (0 : ℝ) ∈ {s | 0 ≤ s ∧ 0 < S s} := by
        exact ⟨le_rfl, by simp [S, survival_zero hZ]⟩
      have hbound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ t + u) :
          (s / (t + u)) * Real.log (S (t + u)) ≤ Real.log (S s) := by
        have hcoeff : s / (t + u) ≤ 1 := (div_le_one hsum).mpr hs'
        have h := hlog.2 hmem hzero (div_nonneg hs hsum.le) (sub_nonneg.mpr hcoeff)
          (show s / (t + u) + (1 - s / (t + u)) = 1 by ring)
        simpa [S, smul_eq_mul, Function.comp_def, div_mul_cancel₀ _ hsum.ne', survival_zero hZ]
          using h
      have htpos := hpos.trans_le (survival_antitone (μ := μ) (Z := Z) (show t ≤ t + u by linarith))
      have hupos := hpos.trans_le (survival_antitone (μ := μ) (Z := Z) (show u ≤ t + u by linarith))
      have hlog_le := add_le_add (hbound t ht (by linarith)) (hbound u hu (by linarith))
      rw [← add_mul, ← add_div, div_self hsum.ne', one_mul, ← Real.log_mul htpos.ne' hupos.ne'] at hlog_le
      simpa only [Real.exp_log hpos, Real.exp_log (mul_pos htpos hupos)] using
        Real.exp_le_exp.mpr hlog_le
    · have htz : t = 0 := by linarith
      have huz : u = 0 := by linarith
      simp [htz, huz, S, survival_zero hZ]
  · exact (not_lt.mp hpos).trans (mul_nonneg (hnonneg t) (hnonneg u))

private theorem lintegral_survival_add (S : ℝ → ℝ≥0∞) (hS : Measurable S) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), S (s + t)) =
      ∫⁻ r in Ioi (0 : ℝ), S r * ENNReal.ofReal r := by
  have htranslate (s : ℝ) :
      (∫⁻ t in Ioi (0 : ℝ), S (s + t)) = ∫⁻ r in Ioi s, S r := by
    simpa [Set.preimage, Set.Ioi] using
      (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_preimage
        (s := Ioi s) measurableSet_Ioi hS
  have hinner (s : ℝ) : (∫⁻ r in Ioi s, S r) = ∫⁻ r, (Ioi s).indicator S r :=
    (lintegral_indicator measurableSet_Ioi S).symm
  simp_rw [htranslate, hinner]
  rw [lintegral_lintegral_swap (f := fun s r =>
    (Ioi s).indicator S r) (by
      apply Measurable.aemeasurable
      change Measurable (fun z : ℝ × ℝ => (Ioi z.1).indicator S z.2)
      have hset : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
        measurableSet_lt measurable_fst measurable_snd
      change Measurable (fun z : ℝ × ℝ => if z.1 < z.2 then S z.2 else 0)
      exact (hS.comp measurable_snd).ite hset measurable_const)]
  conv_rhs => rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  rw [Set.indicator_apply]
  split_ifs with hr
  · have he : (fun s : ℝ => (Ioi s).indicator S r) = (Iio r).indicator (fun _ => S r) := by
      funext s
      simp [Set.indicator]
    rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      setLIntegral_const]
    rw [show Iio r ∩ Ioi (0 : ℝ) = Ioo 0 r by ext s; simp [and_comm], Real.volume_Ioo, sub_zero]
  · have hzero : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (Ioi s).indicator S r = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hsr : r ≤ s := (not_lt.mp hr).trans (show 0 < s from hs).le
      exact indicator_of_notMem (not_lt_of_ge hsr) _
    rw [lintegral_congr_ae hzero, lintegral_zero]

/-- The quadrant integral of the survival product controls the second moment. -/
theorem secondMoment_le_two [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hi : Integrable Z μ) (hi₂ : Integrable (fun ω => (Z ω)^2) μ)
    (hm : ∫ ω, Z ω ∂μ = 1) (hS : Submultiplicative (survival μ Z)) :
    ∫ ω, (Z ω)^2 ∂μ ≤ 2 := by
  let Q (t : ℝ) := μ {ω | t ≤ Z ω}
  have hQ : Measurable Q := (show Antitone Q from fun _ _ h =>
    measure_mono fun _ hw => h.trans hw).measurable
  have hQR (t : ℝ) : ENNReal.ofReal (survival μ Z t) = Q t :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmass : ∫⁻ t in Ioi (0 : ℝ), Q t = 1 := by
    rw [← lintegral_eq_lintegral_meas_le μ hZ hi.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hi hZ, hm, ENNReal.ofReal_one]
  have hquadrant : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Q (s + t)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), Q s * Q t := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h := ENNReal.ofReal_le_ofReal (hS (le_of_lt hs) (le_of_lt ht))
        rwa [ENNReal.ofReal_mul (show 0 ≤ survival μ Z s from ENNReal.toReal_nonneg), hQR, hQR, hQR] at h
      _ = 1 := by
        simp_rw [lintegral_const_mul _ hQ, hmass, mul_one]
        exact hmass
  have hweighted := lintegral_comp_eq_lintegral_meas_le_mul μ hZ hi.aemeasurable
    (g := fun t : ℝ => t) (fun t _ => continuous_id.intervalIntegrable 0 t)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using le_of_lt ht)
  simp_rw [integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero] at hweighted
  have hiHalf : Integrable (fun ω => (Z ω)^2 / 2) μ := hi₂.div_const 2
  rw [← lintegral_survival_add Q hQ, ← ofReal_integral_eq_lintegral_ofReal hiHalf
    (Eventually.of_forall (fun ω => div_nonneg (sq_nonneg (Z ω)) (by norm_num)))] at hweighted
  rw [← hweighted, integral_div] at hquadrant
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).mp hquadrant
  norm_num at hreal
  linarith

theorem survival_dyadic [IsProbabilityMeasure μ] (hZ : 0 ≤ᵐ[μ] Z)
    (hi : Integrable Z μ) (hm : ∫ ω, Z ω ∂μ = 1)
    (hS : Submultiplicative (survival μ Z)) (j : ℕ) :
    survival μ Z (2 * j) ≤ (1 / 2 : ℝ)^j := by
  have htwo : survival μ Z 2 ≤ 1 / 2 := by
    have h := mul_meas_ge_le_integral_of_nonneg hZ hi 2
    rw [hm] at h
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [survival, mul_comm] using h)
  induction j with
  | zero => simp [survival_zero hZ]
  | succ j hj =>
    rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
    exact (hS (by positivity) (by norm_num)).trans
      (mul_le_mul hj htwo ENNReal.toReal_nonneg (by positivity))


section Body

variable {k : ℕ}

/-- The equilibrium survival function for cell `p` on the dilated Birkhoff body. -/
def cellSurvival (k : ℕ) (p : Cell k) : ℝ → ℝ :=
  survival (bodyUniform k k) (fun x : E k => x p)

/-- The part of X4 needed by the stationary one-cell estimates. -/
def BodySurvivalLogConcave (k : ℕ) : Prop :=
  ∀ p : Cell k, LogConcaveSurvival (cellSurvival k p)

private theorem ae_mem_dilatedBody (hk : 0 < k) :
    ∀ᵐ x ∂bodyUniform k k, x ∈ Body k k := by
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← bodyUniform_support hk ha]
  exact Measure.support_mem_ae

private theorem cell_bounds (hk : 0 < k) (p : Cell k) :
    ∀ᵐ x ∂bodyUniform k k, 0 ≤ x p ∧ x p ≤ (k : ℝ) := by
  filter_upwards [ae_mem_dilatedBody hk] with x hx
  refine ⟨hx.1 p, ?_⟩
  rcases p with ⟨i, j⟩
  rw [← hx.2.1 i]
  exact Finset.single_le_sum (fun l _ => hx.1 (i, l)) (Finset.mem_univ j)

private theorem cell_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => x p) (bodyUniform k k) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  refine (integrable_const (k : ℝ)).mono' (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).aestronglyMeasurable ?_
  filter_upwards [cell_bounds hk p] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

private theorem cell_sq_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => (x p)^2) (bodyUniform k k) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  refine (integrable_const ((k : ℝ)^2)).mono'
    ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).pow 2).aestronglyMeasurable ?_
  filter_upwards [cell_bounds hk p] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hx.1 hx.2 2

/-- Column symmetry and the row sum `k` give a unit mean in each cell of `kB`. -/
theorem cell_mean (hk : 0 < k) (p : Cell k) :
    ∫ x, x p ∂bodyUniform k k = 1 := by
  rcases p with ⟨i, j⟩
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  let P := bodyUniform k k
  have : IsProbabilityMeasure P := bodyUniform_prob hk ha
  have hsymm (l : Fin k) : ∫ x, x (i,l) ∂P = ∫ x, x (i,j) ∂P := by
    classical
    let perm := permute (1 : Equiv.Perm (Fin k)) (Equiv.swap l j)
    have hperm : P.map perm = P := map_bodyUniform_permute hk ha _ _
    have h := integral_map (μ := P) (φ := perm) (f := fun x : E k => x (i,l))
      perm.continuous_of_finiteDimensional.aemeasurable
      (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) (i,l)).aestronglyMeasurable
    rw [hperm] at h
    simpa [perm, permute] using h
  have hrow : ∫ x, (∑ l, x (i,l)) ∂P = (k : ℝ) := by
    calc
      _ = ∫ _ : E k, (k : ℝ) ∂P := integral_congr_ae
        ((ae_mem_dilatedBody hk).mono fun _ hx => hx.2.1 i)
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  rw [integral_finsetSum _ (fun l _ => cell_integrable hk (i,l))] at hrow
  have hsum : (∑ _ : Fin k, ∫ x, x (i,j) ∂P) = (k : ℝ) :=
    (Finset.sum_congr rfl fun l _ => (hsymm l).symm).trans hrow
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change ∫ x, x (i,j) ∂P = 1
  apply mul_left_cancel₀ ha.ne'
  simpa using hsum

/-- The stationary one-cell conclusions of Lemma 10's tail estimate. -/
theorem cell_tail (hk : 0 < k) (hx4 : BodySurvivalLogConcave k) (p : Cell k) :
    Submultiplicative (cellSurvival k p) ∧
      (∫ x, (x p)^2 ∂bodyUniform k k) ≤ 2 ∧
      ∀ j : ℕ, cellSurvival k p (2 * j) ≤ (1 / 2 : ℝ)^j := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  have hpos : 0 ≤ᵐ[bodyUniform k k] (fun x : E k => x p) :=
    (cell_bounds hk p).mono fun _ hx => hx.1
  have hS := survival_submultiplicative hpos (hx4 p)
  exact ⟨hS, secondMoment_le_two hpos (cell_integrable hk p) (cell_sq_integrable hk p)
    (cell_mean hk p) hS, survival_dyadic hpos (cell_integrable hk p) (cell_mean hk p) hS⟩

/-- The all-cell union bound at the dyadic survival levels, under the equilibrium law. -/
theorem cell_tail_union (hk : 0 < k) (hx4 : BodySurvivalLogConcave k) (j : ℕ) :
    bodyUniform k k {x | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} ≤
      ENNReal.ofReal ((k : ℝ)^2 * (1 / 2 : ℝ)^j) := by
  have := bodyUniform_prob hk (by exact_mod_cast hk : 0 < (k : ℝ))
  let S (p : Cell k) : Set (E k) := {x | (2 : ℝ) * j ≤ x p}
  have ht (p : Cell k) : bodyUniform k k (S p) ≤ ENNReal.ofReal ((1 / 2 : ℝ)^j) := by
    have h := ENNReal.ofReal_le_ofReal ((cell_tail hk hx4 p).2.2 j)
    simpa [cellSurvival, survival, measureReal_def, S] using h
  rw [show {x : E k | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} = ⋃ p, S p by ext x; simp [S]]
  calc
    _ ≤ ∑ p, bodyUniform k k (S p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Cell k, ENNReal.ofReal ((1 / 2 : ℝ)^j) := Finset.sum_le_sum fun p _ => ht p
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp [Fintype.card_prod, pow_two]

/-- In particular the stationary probability of a cell above `(log k)^2` vanishes. -/
theorem cell_tail_log_sq (hx4 : ∀ k ≥ 2, BodySurvivalLogConcave k) :
    Tendsto (fun k : ℕ =>
      bodyUniform k k {x | ∃ p : Cell k, (Real.log k)^2 < x p}) atTop (𝓝 0) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (k : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using ENNReal.tendsto_ofReal (h.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (6 / Real.log 2)] with k hk hL
  have hk₀ : 0 < k := by omega
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk₀
  change 6 / Real.log 2 ≤ Real.log k at hL
  have hlog₀ : 0 ≤ Real.log k := (by positivity : 0 ≤ 6 / Real.log 2).trans hL
  let a := 3 * Real.log k / Real.log 2
  let j := ⌊a⌋₊
  have ha : 0 ≤ a := by positivity
  have hjlo : a < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjhi : (j : ℝ) ≤ a := Nat.floor_le ha
  have hlevel : 2 * (j : ℝ) ≤ (Real.log k)^2 := by
    calc
      _ ≤ 2 * a := mul_le_mul_of_nonneg_left hjhi (by norm_num)
      _ = (6 / Real.log 2) * Real.log k := by dsimp [a]; ring
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hL hlog₀
  have h_exp : -(j : ℝ) * Real.log 2 ≤ Real.log 2 - 3 * Real.log k := by
    have h := mul_le_mul_of_nonneg_right hjlo.le hlog₂.le
    have haL : a * Real.log 2 = 3 * Real.log k := div_mul_cancel₀ _ hlog₂.ne'
    rw [haL, add_mul, one_mul] at h
    linarith
  have hrpow : (1 / 2 : ℝ)^j ≤ 2 * ((k : ℝ)^3)⁻¹ := by
    have h := Real.exp_le_exp.mpr h_exp
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hkr,
      div_eq_mul_inv] at h
    simpa [one_div, inv_pow] using h
  calc
    _ ≤ bodyUniform k k {x | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} := by
      apply measure_mono
      rintro x ⟨p, hp⟩
      exact ⟨p, hlevel.trans hp.le⟩
    _ ≤ ENNReal.ofReal ((k : ℝ)^2 * (1 / 2 : ℝ)^j) := cell_tail_union hk₀ (hx4 k hk) j
    _ ≤ ENNReal.ofReal (2 * (k : ℝ)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (k : ℝ)^2 * (2 * ((k : ℝ)^3)⁻¹) :=
          mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
        _ = _ := by field_simp

end Body

open MeasureTheory
variable {k : ℕ}

/-- By cell_mean both means are one on the dilated body. -/
def cellCov (p q : Cell k) : ℝ :=
  (∫ x, x p * x q ∂bodyUniform k k) - 1

theorem cellCov_diag_le (hk : 0 < k) (hx : BodySurvivalLogConcave k) (p : Cell k) :
    cellCov p p ≤ 1 := by
  unfold cellCov
  rw [sub_le_iff_le_add]
  simpa [sq] using (show (∫ x, (x p)^2 ∂bodyUniform k k) ≤ 1 + 1 by
    norm_num
    exact (cell_tail hk hx p).2.1)

theorem cellCov_permute (hk : 0 < k) (σ τ : Equiv.Perm (Fin k)) (p q : Cell k) :
    cellCov p q = cellCov (σ p.1, τ p.2) (σ q.1, τ q.2) := by
  have h := integral_map (μ := bodyUniform k k) (φ := permute σ τ)
    (f := fun x : E k => x p * x q)
    (permute σ τ).continuous_of_finiteDimensional.aemeasurable
    ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).mul
      (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) q)).aestronglyMeasurable
  rw [map_bodyUniform_permute hk (by exact_mod_cast hk : 0 < (k : ℝ))] at h
  exact congrArg (fun z : ℝ => z - 1) h

theorem cellCov_sum (hk : 0 < k) (p : Cell k) (f : Fin k → Cell k)
    (hf : ∀ x ∈ Body k k, ∑ j, x (f j) = (k : ℝ)) :
    ∑ j, cellCov p (f j) = 0 := by
  have ha : 0 < (k : ℝ) := by exact_mod_cast hk
  have := bodyUniform_prob hk ha
  have hm : ∀ᵐ x ∂bodyUniform k k, x ∈ Body k k := by
    rw [← bodyUniform_support hk ha]
    exact Measure.support_mem_ae
  have hb (x : E k) (hx : x ∈ Body k k) (q : Cell k) : x q ≤ (k : ℝ) := by
    rcases q with ⟨i,j⟩
    rw [← hx.2.1 i]
    exact Finset.single_le_sum (fun l _ => hx.1 (i,l)) (Finset.mem_univ j)
  have hi (j : Fin k) : Integrable (fun x : E k => x p * x (f j)) (bodyUniform k k) := by
    refine (integrable_const ((k : ℝ) * k)).mono'
      ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).mul
        (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) (f j))).aestronglyMeasurable ?_
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hx.1 _) (hx.1 _))]
    exact mul_le_mul (hb x hx _) (hb x hx _) (hx.1 _) ha.le
  have he : (∫ x, ∑ j, x p * x (f j) ∂bodyUniform k k) =
      ∫ x, x p * (k : ℝ) ∂bodyUniform k k := by
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    rw [← Finset.mul_sum, hf x hx]
  rw [integral_finsetSum _ (fun j _ => hi j), integral_mul_const, cell_mean hk] at he
  simp only [cellCov, Finset.sum_sub_distrib, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul, sub_self]

private theorem off_sum (g : Fin k → ℝ) (i j : Fin k) (hs : ∑ l, g l = 0)
    (hc : ∀ l, l ≠ i → g l = g j) :
    ((k : ℝ) - 1) * g j = -g i := by
  have h : ∑ l, g l = ∑ l, (g j + if i = l then g i - g j else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases e : l = i
    · subst l
      simp
    · simp [Ne.symm e, hc l e]
  rw [hs] at h
  simp [Finset.sum_add_distrib] at h
  linarith

theorem cellCov_other_col (hk : 0 < k) (i j r s : Fin k) (hs : s ≠ j) :
    ((k : ℝ) - 1) * cellCov (i,j) (r,s) = -cellCov (i,j) (r,j) := by
  refine off_sum (fun l => cellCov (i,j) (r,l)) j s
    (cellCov_sum hk (i,j) (fun l => (r,l)) (fun _ hx => hx.2.1 r)) ?_
  intro l hl
  simpa [Equiv.swap_apply_of_ne_of_ne hl.symm hs.symm] using
    cellCov_permute hk 1 (Equiv.swap l s) (i,j) (r,l)

theorem cellCov_other_row (hk : 0 < k) (i j r s : Fin k) (hr : r ≠ i) :
    ((k : ℝ) - 1) * cellCov (i,j) (r,s) = -cellCov (i,j) (i,s) := by
  refine off_sum (fun l => cellCov (i,j) (l,s)) i r
    (cellCov_sum hk (i,j) (fun l => (l,s)) (fun _ hx => hx.2.2 s)) ?_
  intro l hl
  simpa [Equiv.swap_apply_of_ne_of_ne hl.symm hr.symm] using
    cellCov_permute hk (Equiv.swap l r) 1 (i,j) (l,s)

theorem cellCov_disjoint (hk : 0 < k) (i j r s : Fin k) (hr : r ≠ i) (hs : s ≠ j) :
    ((k : ℝ) - 1)^2 * cellCov (i,j) (r,s) = cellCov (i,j) (i,j) := by
  rw [sq, mul_assoc, cellCov_other_col hk i j r s hs, mul_neg,
    cellCov_other_row hk i j r j hr, neg_neg]

private theorem contract_zero_sum (a w : Fin k → ℝ) (i : Fin k)
    (hw : ∑ j, w j = 0) (ha : ∀ j, j ≠ i → ((k : ℝ) - 1) * a j = -a i) :
    ((k : ℝ) - 1) * (∑ j, a j * w j) = k * (a i * w i) := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ j, ((if i = j then (k : ℝ) * (a i * w i) else 0) - a i * w j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst j
        rw [ite_eq_left rfl]
        ring
      · rw [ite_eq_right (Ne.symm h), ← mul_assoc, ha j h, neg_mul, zero_sub]
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw]; simp

def CovOn (k : ℕ) (c : ℝ) : Prop :=
  ∀ (w : V k) (p : Cell k), ∑ q, cellCov p q * w.val q = c * w.val p

theorem cellCov_scalar (hk : 2 ≤ k) (p : Cell k) :
    CovOn k ((k : ℝ)^2 * cellCov p p / ((k : ℝ) - 1)^2) := by
  have hp : 0 < k := by omega
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : ((k : ℝ) - 1)^2 ≠ 0 := by exact pow_ne_zero _ (by linarith)
  rintro w ⟨i,j⟩
  have hd : cellCov p p = cellCov (i,j) (i,j) := by
    simpa using cellCov_permute hp (Equiv.swap p.1 i) (Equiv.swap p.2 j) p p
  rw [hd, div_mul_eq_mul_div, eq_div_iff hn, mul_comm, Fintype.sum_prod_type,
    sq ((k : ℝ) - 1), mul_assoc, Finset.mul_sum ((Finset.univ : Finset (Fin k))) ]
  have hrow (r : Fin k) := contract_zero_sum (fun s => cellCov (i,j) (r,s))
    (fun s => w.val (r,s)) j (w.property.1 r) (cellCov_other_col hp i j r)
  simp_rw [hrow]
  have hcol := contract_zero_sum (fun r => cellCov (i,j) (r,j))
    (fun r => w.val (r,j)) i (w.property.2 j) (fun r => cellCov_other_row hp i j r j)
  rw [← Finset.mul_sum, mul_left_comm, hcol]
  ring

theorem cellCov_scalar_le_four (hk : 2 ≤ k) (hx : BodySurvivalLogConcave k) (p : Cell k) :
    (k : ℝ)^2 * cellCov p p / ((k : ℝ) - 1)^2 ≤ 4 := by
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (k : ℝ) - 1))).2
  have h := mul_le_mul_of_nonneg_left (cellCov_diag_le (by omega) hx p) (sq_nonneg (k : ℝ))
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 3 * (k : ℝ) - 2 by linarith)]

theorem cellCov_diag_pos (hk : 2 ≤ k) (p : Cell k) : 0 < cellCov p p := by
  have hp : 0 < k := by omega
  have ha : 0 < (k : ℝ) := by exact_mod_cast hp
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have := bodyUniform_prob hp ha
  let μ := bodyUniform k k
  have hm : ∀ᵐ x ∂μ, x ∈ Body k k := by
    rw [← bodyUniform_support hp ha]
    exact Measure.support_mem_ae
  have hi (f : E k → ℝ) (hf : Continuous f) : Integrable f μ := by
    have h : IntegrableOn f (Body k k) μ :=
      hf.continuousOn.integrableOn_compact (compact_body k k)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at h
  let f := fun x : E k => x p * x p - 2 * x p + 1
  have hc := PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p
  have hf : Continuous f := ((hc.mul hc).sub (continuous_const.mul hc)).add continuous_const
  have he : cellCov p p = ∫ x, f x ∂μ := by
    have h₁ : Integrable (fun x : E k => x p * x p) μ := hi _ (hc.mul hc)
    have h₂ : Integrable (fun x : E k => 2 * x p) μ := hi _ ((continuous_const (y := (2 : ℝ))).mul hc)
    have h₃ : Integrable (fun _ : E k => (1 : ℝ)) μ := integrable_const _
    unfold f
    rw [integral_add (show Integrable (fun x : E k => x p * x p - 2 * x p) μ from h₁.sub h₂) h₃, integral_sub h₁ h₂, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold cellCov μ
    rw [cell_mean hp]
    ring
  rw [he, integral_pos_iff_support_of_nonneg (show 0 ≤ f from fun x => by
    change 0 ≤ x p * x p - 2 * x p + 1
    nlinarith [sq_nonneg (x p - 1)]) (hi f hf)]
  let z : E k := WithLp.toLp 2 fun q => if q.1 = q.2 then (k : ℝ) else 0
  have hz : z ∈ μ.support := by
    unfold μ
    rw [bodyUniform_support hp ha]
    refine ⟨fun q => ?_, fun i => ?_, fun j => ?_⟩
    · change 0 ≤ if q.1 = q.2 then (k : ℝ) else 0
      split <;> positivity
    · simp [rowSum, z]
    · simp [colSum, z]
  apply (Measure.mem_support_iff_forall z).mp hz
  apply hf.isOpen_support.mem_nhds
  change z p * z p - 2 * z p + 1 ≠ 0
  have h : z p = (if p.1 = p.2 then (k : ℝ) else 0) := rfl
  rw [h]
  split <;> nlinarith [sq_nonneg ((k : ℝ) - 2)]

/-- Covariance input for the window estimates, independent of Cheeger bounds. -/
theorem scaled_covariance (hk : 2 ≤ k) (hx : BodySurvivalLogConcave k) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ CovOn k ((k : ℝ)^2 * v / d k) ∧
      0 < (k : ℝ)^2 * v / d k ∧ (k : ℝ)^2 * v / d k ≤ 4 := by
  let i : Fin k := ⟨0, by omega⟩
  have hv := cellCov_diag_pos hk (i,i)
  refine ⟨_, hv, cellCov_diag_le (by omega) hx (i,i), ?_⟩
  have hd : (d k : ℝ) = ((k : ℝ) - 1)^2 := by
    simp [d, Nat.cast_sub (show 1 ≤ k by omega)]
  rw [hd]
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨cellCov_scalar hk (i,i), div_pos (mul_pos (by positivity) hv)
    (sq_pos_of_pos (by linarith)), cellCov_scalar_le_four hk hx (i,i)⟩

section Partition
variable {Y A L : ℝ≥0 → E k}

/-- Left sums before normalization by the number of cells. -/
def energyLeftSum (Y F : ℝ≥0 → E k) (τ : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ⟪«Π» k (Y (τ i)), F (τ (i + 1)) - F (τ i)⟫

def energySquareSum (Y : ℝ≥0 → E k) (τ : ℕ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖Y (τ (i + 1)) - Y (τ i)‖ ^ 2

/-- Pathwise telescoping, with no exceptional set depending on partition times. -/
theorem energy_partition
    (he : ∀ s t, Y t - Y s = «Π» k (A t - A s) + «Π» k (L t - L s))
    (τ : ℕ → ℝ≥0) (n : ℕ) :
    ‖Y (τ n)‖ ^ 2 - ‖Y (τ 0)‖ ^ 2 =
      2 * energyLeftSum Y A τ n + 2 * energyLeftSum Y L τ n + energySquareSum Y τ n := by
  rw [← Finset.sum_range_sub (fun i => ‖Y (τ i)‖ ^ 2) n]
  unfold energyLeftSum energySquareSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let s := τ i
  let t := τ (i + 1)
  have h := norm_add_sq_real (Y s) (Y t - Y s)
  rw [add_sub_cancel, he s t, inner_add_right, ← proj_symmetric, ← proj_symmetric] at h
  rw [he]
  change ‖Y t‖ ^ 2 - ‖Y s‖ ^ 2 = _
  dsimp [s, t] at *
  linarith

/-- Pass to a common converging subsequence of the noise, push and quadratic sums. -/
theorem energy_increment_of_limits (hk : 0 < k)
    (he : ∀ s t, Y t - Y s = «Π» k (A t - A s) + «Π» k (L t - L s))
    {s t : ℝ≥0} {τ : ℕ → ℕ → ℝ≥0} {n : ℕ → ℕ}
    (hs : ∀ j, τ j 0 = s) (ht : ∀ j, τ j (n j) = t)
    {m : ℝ}
    (ha : Tendsto (fun j => 2 / (k : ℝ)^2 * energyLeftSum Y A (τ j) (n j)) atTop (𝓝 m))
    (hl : Tendsto (fun j => energyLeftSum Y L (τ j) (n j)) atTop
      (𝓝 (-(k : ℝ)^2 * (meanPush (L t) - meanPush (L s)))))
    (hq : Tendsto (fun j => energySquareSum Y (τ j) (n j)) atTop
      (𝓝 (2 * (d k : ℝ) * ((t : ℝ) - s)))) :
    energyQ (Y t) - energyQ (Y s) =
      2 * energyGamma k * ((t : ℝ) - s) - 2 * (meanPush (L t) - meanPush (L s)) + m := by
  have hlim := (ha.add (hl.const_mul (2 / (k : ℝ)^2))).add (hq.div_const ((k : ℝ)^2))
  have hval : energyQ (Y t) - energyQ (Y s) =
      m + 2 / (k : ℝ)^2 * (-(k : ℝ)^2 * (meanPush (L t) - meanPush (L s))) +
        2 * (d k : ℝ) * ((t : ℝ) - s) / (k : ℝ)^2 := by
    apply tendsto_nhds_unique _ hlim
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
    have h := energy_partition he (τ j) (n j)
    rw [ht, hs] at h
    unfold energyQ
    rw [← sub_div, h]
    ring
  rw [hval, energyGamma]
  field_simp
  ring

end Partition
def tableTrace (x : E k) : ℝ := ∑ i, x (i,i)

theorem dist_identity_sq (x : E k) :
    dist x (identityTable k) ^ 2 = k + ‖x‖ ^ 2 - 2 * tableTrace x := by
  have hi : ‖identityTable k‖ ^ 2 = (k : ℝ) := by
    rw [norm_sq, Fintype.sum_prod_type]
    simp [identityTable, ite_pow]
  have ht : ⟪x, identityTable k⟫ = tableTrace x := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp [identityTable, tableTrace, RCLike.inner_apply]
  rw [dist_eq_norm, norm_sub_sq_real, hi, ht]
  ring

namespace Early

private theorem in_body (hk : 0 < k) :
    ∀ᵐ x ∂bodyUniform k 1, x ∈ Body k 1 := by
  rw [← bodyUniform_support hk one_pos]
  exact Measure.support_mem_ae

private theorem coord_integrable (hk : 0 < k) (p : Cell k) :
    Integrable (fun x : E k => x p) (bodyUniform k 1) := by
  have := bodyUniform_prob hk one_pos
  refine (integrable_const (1 : ℝ)).mono'
    (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).aestronglyMeasurable ?_
  filter_upwards [in_body hk] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 p)]
  exact (Finset.single_le_sum (fun j _ => hx.1 (p.1,j)) (Finset.mem_univ p.2)).trans_eq
    (hx.2.1 p.1)

private theorem trace_integrable (hk : 0 < k) : Integrable tableTrace (bodyUniform k 1) :=
  integrable_finsetSum _ fun i _ => coord_integrable hk (i,i)

end Early

/-- Column symmetry and unit row sums give mean trace one on the original body. -/
theorem integral_tableTrace (hk : 0 < k) : ∫ x, tableTrace x ∂bodyUniform k 1 = 1 := by
  let μ := bodyUniform k 1
  have : IsProbabilityMeasure μ := bodyUniform_prob hk one_pos
  have hdiag (i : Fin k) : (k : ℝ) * (∫ x, x (i,i) ∂μ) = 1 := by
    have hperm (j : Fin k) : (∫ x, x (i,i) ∂μ) = ∫ x, x (i,j) ∂μ := by
      let e := permute (1 : Equiv.Perm (Fin k)) (Equiv.swap i j)
      have he : μ.map e = μ := map_bodyUniform_permute hk one_pos _ _
      have h := integral_map (μ := μ) (φ := e) (f := fun x : E k => x (i,i))
        e.continuous_of_finiteDimensional.aemeasurable
        (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) (i,i)).aestronglyMeasurable
      rw [he] at h
      simpa [e, permute] using h
    calc
      _ = ∑ _j : Fin k, ∫ x, x (i,i) ∂μ := by simp
      _ = ∑ j, ∫ x, x (i,j) ∂μ := Finset.sum_congr rfl fun j _ => hperm j
      _ = ∫ x, ∑ j, x (i,j) ∂μ :=
        (integral_finsetSum _ fun j _ => Early.coord_integrable hk (i,j)).symm
      _ = ∫ _ : E k, (1 : ℝ) ∂μ := integral_congr_ae
        ((Early.in_body hk).mono fun _ hx => hx.2.1 i)
      _ = 1 := by simp
  change ∫ x, (∑ i, x (i,i)) ∂μ = 1
  rw [integral_finsetSum _ fun i _ => Early.coord_integrable hk (i,i)]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)
  rw [Finset.mul_sum]
  unfold μ at hdiag
  simp [hdiag]

/-- The closed ball test, parametrized by its squared-radius deficit. -/
def earlyBall (k : ℕ) (A : ℝ) := {x : E k | dist x (identityTable k) ^ 2 ≤ k - A}

theorem measurableSet_earlyBall (k : ℕ) (A : ℝ) : MeasurableSet (earlyBall k A) :=
  measurableSet_le (by fun_prop) measurable_const

theorem earlyBall_equilibrium (hk : 0 < k) {A : ℝ} (hA : 0 < A) :
    (bodyUniform k 1).real (earlyBall k A) ≤ 2 / A := by
  have := bodyUniform_prob hk one_pos
  have hpos : 0 ≤ᵐ[bodyUniform k 1] tableTrace :=
    (Early.in_body hk).mono fun _ hx => Finset.sum_nonneg fun i _ => hx.1 (i,i)
  have hm := mul_meas_ge_le_integral_of_nonneg hpos (Early.trace_integrable hk) (A/2)
  rw [integral_tableTrace hk] at hm
  have hsub : earlyBall k A ⊆ {x : E k | A/2 ≤ tableTrace x} := by
    intro x hx
    change dist x (identityTable k) ^ 2 ≤ (k : ℝ) - A at hx
    rw [dist_identity_sq] at hx
    change A/2 ≤ tableTrace x
    linarith [sq_nonneg ‖x‖]
  refine (measureReal_mono hsub).trans ((le_div_iff₀ hA).mpr ?_)
  linarith
theorem radial_step {x y a l : E k}
    (hx : «Π» k x = x) (hy : «Π» k y = y)
    (he : y - «Π» k l = x + «Π» k a) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 ≤ 2 * ⟪x, a⟫ + ‖«Π» k a‖ ^ 2 + 2 * ⟪y, l⟫ := by
  have h := congrArg (fun v => ‖v‖ ^ 2) he
  rw [norm_sub_sq_real, norm_add_sq_real, ← proj_symmetric, hy, ← proj_symmetric, hx] at h
  linarith [sq_nonneg ‖«Π» k l‖]

theorem early_clock (hk : 2 ≤ k) {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ) ^ 2) :
    2 * (d k : ℝ) * t ≤ k - 2 * A ∧ 16 * k * t ≤ 8 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : (d k : ℝ) ≤ (k : ℝ) ^ 2 := by
    unfold d
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le k 1) 2
  constructor
  · calc
      _ ≤ 2 * (k : ℝ) ^ 2 * (1 / (2 * k) - A / (k : ℝ) ^ 2) :=
        mul_le_mul (by gcongr) ht' ht (by positivity)
      _ = _ := by field_simp
  · have ht'' := ht'.trans (sub_le_self _ (show 0 ≤ A / (k : ℝ) ^ 2 by positivity))
    field_simp at ht''
    linarith


/-- Inward sign for an active coordinate. L multiplies the projected coordinate
vector itself, without normalization to unit length. -/
theorem inward {a : ℝ} {x y : E k} (hx : x ∈ Body k a) (hy : y ∈ Body k a)
    (i j : Fin k) (hz : x (i,j) = 0) :
    0 ≤ ⟪«Π» k (cellUnit i j), y - x⟫ := by
  have h : y - x ∈ V k := by
    constructor
    · intro r
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hy.2.1 r).trans (hx.2.1 r).symm)
    · intro c
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hy.2.2 c).trans (hx.2.2 c).symm)
  rw [proj_symmetric, show «Π» k (y - x) = y - x from
    (V k).starProjection_eq_self_iff.mpr h, PiLp.inner_apply, Fintype.sum_prod_type]
  simpa [cellUnit, RCLike.inner_apply, hz] using hy.1 (i,j)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
set_option backward.isDefEq.respectTransparency false
def IsIsotropicLaw (μ : Measure F) : Prop :=
  ∀ v : F, MemLp (fun x => ⟪v, x⟫) 2 μ ∧
    (∫ x, ⟪v, x⟫ ∂μ = 0) ∧ (∫ x, ⟪v, x⟫ ^ 2 ∂μ = ‖v‖ ^ 2)
private theorem gap_integrable (hk : 0 < k) {f : V k → ℝ} (hf : Continuous f) :
    Integrable f (relativeUniform k k) := by
  have := relativeUniform_prob hk (show 0 < (k : ℝ) by exact_mod_cast hk)
  have hm : ∀ᵐ x ∂relativeUniform k k, x ∈ relativeBody k k :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k k).measurableSet) _
  have h : IntegrableOn f (relativeBody k k) (relativeUniform k k) :=
    hf.continuousOn.integrableOn_compact (compact_relativeBody k k)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at h

private theorem coord_cont (p : Cell k) : Continuous (fun x : V k => x.val p) :=
  (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).comp continuous_subtype_val

private theorem translated_cell (hk : 0 < k) (p : Cell k) (x : V k) :
    translate (k : ℝ) x p = 1 + x.val p := by
  change (k : ℝ) / k + x.val p = _
  rw [div_self (by positivity)]

theorem relative_cell_mean (hk : 0 < k) (p : Cell k) :
    ∫ x : V k, x.val p ∂relativeUniform k k = 0 := by
  have := relativeUniform_prob hk (show 0 < (k : ℝ) by exact_mod_cast hk)
  have h := cell_mean hk p
  rw [bodyUniform, integral_map continuous_translate.aemeasurable
    (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).aestronglyMeasurable] at h
  simp_rw [translated_cell hk] at h
  rw [integral_add (integrable_const _) (gap_integrable hk (coord_cont p)),
    integral_const, probReal_univ, one_smul] at h
  linarith

theorem relative_cell_cov (hk : 0 < k) (p q : Cell k) :
    (∫ x : V k, x.val p * x.val q ∂relativeUniform k k) = cellCov p q := by
  have := relativeUniform_prob hk (show 0 < (k : ℝ) by exact_mod_cast hk)
  have hc (r : Cell k) := PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) r
  unfold cellCov bodyUniform
  rw [integral_map (f := fun x : E k => x p * x q) continuous_translate.aemeasurable
    ((hc p).mul (hc q)).aestronglyMeasurable]
  have he (x : V k) : translate (k : ℝ) x p * translate (k : ℝ) x q =
      1 + x.val p + x.val q + x.val p * x.val q := by
    rw [translated_cell hk, translated_cell hk]; ring
  simp_rw [he]
  rw [integral_add (gap_integrable hk (by fun_prop)) (gap_integrable hk (by fun_prop)),
    integral_add (gap_integrable hk (by fun_prop)) (gap_integrable hk (coord_cont q)),
    integral_add (integrable_const _) (gap_integrable hk (coord_cont p)),
    relative_cell_mean hk, relative_cell_mean hk, integral_const, probReal_univ, one_smul]
  ring

private theorem gap_inner (v x : V k) :
    ⟪v, x⟫ = ∑ p, x.val p * v.val p := by
  change ⟪v.val, x.val⟫ = _
  simp [PiLp.inner_apply, RCLike.inner_apply]

theorem relative_inner_mean (hk : 0 < k) (v : V k) :
    ∫ x, ⟪v, x⟫ ∂relativeUniform k k = 0 := by
  simp_rw [gap_inner]
  rw [integral_finsetSum _ (fun p _ => (gap_integrable hk (coord_cont p)).mul_const _)]
  simp [integral_mul_const, relative_cell_mean hk]

theorem CovOn.inner_sq {c : ℝ} (h : CovOn k c) (hk : 0 < k) (v : V k) :
    (∫ x, ⟪v, x⟫ ^ 2 ∂relativeUniform k k) = c * ‖v‖ ^ 2 := by
  have he (p : Cell k) : (∫ x : V k, x.val p * ⟪v, x⟫ ∂relativeUniform k k) =
      c * v.val p := by
    simp_rw [gap_inner, Finset.mul_sum, ← mul_assoc]
    rw [integral_finsetSum _ (fun q _ => gap_integrable hk (by fun_prop))]
    simp_rw [integral_mul_const, relative_cell_cov hk]
    exact h v p
  have hex (x : V k) : ⟪v, x⟫ ^ 2 = ∑ p, (x.val p * ⟪v, x⟫) * v.val p := by
    rw [sq, gap_inner v x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hex]
  rw [integral_finsetSum _ (fun p _ => gap_integrable hk (by fun_prop)),
    ← real_inner_self_eq_norm_sq, gap_inner, Finset.mul_sum]
  simp_rw [integral_mul_const, he, mul_assoc]

def isotropicScale (k : ℕ) (c : ℝ) : V k →L[ℝ] V k :=
  (Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ (V k)

theorem CovOn.isotropic {c : ℝ} (h : CovOn k c) (hk : 0 < k) (hc : 0 < c) :
    IsIsotropicLaw ((relativeUniform k k).map (isotropicScale k c)) := by
  intro v
  have h₁ : Continuous (fun x : V k => ⟪v, x⟫) := by fun_prop
  have h₂ : Continuous (fun x : V k => ⟪v, x⟫ ^ 2) := h₁.pow 2
  have ht := (isotropicScale k c).continuous
  have he (x : V k) : ⟪v, isotropicScale k c x⟫ = (Real.sqrt c)⁻¹ * ⟪v, x⟫ := by
    change ⟪v, (Real.sqrt c)⁻¹ • x⟫ = _
    rw [real_inner_smul_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq h₁.aestronglyMeasurable,
      integrable_map_measure h₂.aestronglyMeasurable ht.aemeasurable]
    exact gap_integrable hk (h₂.comp ht)
  · rw [integral_map ht.aemeasurable h₁.aestronglyMeasurable]
    simp_rw [he, integral_const_mul, relative_inner_mean hk, mul_zero]
  · rw [integral_map (f := fun x : V k => ⟪v, x⟫ ^ 2) ht.aemeasurable
      h₂.aestronglyMeasurable]
    simp_rw [he, mul_pow, integral_const_mul, h.inner_sq hk, inv_pow, Real.sq_sqrt hc.le]
    exact inv_mul_cancel_left₀ hc.ne' _

def SmoothGradient (f : V k → ℝ) (g : V k → V k) : Prop :=
  Continuous g ∧ ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x
def GapPI (μ : Measure (V k)) (C : ℝ) : Prop :=
  ∀ f g, SmoothGradient f g →
    (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) ≤ C * ∫ x, ‖g x‖^2 ∂μ

theorem GapPI.dilate {μ : Measure (V k)} {C : ℝ} (h : GapPI μ C) (r : ℝ) :
    GapPI (μ.map (fun x => r • x)) (C * r^2) := by
  intro f g hf
  let T : V k →L[ℝ] V k := r • ContinuousLinearMap.id ℝ (V k)
  have ht : Continuous (fun x : V k => r • x) := T.continuous
  have hs : SmoothGradient (fun x => f (r • x)) (fun x => r • g (r • x)) := by
    refine ⟨(hf.1.comp ht).const_smul r, fun x => ?_⟩
    have he : innerSL ℝ (r • g (r • x)) = (innerSL ℝ (g (T x))).comp T := by
      ext v
      change ⟪r • g (r • x), v⟫ = ⟪g (r • x), r • v⟫
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [he]
    exact (hf.2 (T x)).comp x T.hasFDerivAt
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.2 x).continuousAt
  have he (x : V k) : ‖r • g (r • x)‖^2 = r^2 * ‖g (r • x)‖^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hb := h _ _ hs
  simp_rw [he, integral_const_mul, ← mul_assoc] at hb
  rw [integral_map ht.aemeasurable hc.aestronglyMeasurable,
    integral_map (f := fun x => (f x - ∫ y, f (r • y) ∂μ)^2) ht.aemeasurable
      (by exact ((hc.sub continuous_const).pow 2).aestronglyMeasurable),
    integral_map (f := fun x => ‖g x‖^2) ht.aemeasurable
      (hf.1.norm.pow 2).aestronglyMeasurable]
  exact hb

theorem GapPI.unit {C : ℝ} (hk : 0 < k) (h : GapPI (relativeUniform k k) C) :
    GapPI (relativeUniform k 1) (C / (k : ℝ)^2) := by
  have ha : 0 < (k : ℝ) := by positivity
  let r := (k : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr ha
  let e := (LinearEquiv.smulOfNeZero ℝ (V k) r hr.ne').toContinuousLinearEquiv
  have he : e ⁻¹' relativeBody k (r * k) = relativeBody k k := by
    ext v
    rw [Set.mem_preimage, mem_relativeBody, mem_relativeBody]
    apply forall_congr'
    intro p
    change 0 ≤ r * k / (k : ℝ) + r * v.val p ↔ _
    rw [mul_div_assoc, ← mul_add, mul_nonneg_iff_of_pos_left hr]
  have hm : (relativeUniform k k).map (fun x => r • x) = relativeUniform k (r * k) :=
    map_relativeUniform hk ha (mul_pos hr ha) e he
  have hb := h.dilate r
  rw [hm, show r * (k : ℝ) = 1 from inv_mul_cancel₀ ha.ne'] at hb
  simpa [r, div_eq_mul_inv] using hb

open Filter
open scoped ENNReal Topology

private theorem concaveOn_log_toReal {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {f : X → ℝ≥0∞} (hf : TauCeti.LogConcave f) (hfin : ∀ x, f x ≠ ∞) :
    ConcaveOn ℝ {x | 0 < (f x).toReal} (fun x => Real.log (f x).toReal) := by
  refine ⟨?_, ?_⟩
  · convert hf.convex_gt 0 using 1
    ext x
    simp [ENNReal.toReal_pos_iff, lt_top_iff_ne_top, hfin x]
  · intro x hx y hy a b ha hb hab
    have hxy := ENNReal.toReal_mono (hfin (a • x + b • y)) (hf.rpow_mul_rpow_le ha hb hab)
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hxy
    have hx' : 0 < (f x).toReal ^ a := Real.rpow_pos_of_pos hx a
    have hy' : 0 < (f y).toReal ^ b := Real.rpow_pos_of_pos hy b
    have hlog := Real.log_le_log (mul_pos hx' hy') hxy
    rw [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hlog
    simpa [smul_eq_mul, mul_comm] using hlog

section Body

variable {k : ℕ} {a θ : ℝ}

/-- Normalized intrinsic volume inherits Prékopa–Leindler by convex restriction and scaling. -/
theorem relativeUniform_hasPrekopaLeindler (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (relativeUniform k a).HasPrekopaLeindler θ := by
  unfold relativeUniform
  exact ((TauCeti.hasPrekopaLeindler_volume (V k) hθ₀ hθ₁).restrict hθ₀ hθ₁
    (compact_relativeBody k a).isClosed.measurableSet (convex_relativeBody k a)).smul
    hθ₀ hθ₁ _

/-- Translation from the tangent space preserves the Prékopa–Leindler property. -/
theorem bodyUniform_hasPrekopaLeindler (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (bodyUniform k a).HasPrekopaLeindler θ := by
  refine (relativeUniform_hasPrekopaLeindler hθ₀ hθ₁).map (translate a)
    ⟨continuous_translate.measurable, rfl⟩ ?_
  intro x y
  have hc : (1 - θ) • center k a + θ • center k a = center k a := by
    rw [← add_smul, sub_add_cancel, one_smul]
  simp only [translate, Submodule.coe_add, Submodule.coe_smul, smul_add]
  nth_rewrite 1 [← hc]
  abel

/-- The stationary survival log-concavity holds for each
positive matrix size. The sections include their boundary. -/
theorem bodySurvivalLogConcave (hk : 0 < k) : BodySurvivalLogConcave k := by
  intro p
  let K : Set (ℝ × E k) := {z | z.1 ≤ z.2 p}
  have hK : MeasurableSet K := measurableSet_le measurable_fst
    ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).measurable.comp measurable_snd)
  have hconv : Convex ℝ K := by
    intro x hx y hy s t hs ht _
    change x.1 ≤ x.2 p at hx
    change y.1 ≤ y.2 p at hy
    change s * x.1 + t * y.1 ≤ s * x.2 p + t * y.2 p
    exact add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have : IsProbabilityMeasure (bodyUniform k k) := bodyUniform_prob hk (by exact_mod_cast hk)
  have h := hconv.logConcave_measure_preimage_prodMk
    (fun _ h₀ h₁ => bodyUniform_hasPrekopaLeindler (k := k) (a := (k : ℝ)) h₀ h₁) hK
  have hreal := concaveOn_log_toReal h (fun _ => measure_ne_top _ _)
  exact hreal.subset (fun _ hx => hx.2) (convex_Ici (0 : ℝ) |>.inter hreal.1)

end Body

variable {k : ℕ}

theorem cell_tail_proved (hk : 0 < k) (p : Cell k) :
    Submultiplicative (cellSurvival k p) ∧
      (∫ x, (x p)^2 ∂bodyUniform k k) ≤ 2 ∧
      ∀ j : ℕ, cellSurvival k p (2 * j) ≤ (1 / 2 : ℝ)^j :=
  cell_tail hk (bodySurvivalLogConcave hk) p

theorem cell_tail_union_proved (hk : 0 < k) (j : ℕ) :
    bodyUniform k k {x | ∃ p : Cell k, (2 : ℝ) * j ≤ x p} ≤
      ENNReal.ofReal ((k : ℝ)^2 * (1 / 2 : ℝ)^j) :=
  cell_tail_union hk (bodySurvivalLogConcave hk) j

theorem cell_tail_log_sq_proved :
    Tendsto (fun k : ℕ =>
      bodyUniform k k {x | ∃ p : Cell k, (Real.log k)^2 < x p}) atTop (𝓝 0) :=
  cell_tail_log_sq (fun _ hk => bodySurvivalLogConcave (by omega))

theorem scaled_covariance_proved (hk : 2 ≤ k) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ CovOn k ((k : ℝ)^2 * v / d k) ∧
      0 < (k : ℝ)^2 * v / d k ∧ (k : ℝ)^2 * v / d k ≤ 4 :=
  scaled_covariance hk (bodySurvivalLogConcave (by omega))


theorem normal_length (i j : Fin k) :
    ‖«Π» k (cellUnit i j)‖ = 1 - 1 / (k : ℝ) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  have hs : ‖«Π» k (cellUnit i j)‖ ^ 2 = (1 - 1 / (k : ℝ)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_symmetric, proj_idempotent,
      PiLp.inner_apply, Fintype.sum_prod_type]
    simp [show ∀ a b, cellUnit i j (a,b) =
      (if a = i then 1 else 0) * (if b = j then 1 else 0 : ℝ) from fun _ _ => rfl,
      RCLike.inner_apply, proj_cellUnit]
  exact (sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hk |>.trans (by norm_num)))).mp hs

theorem GapPI.mono {μ : Measure (V k)} {C D : ℝ} (h : GapPI μ C) (hle : C ≤ D) :
    GapPI μ D := fun f g hf => (h f g hf).trans
      (mul_le_mul_of_nonneg_right hle (integral_nonneg fun _ => sq_nonneg _))

theorem GapPI.from_isotropic {C c : ℝ} (hc : 0 < c)
    (h : GapPI ((relativeUniform k k).map (isotropicScale k c)) C) :
    GapPI (relativeUniform k k) (C * c) := by
  have hs := Real.sqrt_pos.mpr hc
  have hb := h.dilate (Real.sqrt c)
  have he : (fun x : V k => Real.sqrt c • x) ∘ isotropicScale k c = id := by
    ext x : 1
    change Real.sqrt c • ((Real.sqrt c)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [Measure.map_map (by fun_prop) (isotropicScale k c).continuous.measurable,
    he, Measure.map_id, Real.sq_sqrt hc.le] at hb
  exact hb

theorem isotropic_reduction (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 4 ∧
      IsIsotropicLaw ((relativeUniform k k).map (isotropicScale k c)) ∧
      ∀ C : ℝ, 0 ≤ C → GapPI ((relativeUniform k k).map (isotropicScale k c)) C →
        GapPI (relativeUniform k k) (C * 4) ∧ GapPI (relativeUniform k 1) (C * 4 / (k : ℝ)^2) := by
  obtain ⟨_, _, _, h, hp, hu⟩ := scaled_covariance_proved hk
  refine ⟨_, hp, hu, h.isotropic (by omega) hp, ?_⟩
  intro C hC hi
  have h' := (hi.from_isotropic hp).mono (mul_le_mul_of_nonneg_left hu hC)
  exact ⟨h', h'.unit (by omega)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem earlyBall_gap_of_moment (hk : 2 ≤ k) {A t : ℝ} (hA : 0 < A) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / (2 * k) - A / (k : ℝ)^2) {Z : Ω → E k} (hz : Measurable Z)
    {M : Ω → ℝ} (hr : ∀ᵐ w ∂μ, dist (Z w) (identityTable k)^2 ≤ 2 * d k * t + M w)
    (hi : Integrable (fun w => M w ^ 2) μ) (hb : (∫ w, M w ^ 2 ∂μ) ≤ 16 * k * t) :
    1 - 8 / A ^ 2 - 2 / A ≤
      μ.real {w | Z w ∈ earlyBall k A} - (bodyUniform k 1).real (earlyBall k A) := by
  obtain ⟨hd, h8⟩ := early_clock hk hA ht ht'
  have hsub : {w | Z w ∉ earlyBall k A} ≤ᵐ[μ] {w | A ^ 2 ≤ M w ^ 2} := by
    filter_upwards [hr] with w hw hn
    change ¬dist (Z w) (identityTable k) ^ 2 ≤ (k : ℝ) - A at hn
    exact pow_le_pow_left₀ hA.le (show A ≤ M w by linarith) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (A ^ 2)
  have hm : μ.real {w | Z w ∉ earlyBall k A} ≤ 8 / A ^ 2 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      ((le_div_iff₀' (sq_pos_of_pos hA)).mpr (hmarkov.trans (hb.trans h8)))
  have hc : μ.real {w | Z w ∉ earlyBall k A} = 1 - μ.real {w | Z w ∈ earlyBall k A} :=
    probReal_compl_eq_one_sub ((measurableSet_earlyBall k A).preimage hz)
  rw [hc] at hm
  exact sub_le_sub (by linarith) (earlyBall_equilibrium (by omega) hA)

theorem push_tail_of_energy (hk : 0 < k) {Y₀ Y : Ω → E k} {G N : Ω → ℝ}
    (h₀ : ∀ᵐ w ∂μ, Y₀ w ∈ Body k k)
    (he : ∀ᵐ w ∂μ, energyQ (Y w) - energyQ (Y₀ w) =
      2 * energyGamma k * (3 * k) - 2 * G w + N w)
    (hi : Integrable (fun w => N w ^ 2) μ) (hb : (∫ w, N w ^ 2 ∂μ) ≤ 24) :
    μ.real {w | 5 * k < G w} ≤ 24 / (3 * (k : ℝ))^2 := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : {w | 5 * k < G w} ≤ᵐ[μ] {w | (3 * (k : ℝ))^2 ≤ N w ^ 2} := by
    filter_upwards [h₀, he] with w hw hew hg
    change 5 * (k : ℝ) < G w at hg
    exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * k)
      (show 3 * (k : ℝ) ≤ N w by
        nlinarith [energyQ_le hk hw, energyQ_nonneg (Y w), energyGamma_le hk]) 2
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    ((3 * (k : ℝ))^2)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((le_div_iff₀' (by positivity)).mpr (hm.trans hb))

end ReflectedFiber.SquareReflection
