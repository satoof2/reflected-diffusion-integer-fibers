/- Approximating sums on a uniform grid: the noise integral and the quadratic variation of the
projected driver. -/
module
public import ReflectedFiber.Applications.SquareReflection.Doob
public import ReflectedFiber.Applications.SquareReflection.Increments
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Algebra.Order.Chebyshev

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ} {μ : Measure (Driver k)}

theorem RawBM.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℝ≥0 → Ω → E k} (h : RawBM P A) : IsProbabilityMeasure P :=
  (h.linear_isGaussianProcess 0).isProbabilityMeasure

/-- The driver filtration seen along the grid of mesh `δ`. -/
@[expose] def gridFiltration (k : ℕ) (δ : ℝ≥0) :
    Filtration ℕ (inferInstance : MeasurableSpace (Driver k)) where
  seq i := driverFiltration k (i * δ)
  mono' _ _ hij := (driverFiltration k).mono (by gcongr)
  le' i := (driverFiltration k).le _

theorem gridFiltration_apply (k : ℕ) (δ : ℝ≥0) (i : ℕ) :
    gridFiltration k δ i = driverFiltration k (i * δ) := rfl

/-- Increment over the `i`-th grid interval. -/
@[expose] def gridInc (δ : ℝ≥0) (i : ℕ) (w : Driver k) : E k := w ((i + 1 : ℕ) * δ) - w (i * δ)

private theorem grid_le (δ : ℝ≥0) (i : ℕ) : (i : ℝ≥0) * δ ≤ (i + 1 : ℕ) * δ := by
  gcongr
  exact Nat.le_succ i

private theorem grid_sub (δ : ℝ≥0) (i : ℕ) :
    (((i + 1 : ℕ) * δ : ℝ≥0) : ℝ) - ((i * δ : ℝ≥0) : ℝ) = δ := by
  push_cast
  ring

theorem driver_past_measurable {u s : ℝ≥0} (hu : u ≤ s) :
    StronglyMeasurable[driverFiltration k s] fun w : Driver k => w u := by
  have hc : Continuous fun w : Driver k => w u := continuous_eval_const u
  have h := (hc.measurable.comp (freezeDriver_measurable k s)).stronglyMeasurable
  have e : (fun w : Driver k => w u) =
      (fun w : Driver k => w u) ∘ (freezeDriver (k := k) s) := by
    funext w
    change w u = w (min u s)
    rw [min_eq_left hu]
  rw [e]
  exact h

theorem gridInc_measurable (δ : ℝ≥0) (i : ℕ) :
    StronglyMeasurable[gridFiltration k δ (i + 1)] (gridInc (k := k) δ i) :=
  (driver_past_measurable le_rfl).sub (driver_past_measurable (grid_le δ i))

/-! ### The noise integral -/

/-- Left-point sums of the noise integral. -/
@[expose] def noiseSum (δ : ℝ≥0) (H : ℕ → Driver k → E k) (n : ℕ) (w : Driver k) : ℝ :=
  ∑ i ∈ Finset.range n, ⟪H i w, gridInc δ i w⟫

private theorem noiseSum_succ_sub (δ : ℝ≥0) (H : ℕ → Driver k → E k) (n : ℕ) (w : Driver k) :
    noiseSum δ H (n + 1) w - noiseSum δ H n w = ∑ p, H n w p * gridInc δ n w p := by
  simp [noiseSum, Finset.sum_range_succ, PiLp.inner_apply, mul_comm]

section Linear
variable {δ : ℝ≥0} {H : ℕ → Driver k → E k} {R : ℝ}

private theorem coord_measurable
    (hH : ∀ i : ℕ, StronglyMeasurable[driverFiltration k (i * δ)] (H i)) (i : ℕ) (p : Cell k) :
    StronglyMeasurable[driverFiltration k (i * δ)] fun w => H i w p :=
  (PiLp.continuous_apply 2 _ p).comp_stronglyMeasurable (hH i)

private theorem coord_le (hR : ∀ i w, ‖H i w‖ ≤ R) (i : ℕ) (w : Driver k) (p : Cell k) :
    ‖H i w p‖ ≤ R := (PiLp.norm_apply_le (H i w) p).trans (hR i w)

theorem RawBM.noiseSum_orthIncr (h : RawBM μ (fun t w => w t))
    (hH : ∀ i : ℕ, StronglyMeasurable[driverFiltration k (i * δ)] (H i))
    (hR : ∀ i w, ‖H i w‖ ≤ R) :
    OrthIncr (gridFiltration k δ) (noiseSum δ H) μ := by
  have := h.isProbabilityMeasure
  have hL2 (i : ℕ) (p : Cell k) : MemLp (fun w : Driver k => gridInc δ i w p) 2 μ :=
    h.increment_memLp _ _ p (by simp)
  have hprod (i : ℕ) (p : Cell k) : MemLp (fun w => H i w p * gridInc δ i w p) 2 μ := by
    refine ((hL2 i p).norm.const_mul R).mono'
      (((coord_measurable hH i p).mono ((driverFiltration k).le _)).aestronglyMeasurable.mul
        (hL2 i p).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coord_le hR i w p) (norm_nonneg _)
  refine ⟨fun n => ?_, fun n => ?_, fun n φ hφ hφL => ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have hle : i + 1 ≤ n := Finset.mem_range.mp hi
    have h1 : StronglyMeasurable[gridFiltration k δ n] (H i) :=
      (hH i).mono ((gridFiltration k δ).mono (Nat.le_of_succ_le hle))
    have h2 : StronglyMeasurable[gridFiltration k δ n] (gridInc (k := k) δ i) :=
      (gridInc_measurable δ i).mono ((gridFiltration k δ).mono hle)
    exact h1.inner h2
  · refine memLp_finsetSum _ fun i _ => ?_
    have := memLp_finsetSum Finset.univ fun p (_ : p ∈ Finset.univ) => hprod i p
    convert this using 1
    funext w
    simp [PiLp.inner_apply, mul_comm]
  · simp only [noiseSum_succ_sub, Finset.mul_sum]
    have hz (p : Cell k) : Integrable (fun w => φ w * (H n w p * gridInc δ n w p)) μ ∧
        ∫ w, φ w * (H n w p * gridInc δ n w p) ∂μ = 0 := by
      refine ⟨hφL.integrable_mul (hprod n p), ?_⟩
      have := (h.integral_past_mul (grid_le δ n) (φ := fun w => φ w * H n w p)
        (hφ.mul (coord_measurable hH n p)) (g := fun x => x p) (measurable_pi_apply p)).1
      rw [h.increment_mean, mul_zero] at this
      simp only [mul_assoc] at this
      exact this
    rw [integral_finsetSum _ fun p _ => (hz p).1]
    simp [(hz _).2]

/-- Itô's isometry for one grid step, as an upper bound. -/
theorem RawBM.noiseSum_step (h : RawBM μ (fun t w => w t))
    (hH : ∀ i : ℕ, StronglyMeasurable[driverFiltration k (i * δ)] (H i))
    (hR : ∀ i w, ‖H i w‖ ≤ R) (n : ℕ) :
    ∫ w, (noiseSum δ H (n + 1) w - noiseSum δ H n w) ^ 2 ∂μ ≤ 2 * R ^ 2 * δ := by
  have := h.isProbabilityMeasure
  have hHi (p q : Cell k) : Integrable (fun w => H n w p * H n w q) μ := by
    refine (integrable_const (R * R)).mono' (((coord_measurable hH n p).mul
      (coord_measurable hH n q)).mono ((driverFiltration k).le _)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul (coord_le hR n w p) (coord_le hR n w q) (norm_nonneg _)
      ((norm_nonneg _).trans (coord_le hR n w p))
  have hΔ (p q : Cell k) : Integrable (fun w : Driver k => gridInc δ n w p * gridInc δ n w q) μ :=
    (h.increment_memLp _ _ p (r := 2) ENNReal.ofNat_ne_top).integrable_mul
      (h.increment_memLp _ _ q (r := 2) ENNReal.ofNat_ne_top)
  have hpq (p q : Cell k) :
      Integrable (fun w => H n w p * H n w q * (gridInc δ n w p * gridInc δ n w q)) μ ∧
      ∫ w, H n w p * H n w q * (gridInc δ n w p * gridInc δ n w q) ∂μ =
        (∫ w, H n w p * H n w q ∂μ) * if p = q then 2 * (δ : ℝ) else 0 := by
    have hm := h.integral_past_mul (grid_le δ n) (φ := fun w => H n w p * H n w q)
      ((coord_measurable hH n p).mul (coord_measurable hH n q))
      (g := fun x => x p * x q) (by fun_prop)
    have he := h.increment_mul (grid_le δ n) p q
    rw [grid_sub] at he
    refine ⟨hm.2 (hHi p q) (hΔ p q), hm.1.trans ?_⟩
    rw [he]
  have e : (fun w => (noiseSum δ H (n + 1) w - noiseSum δ H n w) ^ 2) = fun w =>
      ∑ p, ∑ q, H n w p * H n w q * (gridInc δ n w p * gridInc δ n w q) := by
    funext w
    rw [noiseSum_succ_sub, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [e, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hpq p q).1]
  simp_rw [integral_finsetSum _ fun q _ => (hpq _ q).1, (hpq _ _).2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, ← integral_finsetSum _ fun p _ => hHi p p]
  have hb : ∫ w, ∑ p, H n w p * H n w p ∂μ ≤ R ^ 2 := by
    refine (integral_mono (integrable_finsetSum _ fun p _ => hHi p p) (integrable_const (R ^ 2))
      fun w => ?_).trans (by simp)
    have h1 : ∑ p, H n w p * H n w p = ‖H n w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      rfl
    dsimp only
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR n w) 2
  nlinarith [δ.coe_nonneg]

theorem RawBM.noiseSum_sq_le (h : RawBM μ (fun t w => w t))
    (hH : ∀ i : ℕ, StronglyMeasurable[driverFiltration k (i * δ)] (H i))
    (hR : ∀ i w, ‖H i w‖ ≤ R) (n : ℕ) :
    ∫ w, noiseSum δ H n w ^ 2 ∂μ ≤ 2 * R ^ 2 * (n * δ) := by
  rw [(h.noiseSum_orthIncr hH hR).integral_sq (by funext w; simp [noiseSum])]
  refine (Finset.sum_le_sum fun i _ => h.noiseSum_step hH hR i).trans_eq ?_
  simp
  ring

end Linear

/-! ### Quadratic variation of the projected driver -/

theorem proj_norm_sq (x : E k) : ‖«Π» k x‖ ^ 2 = ⟪«Π» k x, x⟫ := by
  rw [← real_inner_self_eq_norm_sq, proj_symmetric, proj_idempotent, ← proj_symmetric]

theorem proj_norm_le (x : E k) : ‖«Π» k x‖ ≤ ‖x‖ := by
  have h := proj_norm_sq x
  have h1 := real_inner_le_norm («Π» k x) x
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x, norm_nonneg («Π» k x)]

private theorem proj_sq_expand (x : E k) :
    ‖«Π» k x‖ ^ 2 = ∑ p, ∑ q, «Π» k (cellUnit q.1 q.2) p * (x p * x q) := by
  have hx : x = ∑ q, x q • cellUnit q.1 q.2 := by
    ext p
    rcases p with ⟨a, b⟩
    simp [cellUnit, Fintype.sum_prod_type]
  have hp (p : Cell k) : «Π» k x p = ∑ q, x q * «Π» k (cellUnit q.1 q.2) p := by
    conv_lhs => rw [hx, map_sum]
    simp
  rw [proj_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hp]
  simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- Compensated squares of the projected increments. -/
@[expose] def quadSum (δ : ℝ≥0) (n : ℕ) (w : Driver k) : ℝ :=
  ∑ i ∈ Finset.range n, (‖«Π» k (gridInc δ i w)‖ ^ 2 - 2 * d k * δ)

private theorem quadSum_succ_sub (δ : ℝ≥0) (n : ℕ) (w : Driver k) :
    quadSum δ (n + 1) w - quadSum δ n w = ‖«Π» k (gridInc δ n w)‖ ^ 2 - 2 * d k * δ := by
  rw [quadSum, Finset.sum_range_succ, ← quadSum, add_sub_cancel_left]

theorem RawBM.proj_inc_mean (h : RawBM μ (fun t w => w t)) (hk : 0 < k) (δ : ℝ≥0) (i : ℕ) :
    ∫ w, ‖«Π» k (gridInc δ i w)‖ ^ 2 ∂μ = 2 * d k * δ := by
  have hΔ (p q : Cell k) : Integrable (fun w : Driver k => gridInc δ i w p * gridInc δ i w q) μ :=
    (h.increment_memLp _ _ p (r := 2) ENNReal.ofNat_ne_top).integrable_mul
      (h.increment_memLp _ _ q (r := 2) ENNReal.ofNat_ne_top)
  have he (p q : Cell k) : ∫ w, gridInc δ i w p * gridInc δ i w q ∂μ =
      if p = q then 2 * (δ : ℝ) else 0 := by
    have := h.increment_mul (grid_le δ i) p q
    rwa [grid_sub] at this
  simp_rw [proj_sq_expand]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hΔ p q).const_mul _]
  simp_rw [integral_finsetSum _ fun q _ => (hΔ _ q).const_mul _, integral_const_mul, he]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, energy_projection_trace hk]
  ring

private theorem norm_pow_four_le (x : E k) : (‖«Π» k x‖ ^ 2) ^ 2 ≤ (k : ℝ) ^ 2 * ∑ p, x p ^ 4 := by
  have h1 : ‖«Π» k x‖ ^ 2 ≤ ∑ p, x p ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (proj_norm_le x) 2).trans_eq ?_
    simp [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ (∑ p, x p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ (Finset.univ : Finset (Cell k)).card * ∑ p, (x p ^ 2) ^ 2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p => x p ^ 2)
    _ = _ := by
      simp only [← pow_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring

/-- A constant for the fourth moments of the projected increments. -/
def quadConst (k : ℕ) : ℝ := (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 * (4 * ∫ x, x ^ 4 ∂gaussianReal 0 1))

theorem quadConst_nonneg (k : ℕ) : 0 ≤ quadConst k := by
  have : 0 ≤ ∫ x, x ^ 4 ∂gaussianReal 0 1 := integral_nonneg fun x => by positivity
  unfold quadConst
  positivity

theorem gridInc_continuous (δ : ℝ≥0) (i : ℕ) : Continuous (gridInc (k := k) δ i) := by
  unfold gridInc
  fun_prop

theorem RawBM.proj_inc_fourth (h : RawBM μ (fun t w => w t)) (δ : ℝ≥0) (i : ℕ) :
    MemLp (fun w : Driver k => ‖«Π» k (gridInc δ i w)‖ ^ 2) 2 μ ∧
      ∫ w, (‖«Π» k (gridInc δ i w)‖ ^ 2) ^ 2 ∂μ ≤ quadConst k * δ ^ 2 := by
  have hm : AEStronglyMeasurable (fun w : Driver k => ‖«Π» k (gridInc δ i w)‖ ^ 2) μ :=
    ((((«Π» k).continuous.comp (gridInc_continuous δ i)).norm.pow 2).measurable).aestronglyMeasurable
  have h4 (p : Cell k) : Integrable (fun w : Driver k => gridInc δ i w p ^ 4) μ := by
    have := (h.increment_memLp (i * δ) ((i + 1 : ℕ) * δ) p (r := 4) (by simp)).integrable_norm_pow
      (by norm_num)
    refine this.congr (ae_of_all _ fun w => ?_)
    change |_| ^ 4 = _
    exact Even.pow_abs (by decide) _
  have hS : Integrable (fun w : Driver k => (k : ℝ) ^ 2 * ∑ p, gridInc δ i w p ^ 4) μ :=
    (integrable_finsetSum _ fun p _ => h4 p).const_mul _
  have hsq : Integrable (fun w : Driver k => (‖«Π» k (gridInc δ i w)‖ ^ 2) ^ 2) μ :=
    hS.mono' (hm.pow 2) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_pow_four_le _)
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hsq, (integral_mono hsq hS
    fun w => norm_pow_four_le _).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun p _ => h4 p]
  have he (p : Cell k) : ∫ w, gridInc δ i w p ^ 4 ∂μ =
      4 * (δ : ℝ) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
    have := h.increment_fourth (grid_le δ i) p
    rwa [grid_sub] at this
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, quadConst]
  push_cast
  ring

theorem RawBM.quadSum_orthIncr (h : RawBM μ (fun t w => w t)) (hk : 0 < k) (δ : ℝ≥0) :
    OrthIncr (gridFiltration k δ) (quadSum δ) μ := by
  have := h.isProbabilityMeasure
  refine ⟨fun n => ?_, fun n => ?_, fun n φ hφ hφL => ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
    have h2 : StronglyMeasurable[gridFiltration k δ n] (gridInc (k := k) δ i) :=
      (gridInc_measurable δ i).mono ((gridFiltration k δ).mono (Finset.mem_range.mp hi))
    exact ((((«Π» k).continuous.norm.pow 2).sub continuous_const).comp_stronglyMeasurable h2)
  · exact memLp_finsetSum _ fun i _ => (h.proj_inc_fourth δ i).1.sub (memLp_const _)
  · simp only [quadSum_succ_sub]
    have hm := (h.integral_past_mul (grid_le δ n) hφ
      (g := fun x => ‖«Π» k (WithLp.toLp 2 x)‖ ^ 2 - 2 * d k * δ) (by
        have : Continuous fun x : Cell k → ℝ => ‖«Π» k (WithLp.toLp 2 x)‖ ^ 2 - 2 * d k * δ :=
          ((((«Π» k).continuous.comp (PiLp.continuous_toLp 2 _)).norm.pow 2).sub continuous_const)
        exact this.measurable)).1
    have hz : ∫ w, (‖«Π» k (gridInc δ n w)‖ ^ 2 - 2 * d k * δ) ∂μ = 0 := by
      rw [integral_sub ((h.proj_inc_fourth δ n).1.integrable one_le_two) (integrable_const _),
        h.proj_inc_mean hk]
      simp
    exact hm.trans (by rw [show (∫ w : Driver k, (‖«Π» k (WithLp.toLp 2 fun p =>
      w ((n + 1 : ℕ) * δ) p - w (n * δ) p)‖ ^ 2 - 2 * d k * δ) ∂μ) = 0 from hz, mul_zero])

theorem RawBM.quadSum_sq_le (h : RawBM μ (fun t w => w t)) (hk : 0 < k) (δ : ℝ≥0) (n : ℕ) :
    ∫ w, quadSum δ n w ^ 2 ∂μ ≤ n * (quadConst k * δ ^ 2) := by
  have := h.isProbabilityMeasure
  rw [(h.quadSum_orthIncr hk δ).integral_sq (by funext w; simp [quadSum])]
  refine (Finset.sum_le_sum (g := fun _ => quadConst k * (δ : ℝ) ^ 2) fun i _ => ?_).trans_eq
    (by simp)
  obtain ⟨hL, hb⟩ := h.proj_inc_fourth δ i
  simp only [quadSum_succ_sub]
  have e : (fun w : Driver k => (‖«Π» k (gridInc δ i w)‖ ^ 2 - 2 * d k * δ) ^ 2) = fun w =>
      (‖«Π» k (gridInc δ i w)‖ ^ 2) ^ 2 - ((2 * (2 * d k * δ)) * ‖«Π» k (gridInc δ i w)‖ ^ 2 -
        (2 * d k * δ : ℝ) ^ 2) := by
    funext w; ring
  have h1 : Integrable (fun w : Driver k =>
      (2 * (2 * d k * δ) : ℝ) * ‖«Π» k (gridInc δ i w)‖ ^ 2) μ :=
    (hL.integrable one_le_two).const_mul _
  have h2 : Integrable (fun w : Driver k =>
      (2 * (2 * d k * δ) : ℝ) * ‖«Π» k (gridInc δ i w)‖ ^ 2 - (2 * d k * δ : ℝ) ^ 2) μ :=
    h1.sub (integrable_const _)
  rw [e, integral_sub hL.integrable_sq h2, integral_sub h1 (integrable_const _),
    integral_const_mul, h.proj_inc_mean hk]
  simp only [integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg (2 * d k * δ : ℝ)]

/-- The mesh of the `m`-th dyadic partition of `[0, T]`. -/
@[expose] def mesh (T : ℝ≥0) (m : ℕ) : ℝ≥0 := T / 2 ^ m

/-- Almost surely the squared projected increments along dyadic partitions add up to `2 d t`,
at the time `j T / 2 ^ m₀`. -/
theorem RawBM.quadSum_tendsto (h : RawBM μ (fun t w => w t)) (hk : 0 < k) (T : ℝ≥0)
    (m₀ j : ℕ) :
    ∀ᵐ w ∂μ, Tendsto (fun m => quadSum (mesh T (m₀ + m)) (j * 2 ^ m) w) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun m => j * quadConst k * (T : ℝ) ^ 2 * (1 / 2) ^ m
  have hb : Summable b := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ae_tendsto_zero_of_summable_sq
    (V := fun m w => quadSum (mesh T (m₀ + m)) (j * 2 ^ m) w)
    (fun m => ((h.quadSum_orthIncr hk _).memLp _).aestronglyMeasurable.aemeasurable)
    (fun m => ((h.quadSum_orthIncr hk _).memLp _).integrable_sq) hb fun m => ?_
  refine (h.quadSum_sq_le hk _ _).trans ?_
  have hc := quadConst_nonneg k
  have hm : ((mesh T (m₀ + m) : ℝ≥0) : ℝ) ≤ T * (1 / 2) ^ m := by
    simp only [mesh, NNReal.coe_div, pow_add, one_div, inv_pow]
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ T.coe_nonneg
    refine inv_anti₀ (by positivity) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (j * 2 ^ m : ℕ) * (quadConst k * (T * (1 / 2) ^ m : ℝ) ^ 2) := by gcongr
    _ = b m := by
      simp only [b]
      push_cast
      have : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
      linear_combination (j * quadConst k * (T : ℝ) ^ 2 * (1 / 2) ^ m) * this

end ReflectedFiber.SquareReflection
