/- Doob's `L²` maximal inequality for discrete martingales, and two elementary passages to the
limit. The proof is the pathwise one: the running maximum is a predictable integrand. -/
module
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- Running maximum of the absolute values. -/
@[expose] def runMax (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => |s 0|
  | n + 1 => max (runMax s n) |s (n + 1)|

theorem runMax_nonneg (s : ℕ → ℝ) : ∀ n, 0 ≤ runMax s n
  | 0 => abs_nonneg _
  | n + 1 => (runMax_nonneg s n).trans (le_max_left _ _)

theorem abs_le_runMax (s : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) : |s i| ≤ runMax s n := by
  induction n with
  | zero => simp [Nat.le_zero.mp h, runMax]
  | succ n ih =>
    rcases Nat.of_le_succ h with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- The sign of a real number, as a real number. -/
@[expose] def sgn (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

theorem measurable_sgn : Measurable sgn :=
  measurable_const.ite measurableSet_Ioi (measurable_const.ite measurableSet_Iio measurable_const)

theorem abs_sgn_le (a : ℝ) : |sgn a| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

private theorem sign_mul_sub (a b : ℝ) : sgn a * (b - a) ≤ |b| - |a| := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp only [sgn, h.not_gt, h, ite_true, ite_false, abs_of_neg h]
    linarith [neg_abs_le b]
  · simp [sgn]
  · simp only [sgn, h, ite_true, abs_of_pos h]
    linarith [le_abs_self b]

/-- The pathwise inequality behind Doob's `L²` bound. -/
theorem runMax_sq_le (s : ℕ → ℝ) (n : ℕ) :
    runMax s n ^ 2 ≤ 4 * s n ^ 2 -
      4 * ∑ i ∈ Finset.range n, runMax s i * (sgn (s i) * (s (i + 1) - s i)) := by
  have key : ∀ n, (1 / 2) * runMax s n ^ 2 ≤ runMax s n * |s n| -
      ∑ i ∈ Finset.range n, runMax s i * (sgn (s i) * (s (i + 1) - s i)) := by
    intro n
    induction n with
    | zero =>
      simp only [runMax, Finset.range_zero, Finset.sum_empty, sub_zero]
      nlinarith [sq_nonneg (s 0), abs_mul_abs_self (s 0)]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 := runMax_nonneg s n
      have h1 := mul_le_mul_of_nonneg_left (sign_mul_sub (s n) (s (n + 1))) h0
      rcases le_total |s (n + 1)| (runMax s n) with h | h
      · have : runMax s (n + 1) = runMax s n := max_eq_left h
        rw [this]
        linarith
      · have : runMax s (n + 1) = |s (n + 1)| := max_eq_right h
        rw [this]
        nlinarith [sq_nonneg (|s (n + 1)| - runMax s n)]
  have h := key n
  nlinarith [sq_nonneg (runMax s n - 2 * |s n|), sq_abs (s n)]

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- An `L²` process whose increments are orthogonal to every square integrable variable
measurable with respect to the past. -/
structure OrthIncr (𝓕 : Filtration ℕ m) (S : ℕ → Ω → ℝ) (μ : Measure Ω) : Prop where
  adapted : ∀ i, StronglyMeasurable[𝓕 i] (S i)
  memLp : ∀ i, MemLp (S i) 2 μ
  orth : ∀ i (φ : Ω → ℝ), StronglyMeasurable[𝓕 i] φ → MemLp φ 2 μ →
    ∫ ω, φ ω * (S (i + 1) ω - S i ω) ∂μ = 0

namespace OrthIncr
variable {𝓕 : Filtration ℕ m} {S : ℕ → Ω → ℝ}

theorem runMax_measurable (h : OrthIncr 𝓕 S μ) (n : ℕ) :
    StronglyMeasurable[𝓕 n] fun ω => runMax (S · ω) n := by
  induction n with
  | zero => exact (h.adapted 0).norm
  | succ n ih =>
    have a := ih.mono (𝓕.mono (Nat.le_succ n))
    exact (continuous_fst.max continuous_snd).comp_stronglyMeasurable
      (a.prodMk (h.adapted (n + 1)).norm)

theorem runMax_memLp (h : OrthIncr 𝓕 S μ) (n : ℕ) : MemLp (fun ω => runMax (S · ω) n) 2 μ := by
  induction n with
  | zero => exact (h.memLp 0).norm
  | succ n ih => exact ih.sup (h.memLp (n + 1)).norm

theorem orth_of_le (h : OrthIncr 𝓕 S μ) {i n : ℕ} (hin : i ≤ n) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[𝓕 i] φ) (hL : MemLp φ 2 μ) :
    ∫ ω, φ ω * (S n ω - S i ω) ∂μ = 0 := by
  induction n, hin using Nat.le_induction with
  | base => simp
  | succ n hin ih =>
    have e : (fun ω => φ ω * (S (n + 1) ω - S i ω)) =
        fun ω => φ ω * (S (n + 1) ω - S n ω) + φ ω * (S n ω - S i ω) := by
      funext ω; ring
    have hi (a b : ℕ) : Integrable (fun ω => φ ω * (S a ω - S b ω)) μ :=
      hL.integrable_mul ((h.memLp a).sub (h.memLp b))
    rw [e, integral_add (hi _ _) (hi _ _), ih,
      h.orth n φ (hφ.mono (𝓕.mono hin)) hL, add_zero]

/-- Doob's `L²` maximal inequality. -/
theorem integral_runMax_sq_le (h : OrthIncr 𝓕 S μ) (n : ℕ) :
    ∫ ω, runMax (S · ω) n ^ 2 ∂μ ≤ 4 * ∫ ω, S n ω ^ 2 ∂μ := by
  let φ (i : ℕ) (ω : Ω) : ℝ := runMax (S · ω) i * sgn (S i ω)
  have hφm (i : ℕ) : StronglyMeasurable[𝓕 i] (φ i) := by
    refine (h.runMax_measurable i).mul ?_
    exact (measurable_sgn.comp (h.adapted i).measurable).stronglyMeasurable
  have hφL (i : ℕ) : MemLp (φ i) 2 μ := by
    refine (h.runMax_memLp i).mono' ((hφm i).mono (𝓕.le i)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (runMax_nonneg _ _)]
    exact mul_le_of_le_one_right (runMax_nonneg _ _) (abs_sgn_le _)
  have hi (i : ℕ) : Integrable (fun ω => φ i ω * (S (i + 1) ω - S i ω)) μ :=
    (hφL i).integrable_mul ((h.memLp _).sub (h.memLp _))
  calc
    _ ≤ ∫ ω, (4 * S n ω ^ 2 -
        4 * ∑ i ∈ Finset.range n, φ i ω * (S (i + 1) ω - S i ω)) ∂μ := by
      refine integral_mono (h.runMax_memLp n).integrable_sq
        (((h.memLp n).integrable_sq.const_mul 4).sub
          ((integrable_finsetSum _ fun i _ => hi i).const_mul 4)) fun ω => ?_
      have := runMax_sq_le (S · ω) n
      simpa only [φ, mul_assoc] using this
    _ = _ := by
      rw [integral_sub ((h.memLp n).integrable_sq.const_mul 4)
        ((integrable_finsetSum _ fun i _ => hi i).const_mul 4), integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun i _ => hi i]
      simp [h.orth _ _ (hφm _) (hφL _)]

/-- Pythagoras: the second moment is the sum of those of the increments. -/
theorem integral_sq (h : OrthIncr 𝓕 S μ) (h0 : S 0 = 0) (n : ℕ) :
    ∫ ω, S n ω ^ 2 ∂μ = ∑ i ∈ Finset.range n, ∫ ω, (S (i + 1) ω - S i ω) ^ 2 ∂μ := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have e : (fun ω => S (n + 1) ω ^ 2) = fun ω => S n ω ^ 2 +
        ((S (n + 1) ω - S n ω) ^ 2 + 2 * (S n ω * (S (n + 1) ω - S n ω))) := by
      funext ω; ring
    have hd : MemLp (fun ω => S (n + 1) ω - S n ω) 2 μ := (h.memLp _).sub (h.memLp _)
    have hm : Integrable (fun ω => 2 * (S n ω * (S (n + 1) ω - S n ω))) μ :=
      ((h.memLp n).integrable_mul hd).const_mul 2
    have hs : Integrable (fun ω => (S (n + 1) ω - S n ω) ^ 2 +
        2 * (S n ω * (S (n + 1) ω - S n ω))) μ := hd.integrable_sq.add hm
    rw [e, integral_add (h.memLp n).integrable_sq hs,
      integral_add hd.integrable_sq hm, integral_const_mul,
      h.orth n _ (h.adapted n) (h.memLp n), ih, Finset.sum_range_succ]
    ring

end OrthIncr

/-- Summable second moments force almost sure convergence to zero. -/
theorem ae_tendsto_zero_of_summable_sq {V : ℕ → Ω → ℝ} (hm : ∀ n, AEMeasurable (V n) μ)
    (hi : ∀ n, Integrable (fun ω => V n ω ^ 2) μ) {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ n, ∫ ω, V n ω ^ 2 ∂μ ≤ b n) : ∀ᵐ ω ∂μ, Tendsto (V · ω) atTop (𝓝 0) := by
  have hb0 (n : ℕ) : 0 ≤ b n := (integral_nonneg fun _ => sq_nonneg _).trans (h n)
  have hle (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (V n ω ^ 2) ∂μ ≤ ENNReal.ofReal (b n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h n)
  have hfin : ∫⁻ ω, ∑' n, ENNReal.ofReal (V n ω ^ 2) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n => ((hm n).pow_const 2).ennreal_ofReal]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    exact hb.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    fun n => ((hm n).pow_const 2).ennreal_ofReal) hfin] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun n => V n ω ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h3 := h2.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h3

/-- Almost sure convergence with bounded second moments allows passing to the limit in the
integral. -/
theorem integral_tendsto_of_sq_bdd [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ}
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ) (hC : ∀ n, ∫ ω, X n ω ^ 2 ∂μ ≤ C)
    (hYC : ∫ ω, Y ω ^ 2 ∂μ ≤ C) (h : ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 (∫ ω, Y ω ∂μ)) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans hYC
  have hD (n : ℕ) : MemLp (fun ω => X n ω - Y ω) 2 μ := (hX n).sub hY
  have hD2 (n : ℕ) : ∫ ω, (X n ω - Y ω) ^ 2 ∂μ ≤ 4 * C := by
    calc
      _ ≤ ∫ ω, (2 * X n ω ^ 2 + 2 * Y ω ^ 2) ∂μ :=
        integral_mono (hD n).integrable_sq
          (((hX n).integrable_sq.const_mul 2).add (hY.integrable_sq.const_mul 2))
          fun ω => by dsimp only; nlinarith [sq_nonneg (X n ω + Y ω)]
      _ ≤ _ := by
        rw [integral_add ((hX n).integrable_sq.const_mul 2) (hY.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        linarith [hC n]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := 16 * (C + 1) / ε
  have hK : 0 < K := by positivity
  have htr (n : ℕ) : Integrable (fun ω => min |X n ω - Y ω| K) μ :=
    ((hD n).integrable one_le_two).abs.inf (integrable_const K)
  have hmin : Tendsto (fun n => ∫ ω, min |X n ω - Y ω| K ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => K)
      (F := fun n ω => min |X n ω - Y ω| K) (f := fun _ => 0)
      (fun n => (htr n).aestronglyMeasurable) (integrable_const K)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) hK.le)]
        exact min_le_right _ _)
      (h.mono fun ω hω => by
        have h1 : Tendsto (fun n => min |X n ω - Y ω| K) atTop (𝓝 (min |Y ω - Y ω| K)) :=
          ((hω.sub_const _).abs).min tendsto_const_nhds
        simpa [hK.le] using h1)
    simpa using this
  obtain ⟨n₀, hn₀⟩ := (hmin.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, ← integral_sub ((hX n).integrable one_le_two) (hY.integrable one_le_two)]
  calc
    _ ≤ ∫ ω, |X n ω - Y ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (min |X n ω - Y ω| K + (X n ω - Y ω) ^ 2 / K) ∂μ := by
      refine integral_mono ((hD n).integrable one_le_two).abs
        ((htr n).add ((hD n).integrable_sq.div_const K)) fun ω => ?_
      dsimp only
      rcases le_total |X n ω - Y ω| K with h | h
      · rw [min_eq_left h]
        have : 0 ≤ (X n ω - Y ω) ^ 2 / K := by positivity
        linarith
      · rw [min_eq_right h]
        have : |X n ω - Y ω| ≤ (X n ω - Y ω) ^ 2 / K := by
          rw [le_div_iff₀ hK, ← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
        linarith
    _ = (∫ ω, min |X n ω - Y ω| K ∂μ) + (∫ ω, (X n ω - Y ω) ^ 2 ∂μ) / K := by
      rw [integral_add (htr n) ((hD n).integrable_sq.div_const K), integral_div]
    _ < ε := by
      have h1 : (∫ ω, (X n ω - Y ω) ^ 2 ∂μ) / K ≤ ε / 4 := by
        rw [div_le_iff₀ hK]
        have : ε / 4 * K = 4 * (C + 1) := by simp only [K]; field_simp; norm_num
        linarith [hD2 n]
      linarith [hn₀ n hn]

end ReflectedFiber.SquareReflection
