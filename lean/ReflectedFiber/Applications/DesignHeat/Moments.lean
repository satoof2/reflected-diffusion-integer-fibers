module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Monomials on the corner simplex

`paper/special.tex`, Chapter "A five-dimensional design constant", §3 uses the first and second
barycentric moments of a five-simplex. Here they follow from one formula in every dimension:
`∫_Δ ∏ bᵢ ^ aᵢ = ∏ aᵢ! / (n + ∑ aᵢ)!` for `Δ = {b ≥ 0, ∑ bᵢ ≤ 1}`.

The proof multiplies by `exp (-∑ bᵢ)`, integrates over the whole orthant and slices by the value of
`∑ bᵢ`. Every slice is a dilate of `Δ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace ReflectedFiber.DesignHeat

variable {n : ℕ}

/-- The corner simplex `{b ≥ 0, ∑ bᵢ ≤ 1}`. -/
@[expose] def corner (n : ℕ) : Set (Fin n → ℝ) := {b | (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ 1}

theorem measurableSet_corner : MeasurableSet (corner n) := by
  have h : corner n = (⋂ i, {b | 0 ≤ b i}) ∩ {b | ∑ i, b i ≤ 1} := by
    ext b; simp [corner]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (by fun_prop) measurable_const)

/-- The monomial on the orthant, extended by zero. -/
private noncomputable def mono (a : Fin n → ℕ) (b : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ i, if 0 ≤ b i then ENNReal.ofReal (b i ^ a i) else 0

private theorem measurable_mono (a : Fin n → ℕ) : Measurable (mono a) := by
  unfold mono
  refine Finset.measurable_prod _ fun i _ => ?_
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
    (by fun_prop) measurable_const

private theorem mono_smul (a : Fin n → ℕ) {r : ℝ} (hr : 0 < r) (b : Fin n → ℝ) :
    mono a (r • b) = ENNReal.ofReal (r ^ ∑ i, a i) * mono a b := by
  unfold mono
  rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  split_ifs
  · rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  · rw [mul_zero]

private theorem lintegral_smul_fun (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) {r : ℝ}
    (hr : 0 < r) : ∫⁻ b, g b = ENNReal.ofReal (r ^ n) * ∫⁻ b, g (r • b) := by
  have h := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hr.ne'
  have h1 : ∫⁻ b, g (r • b) = ∫⁻ b, g b ∂(Measure.map (r • ·) (volume : Measure (Fin n → ℝ))) :=
    (lintegral_map hg (measurable_const_smul r)).symm
  rw [h1, h, lintegral_smul_measure, Module.finrank_fin_fun, abs_of_pos (by positivity),
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- The slices of the orthant by the sum of the coordinates. -/
private theorem lintegral_slice (a : Fin n → ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ b, (if ∑ i, b i ≤ r then mono a b else 0) =
      ENNReal.ofReal (r ^ (n + ∑ i, a i)) * ∫⁻ b, if ∑ i, b i ≤ 1 then mono a b else 0 := by
  have hm (c : ℝ) : Measurable fun b : Fin n → ℝ => if ∑ i, b i ≤ c then mono a b else 0 :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (measurable_mono a)
      measurable_const
  rw [lintegral_smul_fun _ (hm r) hr, pow_add, ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [← lintegral_const_mul _ (hm 1)]
  refine lintegral_congr fun b => ?_
  have h : ∑ i, (r • b) i ≤ r ↔ ∑ i, b i ≤ 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_iff_le_one_right hr
  simp only [h, mono_smul a hr]
  split_ifs <;> simp

private theorem lintegral_exp_pow (N : ℕ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r) * r ^ N) = (N ! : ℝ≥0∞) := by
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have h1 := Real.GammaIntegral_convergent h0
  have h2 := Real.Gamma_eq_integral h0
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1, ← h2, Real.Gamma_nat_eq_factorial,
    ENNReal.ofReal_natCast]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have : (0 : ℝ) < r := hr
  positivity

private theorem ofReal_exp_eq (s : ℝ) :
    ENNReal.ofReal (Real.exp (-s)) = ∫⁻ r, if s ≤ r then ENNReal.ofReal (Real.exp (-r)) else 0 := by
  have h : ∫⁻ r in Ioi s, ENNReal.ofReal (Real.exp (-r)) = ENNReal.ofReal (Real.exp (-s)) := by
    rw [← integral_exp_neg_Ioi s, ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi s)
      (.of_forall fun r => (Real.exp_pos _).le)]
  rw [← h, setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  rfl

private theorem integrable_factor (N : ℕ) :
    Integrable ((Ici (0 : ℝ)).indicator fun x => Real.exp (-x) * x ^ N) := by
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have h1 := Real.GammaIntegral_convergent h0
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h1
  exact ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h1).integrable_indicator measurableSet_Ici

private theorem integral_factor (N : ℕ) :
    ∫ x, (Ici (0 : ℝ)).indicator (fun x => Real.exp (-x) * x ^ N) x = N ! := by
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have h2 := Real.Gamma_eq_integral h0
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h2
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, ← h2,
    Real.Gamma_nat_eq_factorial]

private theorem lintegral_orthant (a : Fin n → ℕ) :
    ∫⁻ b, mono a b * ENNReal.ofReal (Real.exp (-∑ i, b i)) = ∏ i, ((a i)! : ℝ≥0∞) := by
  let f (i : Fin n) : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun x => Real.exp (-x) * x ^ a i
  have hf (i : Fin n) (x : ℝ) : 0 ≤ f i x := indicator_nonneg (fun x hx => by
    have : (0 : ℝ) ≤ x := hx
    positivity) x
  have h1 (b : Fin n → ℝ) : mono a b * ENNReal.ofReal (Real.exp (-∑ i, b i)) =
      ENNReal.ofReal (∏ i, f i (b i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      fun i _ => (Real.exp_pos _).le, mono, ← Finset.prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => hf i _]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, indicator, mem_Ici]
    split_ifs with h
    · rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp
  have hi : Integrable (fun b : Fin n → ℝ => ∏ i, f i (b i)) :=
    Integrable.fintype_prod fun i => integrable_factor (a i)
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun b => Finset.prod_nonneg fun i _ => hf i _),
    integral_fintype_prod_volume_eq_prod f]
  simp only [f, integral_factor]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
  simp only [ENNReal.ofReal_natCast]

private theorem mono_eq_zero (a : Fin n → ℕ) {b : Fin n → ℝ} (h : ∑ i, b i < 0) : mono a b = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := b) (g := fun _ => 0)
    (by simpa using h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.2 hi))

private theorem factorial_mul_lintegral (a : Fin n → ℕ) :
    ((n + ∑ i, a i)! : ℝ≥0∞) * ∫⁻ b, (if ∑ i, b i ≤ 1 then mono a b else 0) =
      ∏ i, ((a i)! : ℝ≥0∞) := by
  set I := ∫⁻ b, (if ∑ i, b i ≤ 1 then mono a b else 0) with hI
  rw [← lintegral_orthant a]
  have h1 (b : Fin n → ℝ) : mono a b * ENNReal.ofReal (Real.exp (-∑ i, b i)) =
      ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) * if ∑ i, b i ≤ r then mono a b else 0 := by
    rw [ofReal_exp_eq, ← lintegral_const_mul _
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)]
    refine lintegral_congr fun r => ?_
    split_ifs
    · rw [mul_comm]
    · simp
  simp only [h1]
  rw [lintegral_lintegral_swap]
  · have h2 : ∀ᵐ r : ℝ, ∫⁻ b : Fin n → ℝ, (ENNReal.ofReal (Real.exp (-r)) *
        if ∑ i, b i ≤ r then mono a b else 0) =
        (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal (Real.exp (-r) * r ^ (n + ∑ i, a i))) r *
          I := by
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with r hr
      rw [lintegral_const_mul _ (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (measurable_mono a) measurable_const)]
      rcases lt_or_gt_of_ne hr with h | h
      · rw [indicator_of_notMem (by simpa using h.le), zero_mul]
        have : ∀ b : Fin n → ℝ, (if ∑ i, b i ≤ r then mono a b else 0) = 0 := fun b => by
          split_ifs with hb
          · exact mono_eq_zero a (hb.trans_lt h)
          · rfl
        simp [this]
      · rw [lintegral_slice a h, indicator_of_mem (by simpa using h), ← mul_assoc,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr_ae h2, lintegral_mul_const _ (Measurable.indicator (by fun_prop)
      measurableSet_Ioi), lintegral_indicator measurableSet_Ioi, lintegral_exp_pow]
  · refine Measurable.aemeasurable ?_
    refine Measurable.mul (by fun_prop) ?_
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      ((measurable_mono a).comp measurable_fst) measurable_const

/-- **Monomials on the corner simplex.** -/
theorem integral_corner (a : Fin n → ℕ) :
    ∫ b in corner n, ∏ i, b i ^ a i = (∏ i, ((a i)! : ℝ)) / (n + ∑ i, a i)! := by
  have h0 : ∀ᵐ b ∂(volume : Measure (Fin n → ℝ)).restrict (corner n), 0 ≤ ∏ i, b i ^ a i := by
    filter_upwards [ae_restrict_mem measurableSet_corner] with b hb
    exact Finset.prod_nonneg fun i _ => pow_nonneg (hb.1 i) _
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have h1 : ∫⁻ b in corner n, ENNReal.ofReal (∏ i, b i ^ a i) =
      ∫⁻ b, if ∑ i, b i ≤ 1 then mono a b else 0 := by
    rw [← lintegral_indicator measurableSet_corner]
    refine lintegral_congr fun b => ?_
    by_cases hb : ∀ i, 0 ≤ b i
    · have h2 : mono a b = ENNReal.ofReal (∏ i, b i ^ a i) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hb i) _]
        exact Finset.prod_congr rfl fun i _ => ite_eq_left (hb i)
      by_cases hs : ∑ i, b i ≤ 1
      · rw [indicator_of_mem (show b ∈ corner n from ⟨hb, hs⟩), ite_eq_left hs, h2]
      · rw [indicator_of_notMem (show b ∉ corner n from fun h => hs h.2), ite_eq_right hs]
    · rw [indicator_of_notMem (show b ∉ corner n from fun h => hb h.1)]
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      have h2 : mono a b = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.2 hi))
      simp [h2]
  have h2 := congrArg ENNReal.toReal (factorial_mul_lintegral a)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_prod] at h2
  simp only [ENNReal.toReal_natCast] at h2
  rw [h1, eq_div_iff (by positivity), mul_comm]
  exact h2

end ReflectedFiber.DesignHeat
