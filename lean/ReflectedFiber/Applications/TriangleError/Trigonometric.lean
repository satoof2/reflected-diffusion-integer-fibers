module

public import ReflectedFiber.Applications.TriangleError.Quadrature
public import ReflectedFiber.Applications.TriangleCertificate.Average
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The midpoint rule for the truncated sum

`paper/triangle.tex`, paragraph "Quadrature".

* `midpoint_trig`: the one-dimensional estimate for the absolute value of a trigonometric sum.
* `sum_sq_fst`, `sum_sq_snd`: the constant `84124969 / 134217728 < 0.627` of the paper.
* `quadrature`: the estimate in the two variables, for every side `R` of the grid.
-/

@[expose] public section

open Finset MeasureTheory
open ReflectedFiber.TriangleCertificate (form retained truncated multiplier multiplier_pos exp_form)

namespace ReflectedFiber.TriangleError

/-- The midpoint rule for the absolute value of a trigonometric sum with integer frequencies. -/
theorem midpoint_trig {ι : Type*} (s : Finset ι) (c : ι → ℝ) (a : ι → ℤ) (b : ι → ℝ) {R : ℕ}
    (hR : 0 < R) :
    |(∫ x in (0 : ℝ)..1, |∑ i ∈ s, c i * Real.cos (2 * Real.pi * (a i * x + b i))|) -
      (∑ j ∈ range R, |∑ i ∈ s, c i * Real.cos (2 * Real.pi * (a i * node R j + b i))|) / R| ≤
      1 / (8 * R ^ 2) * ((2 * Real.pi) ^ 2 * ∑ i ∈ s, |c i| * (a i : ℝ) ^ 2) := by
  have e (i : ι) (x : ℝ) : 2 * Real.pi * (a i * (x + 1) + b i) =
      2 * Real.pi * (a i * x + b i) + a i * (2 * Real.pi) := by ring
  have d (i : ι) (x : ℝ) :
      HasDerivAt (fun x => 2 * Real.pi * (a i * x + b i)) (2 * Real.pi * a i) x := by
    simpa using (((hasDerivAt_id x).const_mul (a i : ℝ)).add_const (b i)).const_mul (2 * Real.pi)
  refine midpoint_abs
    (g := fun x => ∑ i ∈ s, c i * Real.cos (2 * Real.pi * (a i * x + b i)))
    (g' := fun x => ∑ i ∈ s, c i * (-Real.sin (2 * Real.pi * (a i * x + b i)) *
      (2 * Real.pi * a i)))
    (g'' := fun x => ∑ i ∈ s, c i * (-(Real.cos (2 * Real.pi * (a i * x + b i)) *
      (2 * Real.pi * a i)) * (2 * Real.pi * a i)))
    (fun x => HasDerivAt.fun_sum fun i _ => ((d i x).cos).const_mul (c i))
    (fun x => HasDerivAt.fun_sum fun i _ =>
      (((d i x).sin).fun_neg.mul_const (2 * Real.pi * a i)).const_mul (c i))
    (by fun_prop) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) hR
  · simp only [e, Real.cos_add_int_mul_two_pi]
  · simp only [e, Real.sin_add_int_mul_two_pi]
  · simp only [e, Real.cos_add_int_mul_two_pi]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 := Real.abs_cos_le_one (2 * Real.pi * (a i * x + b i))
    have h2 : c i * (-(Real.cos (2 * Real.pi * (a i * x + b i)) * (2 * Real.pi * a i)) *
        (2 * Real.pi * a i)) =
        -(c i * Real.cos (2 * Real.pi * (a i * x + b i)) * (2 * Real.pi * a i) ^ 2) := by ring
    rw [h2, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (2 * Real.pi * (a i : ℝ)))]
    calc |c i| * |Real.cos (2 * Real.pi * (a i * x + b i))| * (2 * Real.pi * a i) ^ 2
        ≤ |c i| * 1 * (2 * Real.pi * a i) ^ 2 := by gcongr
      _ = _ := by ring

theorem sum_sq_fst : ∑ p ∈ retained, (1 / 4 : ℝ) ^ (form p).toNat * (p.1 : ℝ) ^ 2 =
    84124969 / 134217728 := by
  rw [TriangleCertificate.sum_retained]
  norm_num [TriangleCertificate.retainedList, form]

theorem sum_sq_snd : ∑ p ∈ retained, (1 / 4 : ℝ) ^ (form p).toNat * (p.2 : ℝ) ^ 2 =
    84124969 / 134217728 := by
  rw [TriangleCertificate.sum_retained]
  norm_num [TriangleCertificate.retainedList, form]

theorem sum_sq_lt : (84124969 / 134217728 : ℝ) < 627 / 1000 := by norm_num

theorem coefficient_le {t : ℝ} (hq : multiplier t ≤ 1 / 4) (p : ℤ × ℤ) :
    |Real.exp (-2 * Real.pi ^ 2 * t * form p)| ≤ (1 / 4) ^ (form p).toNat := by
  rw [abs_of_pos (Real.exp_pos _), exp_form]
  exact pow_le_pow_left₀ (multiplier_pos t).le hq _

theorem continuous_truncated (t : ℝ) : Continuous fun p : ℝ × ℝ => truncated t p.1 p.2 := by
  unfold truncated; fun_prop

/-- The error in one variable. -/
noncomputable def axisError (R : ℕ) : ℝ :=
  1 / (8 * R ^ 2) * ((2 * Real.pi) ^ 2 * (84124969 / 134217728))

theorem axis_fst {t : ℝ} (hq : multiplier t ≤ 1 / 4) {R : ℕ} (hR : 0 < R) (v : ℝ) :
    |(∫ u in (0 : ℝ)..1, |truncated t u v|) - (∑ i ∈ range R, |truncated t (node R i) v|) / R| ≤
      axisError R := by
  refine (midpoint_trig retained (fun p => Real.exp (-2 * Real.pi ^ 2 * t * form p))
    (fun p => p.1) (fun p => p.2 * v) hR).trans ?_
  rw [axisError, ← sum_sq_fst]
  gcongr with p _
  exact coefficient_le hq p

theorem axis_snd {t : ℝ} (hq : multiplier t ≤ 1 / 4) {R : ℕ} (hR : 0 < R) (u : ℝ) :
    |(∫ v in (0 : ℝ)..1, |truncated t u v|) - (∑ j ∈ range R, |truncated t u (node R j)|) / R| ≤
      axisError R := by
  have h := midpoint_trig retained (fun p => Real.exp (-2 * Real.pi ^ 2 * t * form p))
    (fun p => p.2) (fun p => p.1 * u) hR
  have e (v : ℝ) : ∑ p ∈ retained, Real.exp (-2 * Real.pi ^ 2 * t * form p) *
      Real.cos (2 * Real.pi * (p.2 * v + p.1 * u)) = truncated t u v :=
    sum_congr rfl fun p _ => by rw [add_comm]
  simp only [e] at h
  refine h.trans ?_
  rw [axisError, ← sum_sq_snd]
  gcongr with p _
  exact coefficient_le hq p

/-- The integral over the unit square is an iterated integral. -/
theorem integral_square {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p in Set.Icc (0 : ℝ × ℝ) (1, 1), f p = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (u, v) := by
  have h : Set.Icc (0 : ℝ × ℝ) (1, 1) = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := Set.Icc_prod_eq _ _
  rw [h, Measure.volume_eq_prod, setIntegral_prod]
  · simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  · rw [← h, ← Measure.volume_eq_prod]
    exact hf.continuousOn.integrableOn_compact isCompact_Icc

/-- One-dimensional estimates that are uniform in the other variable add up. -/
theorem square_of_axes {G : ℝ → ℝ → ℝ} (hc : Continuous fun p : ℝ × ℝ => G p.1 p.2) {R : ℕ}
    (hR : 0 < R) {E : ℝ}
    (h₁ : ∀ v, |(∫ u in (0 : ℝ)..1, G u v) - (∑ i ∈ range R, G (node R i) v) / R| ≤ E)
    (h₂ : ∀ u, |(∫ v in (0 : ℝ)..1, G u v) - (∑ j ∈ range R, G u (node R j)) / R| ≤ E) :
    |(∫ p in Set.Icc (0 : ℝ × ℝ) (1, 1), G p.1 p.2) -
      (∑ i ∈ range R, ∑ j ∈ range R, G (node R i) (node R j)) / R ^ 2| ≤ 2 * E := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hcu (v : ℝ) : Continuous fun u => G u v := hc.comp (Continuous.prodMk_left v)
  have hci : Continuous fun u => ∫ v in (0 : ℝ)..1, G u v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := G) hc 0 1
  have hcs : Continuous fun u => (∑ j ∈ range R, G u (node R j)) / R :=
    (continuous_finsetSum _ fun j _ => hcu _).div_const _
  rw [integral_square hc]
  have h1 : |(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G u v) -
      ∫ u in (0 : ℝ)..1, (∑ j ∈ range R, G u (node R j)) / R| ≤ E := by
    rw [← intervalIntegral.integral_sub (hci.intervalIntegrable _ _) (hcs.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := E) (f := fun u => (∫ v in (0 : ℝ)..1, G u v) -
        (∑ j ∈ range R, G u (node R j)) / R) fun u _ => h₂ u
    simpa using this
  have h2 : |(∫ u in (0 : ℝ)..1, (∑ j ∈ range R, G u (node R j)) / R) -
      (∑ i ∈ range R, ∑ j ∈ range R, G (node R i) (node R j)) / R ^ 2| ≤ E := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_finsetSum fun j _ => (hcu _).intervalIntegrable _ _, sum_comm]
    have e : (∑ j ∈ range R, ∫ u in (0 : ℝ)..1, G u (node R j)) / R -
        (∑ j ∈ range R, ∑ i ∈ range R, G (node R i) (node R j)) / R ^ 2 =
        (∑ j ∈ range R, ((∫ u in (0 : ℝ)..1, G u (node R j)) -
          (∑ i ∈ range R, G (node R i) (node R j)) / R)) / R := by
      rw [sum_sub_distrib, ← sum_div]; field
    rw [e, abs_div, abs_of_pos hR', div_le_iff₀ hR']
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h₁ (node R j)).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  linarith [abs_sub_le (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G u v)
    (∫ u in (0 : ℝ)..1, (∑ j ∈ range R, G u (node R j)) / R)
    ((∑ i ∈ range R, ∑ j ∈ range R, G (node R i) (node R j)) / R ^ 2)]

/-- **The quadrature error** in the two variables, for every side of the grid. -/
theorem quadrature {t : ℝ} (hq : multiplier t ≤ 1 / 4) {R : ℕ} (hR : 0 < R) :
    |(∫ p in Set.Icc (0 : ℝ × ℝ) (1, 1), |truncated t p.1 p.2|) -
      (∑ i ∈ range R, ∑ j ∈ range R, |truncated t (node R i) (node R j)|) / R ^ 2| ≤
      2 * axisError R :=
  square_of_axes (G := fun u v => |truncated t u v|) (continuous_truncated t).abs hR
    (axis_fst hq hR) (axis_snd hq hR)

/-- The bound of the paper at `R = 65536`. -/
theorem axisError_lt : 2 * axisError 65536 < 145 / 10 ^ 11 := by
  have h : Real.pi ^ 2 < 3.1416 ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le two_ne_zero
  rw [axisError]
  norm_num at h ⊢
  linarith

end ReflectedFiber.TriangleError
