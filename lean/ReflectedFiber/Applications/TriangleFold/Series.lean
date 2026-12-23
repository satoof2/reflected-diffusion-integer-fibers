module

public import ReflectedFiber.Applications.TriangleFold.Torus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Convergence of the torus kernel

The Gaussian coefficients are summable over `ℤ²` at positive times, so the kernel of `Base.lean` is
continuous and its symmetries can be combined with integrals.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set

/-- The multiplier `exp (-2π² t Q)`. -/
def mult (t : ℝ) (k : Index) : ℝ := exp (-2 * π ^ 2 * t * Q k.1 k.2)

theorem mult_pos (t : ℝ) (k : Index) : 0 < mult t k := exp_pos _

theorem summable_int_exp {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => exp (-c * (n : ℝ) ^ 2) := by
  have h : Summable fun n : ℕ => exp (-c * (n : ℝ) ^ 2) := by
    have hr : exp (-c) < 1 := by rw [exp_lt_one_iff]; linarith
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (exp_pos _).le hr)
    rw [← exp_nat_mul, exp_le_exp]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
    nlinarith
  refine Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

theorem summable_mult {t : ℝ} (ht : 0 < t) : Summable (mult t) := by
  have hc : 0 < π ^ 2 * t := by positivity
  have h := (summable_int_exp hc).mul_of_nonneg (summable_int_exp hc)
    (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun k => (mult_pos t k).le) (fun k => ?_) h
  rw [mult, ← exp_add, exp_le_exp, Q]
  nlinarith [mul_nonneg hc.le (sq_nonneg ((k.1 : ℝ) + k.2))]

theorem abs_mode_le (t : ℝ) (p : P) (k : Index) : ‖mode t p k‖ ≤ mult t k := by
  rw [mode, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

theorem summable_mode {t : ℝ} (ht : 0 < t) (p : P) : Summable (mode t p) :=
  (summable_mult ht).of_norm_bounded (abs_mode_le t p)

theorem continuous_kernel {t : ℝ} (ht : 0 < t) : Continuous (kernel t) := by
  refine continuous_tsum (fun k => ?_) (summable_mult ht) fun k p => abs_mode_le t p k
  unfold mode dot
  fun_prop

theorem kernel_periodic (t : ℝ) : Periodic (kernel t) := fun m n p => periodic t p m n

theorem kernel_neg (t : ℝ) (p : P) : kernel t (-p) = kernel t p := by
  refine tsum_congr fun k => ?_
  have e : 2 * π * dot (dual k.1 k.2) (-p) = -(2 * π * dot (dual k.1 k.2) p) := by
    simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
  rw [mode, mode, e, cos_neg]

theorem S_sub (p q : P) : S (p - q) = S p - S q := by ext <;> simp [S] <;> ring
theorem T_sub (p q : P) : T (p - q) = T p - T q := by ext <;> simp [T] <;> ring

theorem kernel_S_sub (t : ℝ) (p q : P) : kernel t (S p - q) = kernel t (p - S q) := by
  rw [← invariantS, S_sub, (groupRelations p).1]

theorem kernel_T_sub (t : ℝ) (p q : P) : kernel t (T p - q) = kernel t (p - T q) := by
  rw [← invariantT, T_sub, (groupRelations p).2.1]

/-- The averaged kernel is symmetric in the two variables. -/
theorem avg_kernel_comm (t : ℝ) (p q : P) :
    avg (fun r => kernel t (r - q)) p = avg (fun r => kernel t (p - r)) q := by
  simp only [avg, kernel_S_sub, kernel_T_sub]
  ring

end ReflectedFiber.TriangleFold
