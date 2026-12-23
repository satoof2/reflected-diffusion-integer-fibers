module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

public section

open Set
open scoped BigOperators

namespace ReflectedFiber.Kernel

/-- Scalar spectral bound for a one-step difference. -/
private theorem one_sub_mul_pow_le {u : ℝ} (hu : u ∈ Icc 0 1) (j : ℕ) :
    (1 - u) * u ^ j ≤ 1 / (j + 1 : ℝ) := by
  have h : ∀ i ≤ j, u ^ j ≤ u ^ i := fun i hi => pow_le_pow_of_le_one hu.1 hu.2 hi
  have hs : (j + 1 : ℝ) * ((1 - u) * u ^ j) ≤
      ∑ i ∈ Finset.range (j + 1), (1 - u) * u ^ i := by
    simpa using Finset.sum_le_sum (s := Finset.range (j + 1)) (fun i hi =>
      mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (sub_nonneg.mpr hu.2))
  have he (l : ℕ) : (∑ i ∈ Finset.range l, (1 - u) * u ^ i) = 1 - u ^ l := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he] at hs
  apply (le_div_iff₀ (by positivity : 0 < (j + 1 : ℝ))).2
  linarith [pow_nonneg hu.1 (j + 1)]

theorem abs_pow_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    (heigen : ∀ i, hP.eigenvalues i ∈ Icc 0 1) (l j : ℕ) (x y : ι) :
    |(P ^ (2 * l + j + 1)) x y - (P ^ (2 * l + j)) x y| ≤
      (1 / (j + 1 : ℝ)) * (√((P ^ (2 * l)) x x) * √((P ^ (2 * l)) y y)) := by
  let U := hP.eigenvectorUnitary
  let eigenvalue := hP.eigenvalues
  have hpow (r : ℕ) (z w : ι) :
      (P ^ r) z w = ∑ i, eigenvalue i ^ r * (U.val z i * U.val w i) := by
    have e : P = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal eigenvalue) := hP.spectral_theorem
    rw [e, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply]
    change ((U : Matrix ι ι ℝ) * Matrix.diagonal (eigenvalue ^ r) * star (U : Matrix ι ι ℝ)) z w = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Pi.pow_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  let v (z i : ι) := eigenvalue i ^ l * U.val z i
  have diag (z : ι) : ∑ i, (v z i) ^ 2 = (P ^ (2 * l)) z z := by
    rw [hpow, two_mul]
    exact Finset.sum_congr rfl fun i _ => by dsimp [v]; rw [pow_add]; ring
  rw [hpow, hpow, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : ι, |eigenvalue i ^ (2 * l + j + 1) * (U.val x i * U.val y i) -
        eigenvalue i ^ (2 * l + j) * (U.val x i * U.val y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (1 / (j + 1 : ℝ)) * (|v x i| * |v y i|) := by
      apply Finset.sum_le_sum
      intro i _
      have e : eigenvalue i ^ (2 * l + j + 1) * (U.val x i * U.val y i) -
          eigenvalue i ^ (2 * l + j) * (U.val x i * U.val y i) =
          -((1 - eigenvalue i) * eigenvalue i ^ j) * (v x i * v y i) := by
        dsimp [v]
        rw [two_mul]
        simp only [pow_succ, pow_add]
        ring
      rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (heigen i).2)
        (pow_nonneg (heigen i).1 _)), abs_mul]
      exact mul_le_mul_of_nonneg_right (one_sub_mul_pow_le (heigen i) j)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [sq_abs, diag] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v x i|) (fun i => |v y i|)

end ReflectedFiber.Kernel
