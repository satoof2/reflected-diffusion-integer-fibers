module

public import ReflectedFiber.Applications.Clocks.Kernel
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Poisson clock

The remark at the end of the section "Three different rescalings" of Appendix A
(`paper/conventions.tex`): a Poisson number of proposals with mean `t` has transition operator
`exp (-t (I - P))`. For the rejection kernel the same operator is reached with mean `t / 2`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator Nat

namespace ReflectedFiber.Clocks

/-- The Poisson average of the powers of a matrix is the exponential of its generator. -/
theorem hasSum_poisson {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (t : ℝ) :
    HasSum (fun j : ℕ => (Real.exp (-t) * t ^ j / j !) • Q ^ j)
      (NormedSpace.exp ((-t) • (1 - Q))) := by
  have h1 : (-t) • (1 - Q) = algebraMap ℝ (Matrix ι ι ℝ) (-t) + t • Q := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  have h2 : NormedSpace.exp ((-t) • (1 - Q)) = Real.exp (-t) • NormedSpace.exp (t • Q) := by
    have h3 : NormedSpace.exp (algebraMap ℝ (Matrix ι ι ℝ) (-t)) =
        algebraMap ℝ (Matrix ι ι ℝ) (Real.exp (-t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix ι ι ℝ) (-t)).symm
    rw [h1, Matrix.exp_add_of_commute _ _ (Algebra.commutes (-t) (t • Q)), h3, ← Algebra.smul_def]
  rw [h2]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)).const_smul (Real.exp (-t))).congr_fun
    fun j => ?_
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  ring

variable {m n : ℕ} (D : MoveData m n) {b : Fin m → ℤ} [Fintype (D.fiber b)]

/-- `e^{-t (I - P)} = e^{-(t / 2) (I - K)}`: half of the proposals of `P` are idle. -/
theorem exp_P_eq_exp_K (t : ℝ) :
    NormedSpace.exp ((-t) • (1 - D.P b)) = NormedSpace.exp ((-(t / 2)) • (1 - D.K b)) := by
  rw [D.one_sub_P, smul_smul]
  congr 2
  ring

end ReflectedFiber.Clocks
