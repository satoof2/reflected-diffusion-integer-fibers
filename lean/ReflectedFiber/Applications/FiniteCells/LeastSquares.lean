module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal equations over an ordered field

The algorithm of the section "A finite algorithm" in `paper/computation.tex`. The rows of `A` are
the edges, its columns the free parameters, and `b` contains the longitudinal increments. No rank
condition is assumed unless it is stated.

* `isLeast_iff`: `x` minimizes `‖b + A x‖²` if and only if `Aᵀ (b + A x) = 0`.
* `residual_unique`: the residual of a minimizer is unique, even if the minimizer is not.
* `exists_columns`, `range_cost_submatrix`, `isUnit_gram`: after deleting dependent columns the
  values are the same and the normal matrix is invertible.
* `exists_rat_solution`, `exists_rat_isLeast`: for rational data the minimum over `ℝ` is attained at
  a rational point.
* `polar`: the matrix entries are obtained from the values on sums.
-/

@[expose] public section

open Matrix

namespace ReflectedFiber.FiniteCells

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ε π : Type*} [Fintype ε] [Fintype π]

/-- The sum of squares `‖b + A x‖²`. -/
def lsq (A : Matrix ε π K) (b : ε → K) (x : π → K) : K := (b + A *ᵥ x) ⬝ᵥ (b + A *ᵥ x)

/-- The normal equations. -/
def IsNormal (A : Matrix ε π K) (b : ε → K) (x : π → K) : Prop := Aᵀ *ᵥ (b + A *ᵥ x) = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem isNormal_iff_gram {A : Matrix ε π K} {b : ε → K} {x : π → K} :
    IsNormal A b x ↔ (Aᵀ * A) *ᵥ x = -(Aᵀ *ᵥ b) := by
  rw [IsNormal, mulVec_add, mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The orthogonal splitting at a solution of the normal equations. -/
theorem IsNormal.lsq_eq {A : Matrix ε π K} {b : ε → K} {x : π → K} (h : IsNormal A b x)
    (y : π → K) : lsq A b y = lsq A b x + (A *ᵥ (y - x)) ⬝ᵥ (A *ᵥ (y - x)) := by
  have h1 : (b + A *ᵥ x) ⬝ᵥ (A *ᵥ (y - x)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  have h2 : b + A *ᵥ y = (b + A *ᵥ x) + A *ᵥ (y - x) := by rw [mulVec_sub]; abel
  rw [lsq, h2, lsq]
  generalize b + A *ᵥ x = r at h1 ⊢
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h1,
    dotProduct_comm (A *ᵥ (y - x)) r, h1]
  ring

theorem dotProduct_self_nonneg' (v : ε → K) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Normal equations.** They characterize the minimizers without a rank condition. -/
theorem isLeast_iff {A : Matrix ε π K} {b : ε → K} {x : π → K} :
    IsLeast (Set.range (lsq A b)) (lsq A b x) ↔ IsNormal A b x := by
  constructor
  · intro h
    set r := b + A *ᵥ x with hr
    set u := Aᵀ *ᵥ r with hu
    -- compare with the points `x - t u`
    have key (t : K) : 0 ≤ -(2 * t * (u ⬝ᵥ u)) + t ^ 2 * ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := by
      have h1 := h.2 ⟨x - t • u, rfl⟩
      have h2 : b + A *ᵥ (x - t • u) = r - t • (A *ᵥ u) := by
        rw [mulVec_sub, mulVec_smul, hr]; abel
      have h3 : r ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose]
      rw [lsq, lsq, h2, ← hr] at h1
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (A *ᵥ u) r, h3] at h1
      linarith
    have h0 : u ⬝ᵥ u = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (dotProduct_self_nonneg' u) (Ne.symm hne)
      have hw := dotProduct_self_nonneg' (A *ᵥ u)
      set p := u ⬝ᵥ u
      set q := (A *ᵥ u) ⬝ᵥ (A *ᵥ u)
      have hq : 0 < q + 1 := by linarith
      have h1 := key (p / (q + 1))
      have h2 : -(2 * (p / (q + 1)) * p) + (p / (q + 1)) ^ 2 * q =
          -(p / (q + 1)) ^ 2 * (q + 2) := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : 0 < (p / (q + 1)) ^ 2 * (q + 2) := by positivity
      linarith
    exact dotProduct_self_eq_zero.1 h0
  · refine fun h => ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [h.lsq_eq y]
    exact le_add_of_nonneg_right (dotProduct_self_nonneg' _)

/-- The corrected increments of any two minimizers agree. -/
theorem residual_unique {A : Matrix ε π K} {b : ε → K} {x y : π → K} (hx : IsNormal A b x)
    (hy : IsNormal A b y) : b + A *ᵥ x = b + A *ᵥ y := by
  have h1 := hx.lsq_eq y
  have h2 := hy.lsq_eq x
  have h3 := dotProduct_self_nonneg' (A *ᵥ (y - x))
  have h4 := dotProduct_self_nonneg' (A *ᵥ (x - y))
  have h5 : A *ᵥ (y - x) = 0 := dotProduct_self_eq_zero.1 (by linarith)
  rw [mulVec_sub, sub_eq_zero] at h5
  rw [h5]

/-! ### Dependent columns -/

/-- The normal matrix is invertible exactly when the columns are independent. -/
theorem isUnit_gram [DecidableEq π] (A : Matrix ε π K) :
    IsUnit (Aᵀ * A) ↔ LinearIndependent K A.col := by
  rw [← mulVec_injective_iff, ← mulVec_injective_iff_isUnit]
  have h := ker_mulVecLin_transpose_mul_self A
  rw [← coe_mulVecLin, ← coe_mulVecLin, ← LinearMap.ker_eq_bot, h, LinearMap.ker_eq_bot]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype ε] in
/-- Some independent columns span the space of all columns. -/
theorem exists_columns (A : Matrix ε π K) : ∃ J : Finset π,
    LinearIndependent K (A.submatrix id ((↑) : J → π)).col ∧
      LinearMap.range (A.submatrix id ((↑) : J → π)).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  obtain ⟨J, -, -, hJ, hli⟩ := exists_linearIndepOn_extension (K := K) (v := A.col)
    (linearIndepOn_empty K _) (Set.subset_univ ∅)
  have e : ((J.toFinset : Finset π) : Set π) = J := Set.coe_toFinset J
  refine ⟨J.toFinset, ?_, ?_⟩
  · rw [← e] at hli
    exact hli
  · rw [range_mulVecLin, range_mulVecLin]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨p, rfl⟩
      exact ⟨p.1, rfl⟩
    · rintro _ ⟨p, rfl⟩
      refine Submodule.span_mono ?_ (hJ ⟨p, Set.mem_univ _, rfl⟩)
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, Set.mem_toFinset.2 hq⟩, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Deleting columns that do not change the column space does not change the set of values. -/
theorem range_lsq_submatrix {A : Matrix ε π K} {J : Finset π}
    (hJ : LinearMap.range (A.submatrix id ((↑) : J → π)).mulVecLin = LinearMap.range A.mulVecLin)
    (b : ε → K) :
    Set.range (lsq (A.submatrix id ((↑) : J → π)) b) = Set.range (lsq A b) := by
  have h (v : ε → K) : (∃ x, (A.submatrix id ((↑) : J → π)) *ᵥ x = v) ↔ ∃ x, A *ᵥ x = v :=
    SetLike.ext_iff.1 hJ v
  ext c
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (h _).1 ⟨x, rfl⟩
    exact ⟨y, by rw [lsq, hy, lsq]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := (h _).2 ⟨x, rfl⟩
    exact ⟨y, by rw [lsq, hy, lsq]⟩

/-- **The algorithm of Appendix C.** Independent columns `J` can be chosen so that the reduced
normal matrix is invertible, and its unique solution gives the minimum over all parameters. -/
theorem exists_reduced_solution [DecidableEq π] (A : Matrix ε π K) (b : ε → K) : ∃ J : Finset π,
    IsUnit ((A.submatrix id ((↑) : J → π))ᵀ * A.submatrix id ((↑) : J → π)) ∧
      ∃! x, IsNormal (A.submatrix id ((↑) : J → π)) b x ∧
        IsLeast (Set.range (lsq A b)) (lsq (A.submatrix id ((↑) : J → π)) b x) := by
  obtain ⟨J, h1, h2⟩ := exists_columns A
  have hu := (isUnit_gram _).2 h1
  refine ⟨J, hu, ?_⟩
  set A' := A.submatrix id ((↑) : J → π)
  have hdet := (isUnit_iff_isUnit_det _).1 hu
  refine ⟨(A'ᵀ * A')⁻¹ *ᵥ -(A'ᵀ *ᵥ b), ?_, fun y hy => ?_⟩
  · have h3 : IsNormal A' b ((A'ᵀ * A')⁻¹ *ᵥ -(A'ᵀ *ᵥ b)) := by
      rw [isNormal_iff_gram, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    exact ⟨h3, range_lsq_submatrix h2 b ▸ isLeast_iff.2 h3⟩
  · rw [← isNormal_iff_gram.1 hy.1, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

/-- The minimum is attained for every matrix, singular or not. -/
theorem exists_isNormal (A : Matrix ε π K) (b : ε → K) : ∃ x, IsNormal A b x := by
  classical
  obtain ⟨J, -, x, ⟨-, h⟩, -⟩ := exists_reduced_solution A b
  obtain ⟨y, hy⟩ := h.1
  exact ⟨y, isLeast_iff.1 (hy ▸ h)⟩

/-! ### Rational data -/

omit [Fintype ε] in
/-- A rational linear system with a real solution has a rational one. -/
theorem exists_rat_solution {A : Matrix ε π ℚ} {b : ε → ℚ} {x : π → ℝ}
    (h : A.map (Rat.cast : ℚ → ℝ) *ᵥ x = fun e => (b e : ℝ)) : ∃ y, A *ᵥ y = b := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have hρ' (q : ℚ) : ρ (q : ℝ) = q := LinearMap.congr_fun hρ q
  refine ⟨fun p => ρ (x p), funext fun e => ?_⟩
  have h1 := congrArg ρ (congrFun h e)
  rw [hρ'] at h1
  rw [← h1]
  simp only [mulVec, dotProduct, map_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_eq_mul, ← map_smul, Rat.smul_def]

theorem lsq_cast (A : Matrix ε π ℚ) (b : ε → ℚ) (x : π → ℚ) :
    lsq (A.map (Rat.cast : ℚ → ℝ)) (fun e => (b e : ℝ)) (fun p => (x p : ℝ)) = (lsq A b x : ℚ) := by
  simp [lsq, mulVec, dotProduct]

/-- For rational data the minimum over the reals is the minimum over the rationals. -/
theorem isLeast_cast {A : Matrix ε π ℚ} {b : ε → ℚ} {x : π → ℚ} (h : IsNormal A b x) :
    IsLeast (Set.range (lsq (A.map (Rat.cast : ℚ → ℝ)) fun e => (b e : ℝ))) (lsq A b x : ℚ) := by
  rw [← lsq_cast, isLeast_iff, IsNormal]
  funext p
  have h1 : ((Aᵀ *ᵥ (b + A *ᵥ x)) p : ℝ) = 0 := by rw [h]; simp
  rw [Pi.zero_apply, ← h1]
  simp [mulVec, dotProduct]

theorem exists_rat_isLeast (A : Matrix ε π ℚ) (b : ε → ℚ) : ∃ x : π → ℚ,
    IsLeast (Set.range (lsq (A.map (Rat.cast : ℚ → ℝ)) fun e => (b e : ℝ))) (lsq A b x : ℚ) :=
  (exists_isNormal A b).imp fun _ => isLeast_cast

/-! ### Polarization -/

/-- The entries of a symmetric form are determined by its values on coordinate vectors and their
pairwise sums. -/
theorem polar {V : Type*} [AddCommGroup V] [Module K V] {B : V →ₗ[K] V →ₗ[K] K}
    (hB : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, LinearMap.add_apply, hB w v]
  ring

end ReflectedFiber.FiniteCells
