module

public import ReflectedFiber.Contracts
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The discrete eigenbasis indexed by increasing accelerated eigenvalue, with multiplicity. -/
noncomputable def rankBasis : OrthonormalBasis (Fin (F.card k)) ℝ (EuclideanSpace ℝ (F.State k)) :=
  (D.P_isHermitian (F.rhs k)).eigenvectorBasis.reindex
    (Fintype.equivOfCardEq (Fintype.card_fin _) :
      Fin (F.card k) ≃ F.State k).symm

private noncomputable abbrev transition : EuclideanSpace ℝ (F.State k) →ₗ[ℝ]
    EuclideanSpace ℝ (F.State k) := Matrix.toEuclideanLin (F.P k)

private theorem transition_rankBasis (j : Fin (F.card k)) :
    transition F k (rankBasis F k j) =
      (D.P_isHermitian (F.rhs k)).eigenvalues₀ j • rankBasis F k j := by
  apply WithLp.ofLp_injective
  simp only [rankBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm, transition,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul]
  rw [(D.P_isHermitian (F.rhs k)).mulVec_eigenvectorBasis]
  let e : Fin (F.card k) ≃ F.State k := Fintype.equivOfCardEq (Fintype.card_fin _)
  change (D.P_isHermitian (F.rhs k)).eigenvalues₀ (e.symm (e j)) • _ = _
  rw [e.symm_apply_apply]

private theorem inner_eq_euclidean (x y : EuclideanSpace ℝ (F.State k)) :
    F.inner k x.ofLp y.ofLp = (F.card k : ℝ)⁻¹ * ⟪x, y⟫ := by
  simp only [FiberFamily.inner, PiLp.inner_apply, Real.inner_apply]

private theorem inner_eq_sum_rank (x : EuclideanSpace ℝ (F.State k)) :
    F.inner k x.ofLp x.ofLp = (F.card k : ℝ)⁻¹ *
      ∑ j, ⟪rankBasis F k j, x⟫ ^ 2 := by
  rw [inner_eq_euclidean, ← (rankBasis F k).sum_inner_mul_inner x x]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm x (rankBasis F k j), sq]

private theorem energy_eq_sum_rank (x : EuclideanSpace ℝ (F.State k)) :
    F.energy k x.ofLp = (F.card k : ℝ)⁻¹ *
      ∑ j : Fin (F.card k), F.eigenvalue k j * ⟪rankBasis F k j, x⟫ ^ 2 := by
  let b := rankBasis F k
  let T := transition F k
  have hs : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (D.P_isHermitian (F.rhs k))
  have h (j : Fin (F.card k)) :
      ⟪b j, x - T x⟫ = (1 - (D.P_isHermitian (F.rhs k)).eigenvalues₀ j) * ⟪b j, x⟫ := by
    rw [inner_sub_right, ← hs (b j) x]
    change ⟪b j, x⟫ - ⟪transition F k (rankBasis F k j), x⟫ = _
    rw [transition_rankBasis, real_inner_smul_left]
    ring
  calc
    _ = (F.scale k : ℝ) ^ 2 * ((F.card k : ℝ)⁻¹ * ⟪x, x - T x⟫) := by
      rw [← inner_eq_euclidean, FiberFamily.energy]
      rfl
    _ = _ := by
      rw [← b.sum_inner_mul_inner x (x - T x)]
      simp_rw [h, FiberFamily.eigenvalue, dite_eq_left (Fin.isLt _)]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← real_inner_comm x (b j)]
      change _ = (F.scale k : ℝ) ^ 2 *
        (1 - (D.P_isHermitian (F.rhs k)).eigenvalues₀ j) * ⟪b j, x⟫ ^ 2
      ring

private theorem rayleigh_lower {i : ℕ}
    {x : EuclideanSpace ℝ (F.State k)} (hx : ∀ j : Fin (F.card k), (j : ℕ) < i →
      ⟪rankBasis F k j, x⟫ = 0) :
    F.eigenvalue k i * F.inner k x.ofLp x.ofLp ≤ F.energy k x.ofLp := by
  rw [inner_eq_sum_rank, energy_eq_sum_rank, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  by_cases hj : (j : ℕ) < i
  · simp [hx _ hj]
  · exact mul_le_mul_of_nonneg_right (F.eigenvalue_le_eigenvalue (le_of_not_gt hj) j.2) (sq_nonneg _)

/-- A trial space of dimension greater than i with Rayleigh bound M gives a discrete upper bound. -/
theorem eigenvalue_le_of_finrank {i : ℕ} (hi : i < F.card k)
    {W : Submodule ℝ (EuclideanSpace ℝ (F.State k))} (hW : i < Module.finrank ℝ W)
    {M : ℝ} (hM : ∀ x ∈ W, F.energy k (WithLp.ofLp x) ≤ M * F.inner k x.ofLp x.ofLp) :
    F.eigenvalue k i ≤ M := by
  let L : W →ₗ[ℝ] Fin i → ℝ := LinearMap.pi fun j =>
    ((innerSL ℝ (rankBasis F k ⟨j, j.isLt.trans hi⟩)) : _ →ₗ[ℝ] ℝ) ∘ₗ W.subtype
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hW)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hx' : ∀ j : Fin (F.card k), (j : ℕ) < i → ⟪rankBasis F k j, (x : _)⟫ = 0 := by
    intro j hj
    exact congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩
  have hpos : 0 < F.inner k (WithLp.ofLp x.val) (WithLp.ofLp x.val) := by
    have hne : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hnorm : 0 < ‖x.val‖ := norm_pos_iff.2 hne
    rw [inner_eq_euclidean, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (F.card_pos k))) (by positivity)
  exact le_of_mul_le_mul_right ((rayleigh_lower F k hx').trans (hM x x.2)) hpos

/-- A vector supported on the first i + 1 modes has Rayleigh quotient at most the eigenvalue
of rank i. -/
theorem energy_le_eigenvalue_of_support {i : ℕ} (hi : i < F.card k)
    {x : EuclideanSpace ℝ (F.State k)} (hx : ∀ j : Fin (F.card k), i < (j : ℕ) →
      ⟪rankBasis F k j, x⟫ = 0) :
    F.energy k x.ofLp ≤ F.eigenvalue k i * F.inner k x.ofLp x.ofLp := by
  rw [inner_eq_sum_rank, energy_eq_sum_rank, mul_left_comm (F.eigenvalue k i),
    Finset.mul_sum univ _ (F.eigenvalue k i)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  by_cases hj : i < (j : ℕ)
  · simp [hx _ hj]
  · exact mul_le_mul_of_nonneg_right (F.eigenvalue_le_eigenvalue (le_of_not_gt hj) hi) (sq_nonneg _)

end ReflectedFiber.Spectrum
