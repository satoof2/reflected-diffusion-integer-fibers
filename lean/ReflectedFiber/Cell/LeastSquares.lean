module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Minimizing a sum of squares over part of the unknowns

For linear maps `R : W → X` and `T : M → X` into a finite-dimensional inner product space, the
minimum of `‖R v + T m‖²` over `m` is attained and is a quadratic form in `v` given by a symmetric
operator (`exists_schur`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ReflectedFiber.Cell

variable {W X M : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup M] [Module ℝ M]

theorem exists_schur (R : W →ₗ[ℝ] X) (T : M →ₗ[ℝ] X) :
    ∃ C : W →L[ℝ] W, (∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) ∧
      ∀ v, IsLeast (Set.range fun m => ‖R v + T m‖ ^ 2) ⟪C v, v⟫ := by
  let N := LinearMap.range T
  let A : W →L[ℝ] Nᗮ := Nᗮ.orthogonalProjectionOnto ∘L LinearMap.toContinuousLinearMap R
  have hA (v : W) : (A v : X) = R v - N.orthogonalProjectionOnto (R v) := by
    simp [A, Submodule.orthogonalProjectionOnto_orthogonal]
  have hC (v w : W) : ⟪(A.adjoint ∘L A) v, w⟫ = ⟪A v, A w⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_left]
  refine ⟨A.adjoint ∘L A, fun v w => (hC v w).trans ((real_inner_comm _ _).trans
    ((hC w v).symm.trans (real_inner_comm _ _))), fun v => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := (N.orthogonalProjectionOnto (R v)).2
    refine ⟨-m, ?_⟩
    dsimp only
    rw [hC, real_inner_self_eq_norm_sq, map_neg, ← sub_eq_add_neg, hm, ← hA, Submodule.norm_coe]
  · rintro _ ⟨m, rfl⟩
    dsimp only
    rw [hC, real_inner_self_eq_norm_sq]
    have h : A v = Nᗮ.orthogonalProjectionOnto (R v + T m) := by
      have h0 : Nᗮ.orthogonalProjectionOnto (T m) = 0 :=
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (K := N) ⟨m, rfl⟩
      rw [map_add, h0, add_zero]
      rfl
    rw [h]
    gcongr
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _

end ReflectedFiber.Cell
