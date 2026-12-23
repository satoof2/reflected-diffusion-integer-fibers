module

public import ReflectedFiber.Spectrum.MinMax

@[expose] public section

open Finset

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D)

/-- Convert the counting-normalized eigenvectors to the probability normalization of the
projection kernel. -/
noncomputable def probabilityMode (k : ℕ) (i : Fin (F.card k)) (z : F.State k) : ℝ :=
  Real.sqrt (F.card k : ℝ) * rankBasis F k i z

/-- The discrete projection kernel expressed in terms of valid ordered ranks. -/
theorem discrete_clusterKernel_eq_sum (k : ℕ) (a b : ℝ) (z w : F.State k) :
    F.clusterKernel k a b z w = ∑ i : Fin (F.card k),
      if a < F.eigenvalue k i ∧ F.eigenvalue k i < b
      then probabilityMode F k i z * probabilityMode F k i w else 0 := by
  let e : Fin (F.card k) ≃ F.State k := Fintype.equivOfCardEq (Fintype.card_fin _)
  unfold FiberFamily.clusterKernel
  dsimp only
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  have he : F.eigenvalue k (e.symm j) =
      (F.scale k : ℝ) ^ 2 * (1 - (D.P_isHermitian (F.rhs k)).eigenvalues j) := by
    simp only [FiberFamily.eigenvalue, dite_eq_left (e.symm j).isLt, Matrix.IsHermitian.eigenvalues]
    rfl
  rw [he]
  have hb : rankBasis F k (e.symm j) = (D.P_isHermitian (F.rhs k)).eigenvectorBasis j := by
    rw [rankBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact congrArg (D.P_isHermitian (F.rhs k)).eigenvectorBasis (e.apply_symm_apply j)
  split_ifs
  · simp only [probabilityMode, hb]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
  · simp

/-- A spectral window with no ranks beyond a cutoff can be represented by a finite sum. -/
theorem continuum_clusterKernel_eq_sum {V : Type*} {β : ℕ → ℝ} (u : ℕ → V → ℝ)
    {a b : ℝ} {N : ℕ} (hN : ∀ i, a < β i → β i < b → i < N) (x y : V) :
    Body.clusterKernel β u a b x y = ∑ i : Fin N,
      if a < β i ∧ β i < b then u i x * u i y else 0 := by
  classical
  unfold Body.clusterKernel
  let f : ℕ → ℝ := fun i => if a < β i ∧ β i < b then u i x * u i y else 0
  change _ = ∑ i : Fin N, f i
  rw [Fin.sum_univ_eq_sum_range f, finsum_cond_eq_sum_of_cond_iff _
    (t := (Finset.range N).filter (fun i => a < β i ∧ β i < b)), Finset.sum_filter]
  intro i _
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨hN i h.1 h.2, h⟩, And.right⟩

end ReflectedFiber.Spectrum
