module

public import ReflectedFiber.Contracts
import ReflectedFiber.Precision.Continuous

/-!
# Orthonormal frames of a cluster of eigenspaces

* `coeff_eq_zero`: a continuous function multiplied by `exp (-b)` by the semigroup at time one is
  orthogonal to all eigenfunctions with eigenvalue different from `b`. This identifies the
  eigenspace of a limit of discrete eigenfunctions.
* `sum_mul_eq_of_frame`: every orthonormal system of the size of the cluster inside its span has
  the same projection kernel.
-/

@[expose] public section

open MeasureTheory Set

namespace ReflectedFiber.Spectrum

open Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
  {β : ℕ → ℝ} {u : ℕ → V → ℝ}

/-- **Identification of the eigenspace** by the semigroup at time one. -/
theorem coeff_eq_zero (hK : IsCompact K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {W : V → ℝ} (hW : ContinuousOn W K) {b : ℝ}
    (he : ∀ x ∈ K, heatOp K q 1 W x = Real.exp (-b) * W x) {l : ℕ} (hl : β l ≠ b) :
    ∫ x, W x * u l x ∂vol K = 0 := by
  have h1 := Precision.heatOp_coeff hK hi hC h hs l hW one_pos
  have h2 : ∫ x, heatOp K q 1 W x * u l x ∂vol K =
      Real.exp (-b) * ∫ x, W x * u l x ∂vol K := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_mem_vol hK).mono fun x hx => ?_)
    simp only [he x hx, mul_assoc]
  rw [h2, mul_one] at h1
  by_contra h0
  exact hl (neg_injective (Real.exp_injective (mul_right_cancel₀ h0 h1))).symm

/-- **Invariance of the projection kernel.** The functions `W i` are orthonormal and orthogonal to
all eigenfunctions outside the cluster `r`, and there are as many of them as in the cluster. Then
both systems have the same projection kernel on `K × K`. -/
theorem sum_mul_eq_of_frame (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : IsSpectrum K C β u) {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    (hr : Function.Injective r) {W : ι → V → ℝ} (hW : ∀ i, ContinuousOn (W i) K)
    (ho : ∀ i j, ∫ x, W i x * W j x ∂vol K = if i = j then 1 else 0)
    (h0 : ∀ i l, l ∉ range r → ∫ x, W i x * u l x ∂vol K = 0) {x y : V} (hx : x ∈ K)
    (hy : y ∈ K) : ∑ i, W i x * W i y = ∑ i, u (r i) x * u (r i) y := by
  have hWL (i : ι) : MemLp (W i) 2 (vol K) := memLp_of_continuousOn hK hi (hW i) 2
  have huL (l : ℕ) : MemLp (u l) 2 (vol K) := memLp_of_continuousOn hK hi (hs.continuousOn l) 2
  let O : ι → ι → ℝ := fun i l => ∫ x, W i x * u (r l) x ∂vol K
  -- pairing with a combination of the cluster
  have hpair {g : V → ℝ} (hg : MemLp g 2 (vol K)) (i : ι) :
      ∫ x, g x * ∑ l, O i l * u (r l) x ∂vol K = ∑ l, O i l * ∫ x, g x * u (r l) x ∂vol K := by
    simp only [Finset.mul_sum, mul_left_comm (g _)]
    have hint (l : ι) : Integrable (fun x => O i l * (g x * u (r l) x)) (vol K) :=
      (hg.integrable_mul (huL (r l))).const_mul (O i l)
    rw [integral_finsetSum _ fun l _ => hint l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  have hsumL (i : ι) : MemLp (fun x => ∑ l, O i l * u (r l) x) 2 (vol K) :=
    memLp_finsetSum _ fun l _ => (huL (r l)).const_mul (O i l)
  -- expansion in the cluster
  have hexp (i : ι) : ∀ x ∈ K, W i x = ∑ l, O i l * u (r l) x := by
    have h1 := hs.complete (fun x => W i x - ∑ l, O i l * u (r l) x) ((hWL i).sub (hsumL i))
      fun j => by
        have e : ∫ x, (∑ l, O i l * u (r l) x) * u j x ∂vol K =
            ∑ l, O i l * if j = r l then 1 else 0 := by
          rw [← Finset.sum_congr rfl fun l _ => congrArg (O i l * ·) (hs.orthonormal j (r l)),
            ← hpair (huL j) i]
          exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
        simp only [sub_mul]
        have hsub : ∫ x, (W i x * u j x - (∑ l, O i l * u (r l) x) * u j x) ∂vol K =
            ∫ x, W i x * u j x ∂vol K - ∫ x, (∑ l, O i l * u (r l) x) * u j x ∂vol K :=
          integral_sub ((hWL i).integrable_mul (huL j)) ((hsumL i).integrable_mul (huL j))
        rw [hsub, e]
        by_cases hj : j ∈ range r
        · obtain ⟨l, rfl⟩ := hj
          simp [hr.eq_iff, O]
        · rw [h0 i j hj, Finset.sum_eq_zero, sub_zero]
          intro l _
          rw [ite_eq_right fun h => hj ⟨l, h.symm⟩, mul_zero]
    refine eqOn_of_ae_eq_vol hK hc hi (hW i) ?_ (h1.mono fun x hx => sub_eq_zero.1 hx)
    exact continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hs.continuousOn (r l))
  -- the coefficient matrix is orthogonal
  have hOO : Matrix.of O * (Matrix.of O).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← ho i j]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have e : ∫ x, W i x * W j x ∂vol K = ∫ x, W i x * ∑ l, O j l * u (r l) x ∂vol K :=
      integral_congr_ae ((ae_mem_vol hK).mono fun x hx => by simp only [hexp j x hx])
    rw [e, hpair (hWL i) j]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hO (l l' : ι) : ∑ i, O i l * O i l' = if l = l' then 1 else 0 := by
    have hOO' : (Matrix.of O).transpose * Matrix.of O = 1 := mul_eq_one_comm.1 hOO
    have h := congrFun (congrFun hOO' l) l'
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  rw [Finset.sum_congr rfl fun i _ => by rw [hexp i x hx, hexp i y hy]]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ l, ∑ l', (∑ i, O i l * O i l') * (u (r l) x * u (r l') y) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [hO]

end ReflectedFiber.Spectrum
