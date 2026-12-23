module

public import ReflectedFiber.Operators.Basic
public import ReflectedFiber.Gaussian
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Spectral representation of the discrete operators

The transition matrix, its powers and the resolvent of `L² (1 - P_L)` act diagonally on the
eigenbasis of `P_L`. `nsq_le_of_modes` bounds the norm of any operator that is diagonal on this
basis by the largest modulus of its multipliers.
-/

@[expose] public section

open Filter Matrix Topology
open scoped Polynomial RealInnerProductSpace

namespace ReflectedFiber.Operators

open Compact

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The eigenvectors of `P_L`. -/
noncomputable def mode (i : F.State k) : F.State k → ℝ :=
  ⇑((D.P_isHermitian (F.rhs k)).eigenvectorBasis i)

/-- The eigenvalue of `L² (1 - P_L)` on `mode i`. -/
noncomputable def level (i : F.State k) : ℝ :=
  (F.scale k : ℝ) ^ 2 * (1 - (D.P_isHermitian (F.rhs k)).eigenvalues i)

variable {F k}

theorem level_mem (i : F.State k) : level F k i ∈ Set.Icc 0 ((F.scale k : ℝ) ^ 2) := by
  have h : (D.P_isHermitian (F.rhs k)).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
    apply (show spectrum ℝ (F.P k) ⊆ Set.Icc 0 1 by
      rw [FiberFamily.P, Gaussian.P_eq_transition]
      exact Walk.spectrum_transition_subset)
    exact (D.P_isHermitian (F.rhs k)).eigenvalues_mem_spectrum_real i
  exact ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.2 h.2),
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ h.1)⟩

theorem mode_ne_zero (i : F.State k) : mode F k i ≠ 0 := fun h =>
  (D.P_isHermitian (F.rhs k)).eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)

theorem mulVec_mode (i : F.State k) :
    (F.P k).mulVec (mode F k i) = (1 - level F k i / (F.scale k : ℝ) ^ 2) • mode F k i := by
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  rw [level, mul_div_cancel_left₀ _ hL, sub_sub_cancel]
  exact (D.P_isHermitian (F.rhs k)).mulVec_eigenvectorBasis i

theorem pow_mulVec_mode (j : ℕ) (i : F.State k) : (F.P k ^ j).mulVec (mode F k i) =
    (1 - level F k i / (F.scale k : ℝ) ^ 2) ^ j • mode F k i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mulVec_mulVec, mulVec_mode, mulVec_smul, ih, smul_smul]
    congr 1
    ring

/-- An operator that is diagonal on the modes is bounded by its largest multiplier. -/
theorem nsq_le_of_modes {T : Module.End ℝ (F.State k → ℝ)} {c : F.State k → ℝ}
    (hT : ∀ i, T (mode F k i) = c i • mode F k i) {η : ℝ} (hc : ∀ i, |c i| ≤ η)
    (f : F.State k → ℝ) : nsq F k (T f) ≤ η ^ 2 * nsq F k f := by
  let b := (D.P_isHermitian (F.rhs k)).eigenvectorBasis
  have hn (x : EuclideanSpace ℝ (F.State k)) :
      nsq F k x.ofLp = (F.card k : ℝ)⁻¹ * ∑ i, ⟪b i, x⟫ ^ 2 := by
    have h := b.sum_sq_norm_inner_right x
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [h, EuclideanSpace.real_norm_sq_eq]
    simp only [FiberFamily.inner, sq]
  let x : EuclideanSpace ℝ (F.State k) := WithLp.toLp 2 f
  have he : T f = ∑ i, (⟪b i, x⟫ * c i) • mode F k i := by
    have h1 : f = ∑ i, ⟪b i, x⟫ • mode F k i := by
      have h := congrArg (WithLp.ofLp) (b.sum_repr x)
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, b.repr_apply_apply] at h
      exact h.symm
    conv_lhs => rw [h1]
    simp only [map_sum, map_smul, hT, smul_smul]
  have hcoef (i : F.State k) : ⟪b i, WithLp.toLp 2 (T f)⟫ = c i * ⟪b i, x⟫ := by
    have h1 : (WithLp.toLp 2 (T f) : EuclideanSpace ℝ (F.State k)) =
        ∑ j, (⟪b j, x⟫ * c j) • b j := by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_sum]
      exact he
    rw [h1, b.orthonormal.inner_right_fintype, mul_comm]
  have h1 := hn (WithLp.toLp 2 (T f))
  have h2 := hn x
  change nsq F k (T f) = _ at h1
  change nsq F k f = _ at h2
  rw [h1, h2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_card_pos F).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hcoef, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2

/-! ### The resolvent -/

variable (F k) in
/-- The resolvent `(1 + L² (1 - P_L))⁻¹`. -/
noncomputable def resolvent : Module.End ℝ (F.State k → ℝ) :=
  Matrix.toLin' (1 + (F.scale k : ℝ) ^ 2 • (1 - F.P k))⁻¹

private theorem isUnit_shift : IsUnit (1 + (F.scale k : ℝ) ^ 2 • (1 - F.P k)).det := by
  have h : (1 - F.P k).PosSemidef := by
    rw [FiberFamily.P, Gaussian.P_eq_transition]
    exact Walk.one_sub_transition_posSemidef
  exact (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.PosDef.one.add_posSemidef (h.smul (sq_nonneg _))).isUnit

/-- The resolvent solves the equation in `Contract.ResolventLimit` with `α = 1`. -/
theorem resolvent_spec (g : F.State k → ℝ) :
    (1 : ℝ) • resolvent F k g + (F.scale k : ℝ) ^ 2 •
      (resolvent F k g - (F.P k).mulVec (resolvent F k g)) = g := by
  have h : (1 + (F.scale k : ℝ) ^ 2 • (1 - F.P k)).mulVec (resolvent F k g) = g := by
    rw [resolvent, Matrix.toLin'_apply, mulVec_mulVec, mul_nonsing_inv _ isUnit_shift, one_mulVec]
  rw [one_smul]
  rwa [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec] at h

theorem resolvent_mode (i : F.State k) :
    resolvent F k (mode F k i) = (1 + level F k i)⁻¹ • mode F k i := by
  have h0 : 1 + level F k i ≠ 0 := by linarith [(level_mem i).1]
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  have h : (1 + (F.scale k : ℝ) ^ 2 • (1 - F.P k)).mulVec (mode F k i) =
      (1 + level F k i) • mode F k i := by
    rw [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_mode, sub_smul, one_smul,
      sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hL, add_smul, one_smul]
  have h1 : resolvent F k ((1 + level F k i) • mode F k i) = mode F k i := by
    rw [← h, resolvent, Matrix.toLin'_apply, mulVec_mulVec, nonsing_inv_mul _ isUnit_shift,
      one_mulVec]
  rw [map_smul] at h1
  rw [eq_inv_smul_iff₀ h0, h1]

theorem aeval_resolvent_mode (p : ℝ[X]) (i : F.State k) :
    Polynomial.aeval (resolvent F k) p (mode F k i) =
      p.eval (1 + level F k i)⁻¹ • mode F k i :=
  Module.End.aeval_apply_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (resolvent_mode i), mode_ne_zero i⟩

/-- Two times of the walk, compared through scalar multipliers. -/
theorem nsq_pow_sub_pow_le {η : ℝ} {j l : ℕ}
    (h : ∀ x ∈ Set.Icc 0 ((F.scale k : ℝ) ^ 2),
      |(1 - x / (F.scale k : ℝ) ^ 2) ^ j - (1 - x / (F.scale k : ℝ) ^ 2) ^ l| ≤ η)
    (f : F.State k → ℝ) :
    nsq F k (fun z => (F.P k ^ j).mulVec f z - (F.P k ^ l).mulVec f z) ≤ η ^ 2 * nsq F k f := by
  refine nsq_le_of_modes (T := Matrix.toLin' (F.P k ^ j) - Matrix.toLin' (F.P k ^ l))
    (c := fun i => (1 - level F k i / (F.scale k : ℝ) ^ 2) ^ j -
      (1 - level F k i / (F.scale k : ℝ) ^ 2) ^ l) (fun i => ?_) (fun i => h _ (level_mem i)) f
  rw [LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, pow_mulVec_mode,
    pow_mulVec_mode, sub_smul]

end ReflectedFiber.Operators
