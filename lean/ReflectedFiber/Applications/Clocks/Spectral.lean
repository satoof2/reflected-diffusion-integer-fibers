import FiberMix.Spectrum
import FiberMix.TVFinite

/-!
# The spectrum of a kernel on functions of mean zero

FiberMix defines the gap and the rate `ρ` of a symmetric kernel through the eigenvalues of its
restriction to functions of mean zero. Here they are characterized without that construction, and
`ρ < 1` is shown to imply that every positive threshold is reached.
-/

open Finset Matrix

namespace ReflectedFiber.Clocks

open FiberMix (Kernel TV uniform worstTV Hit lambda₂ rho)

/-- The eigenvalues of `Q` with an eigenfunction of mean zero. -/
def meanZeroEigenvalues {X : Type*} [Fintype X] (Q : Matrix X X ℝ) : Set ℝ :=
  {a | ∃ f : X → ℝ, f ≠ 0 ∧ ∑ x, f x = 0 ∧ Q *ᵥ f = a • f}

variable {X : Type*} [Fintype X] [DecidableEq X] (Q : Kernel X)

/-- They are the eigenvalues listed by FiberMix. -/
theorem meanZeroEigenvalues_eq_range :
    meanZeroEigenvalues Q.mat = Set.range (FiberMix.Spectral.z Q) := by
  ext a
  constructor
  · rintro ⟨f, hf, h0, ha⟩
    have hN : 0 < ∑ x, f x ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
      exact sum_pos' (fun x _ => sq_nonneg _) ⟨x, mem_univ x, sq_pos_of_ne_zero hx⟩
    set c := (√(∑ x, f x ^ 2))⁻¹ with hc
    refine FiberMix.eigen_index Q (c • f) ?_ ?_ a ?_
    · simp [← mul_sum, h0]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      rw [hc, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    · rw [mulVec_smul, ha, smul_comm]
  · rintro ⟨i, rfl⟩
    refine ⟨FiberMix.Spectral.vec Q i, fun h => ?_, FiberMix.Spectral.mean_vec Q i,
      FiberMix.Spectral.eigen Q i⟩
    have := FiberMix.Spectral.norm_vec Q i
    simp [h] at this

variable [Nontrivial X]

/-- `λ₂` is the largest eigenvalue on functions of mean zero. -/
theorem isGreatest_lambda₂ : IsGreatest (meanZeroEigenvalues Q.mat) (lambda₂ Q) := by
  rw [meanZeroEigenvalues_eq_range]
  obtain ⟨i, hi⟩ := FiberMix.lambda₂_attained Q
  exact ⟨⟨i, hi.symm⟩, Set.forall_mem_range.2 (FiberMix.z_le Q)⟩

/-- `ρ` is the largest absolute value of an eigenvalue on functions of mean zero. -/
theorem isGreatest_rho : IsGreatest (abs '' meanZeroEigenvalues Q.mat) (rho Q) := by
  rw [meanZeroEigenvalues_eq_range]
  obtain ⟨i, hi⟩ := FiberMix.rho_attained Q
  refine ⟨⟨_, ⟨i, rfl⟩, hi.symm⟩, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact FiberMix.abs_z_le Q j

theorem rho_nonneg : 0 ≤ rho Q := by
  obtain ⟨i, hi⟩ := FiberMix.rho_attained Q
  exact hi ▸ abs_nonneg _

/-- The entries of the powers converge to the uniform law at the rate `ρ`. -/
theorem abs_pow_sub_uniform_le (t : ℕ) (x y : X) :
    |(Q ^ t) x y - uniform y| ≤ rho Q ^ t := by
  have hM : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hM1 : (Fintype.card X : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  set f : X → ℝ := Pi.single x (1 : ℝ) - fun _ => (Fintype.card X : ℝ)⁻¹ with hf
  have h0 : ∑ y, f y = 0 := by simp [hf, sum_sub_distrib, hM.ne']
  have h1 : ∑ y, f y ^ 2 ≤ 1 := by
    have e (y : X) : f y ^ 2 = (Pi.single x (1 - 2 * (Fintype.card X : ℝ)⁻¹) : X → ℝ) y +
        (Fintype.card X : ℝ)⁻¹ ^ 2 := by
      by_cases h : y = x
      · subst h; simp [hf]; ring
      · simp [hf, h]
    simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_pi_single', mem_univ,
      ite_true]
    have : (Fintype.card X : ℝ) * (Fintype.card X : ℝ)⁻¹ ^ 2 = (Fintype.card X : ℝ)⁻¹ := by
      field_simp
    rw [this]
    linarith [inv_pos.2 hM]
  have h2 : ((Q.mat ^ t) *ᵥ f) y = (Q ^ t) x y - uniform y := by
    have hc := congrFun (FiberMix.Spectral.act_const (Q ^ t) (Fintype.card X : ℝ)⁻¹) y
    rw [hf, mulVec_sub, Pi.sub_apply]
    refine congrArg₂ (· - ·) ?_ (hc.trans (one_div _).symm)
    simpa using (Q ^ t).symm y x
  have h3 := (FiberMix.pow_contraction Q f h0 t).trans
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg (rho_nonneg Q) _))
  have h4 := (single_le_sum (f := fun y => ((Q.mat ^ t) *ᵥ f) y ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ y)).trans h3
  rw [h2, mul_one, mul_comm 2 t, pow_mul] at h4
  exact abs_le_of_sq_le_sq h4 (pow_nonneg (rho_nonneg Q) _)

/-- If `ρ < 1`, every positive threshold is reached. -/
theorem exists_hit (h : rho Q < 1) {ε : ℝ} (hε : 0 < ε) : ∃ t, Hit Q ε t := by
  have hM : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * ε / Fintype.card X by positivity) h
  refine FiberMix.exists_hit_iff.2 ⟨t, (FiberMix.worstTV_le_iff Q t ε).2 fun x => ?_⟩
  rw [TV, div_le_iff₀ two_pos]
  calc ∑ y, |(Q ^ t) x y - uniform y| ≤ ∑ _y : X, 2 * ε / Fintype.card X :=
        sum_le_sum fun y _ => (abs_pow_sub_uniform_le Q t x y).trans ht.le
    _ = ε * 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

end ReflectedFiber.Clocks
