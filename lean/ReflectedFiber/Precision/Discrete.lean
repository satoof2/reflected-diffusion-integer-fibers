module

public import ReflectedFiber.Contracts
import ReflectedFiber.Profile
import ReflectedFiber.Walk
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exponential bounds for the worst distance of the walk

The discrete part of the section "No lower cutoff on the accuracy" of `paper/spectra.tex`, for a
single index `k`. With `θ = 1 - λ₁ / L²`:

* `gap`: `0 ≤ θ < 1`, there is an eigenfunction of mean zero for `θ`, and `P` contracts mean zero
  functions in `L²` by `θ`.
* `worst_lower`: `θ ^ m / 2 ≤ d m` for all `m`, from the point where the eigenfunction is extremal.
* `worst_upper`: `d (a + j) ≤ (B + 1) / 2 * θ ^ j` if the density at time `a` is at most `B`.
* `worst_bounds`: both bounds for all times in terms of `Contract.rate`.
-/

@[expose] public section

open Filter Set Topology Matrix

namespace ReflectedFiber.Precision

/-! ### Symmetric stochastic matrices with a simple top eigenvalue -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.IsHermitian)

theorem coeff_mulVec (i : ι) (f : ι → ℝ) :
    ⇑(hP.eigenvectorBasis i) ⬝ᵥ (P *ᵥ f) =
      hP.eigenvalues i * (⇑(hP.eigenvectorBasis i) ⬝ᵥ f) := by
  have hs : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP
  rw [dotProduct_mulVec, ← mulVec_transpose, hs, hP.mulVec_eigenvectorBasis, smul_dotProduct,
    smul_eq_mul]

/-- Parseval's identity in the eigenbasis. -/
theorem sum_coeff_sq (f : ι → ℝ) :
    ∑ i, (⇑(hP.eigenvectorBasis i) ⬝ᵥ f) ^ 2 = ∑ z, f z ^ 2 := by
  have h := hP.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 f)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
  simp [dotProduct, mul_comm]

/-- If the eigenvalue `1` has only constant eigenfunctions, the second eigenvalue `θ` is smaller
than one, has an eigenfunction of mean zero, and bounds the matrix on functions of mean zero. -/
theorem spectral_gap (h1 : P *ᵥ 1 = 1) (hI : ∀ i, hP.eigenvalues i ∈ Icc (0 : ℝ) 1)
    (hc : ∀ f, P *ᵥ f = f → ∀ z w, f z = f w) (hcard : 1 < Fintype.card ι) :
    hP.eigenvalues₀ ⟨1, hcard⟩ < 1 ∧
      (∃ f, P *ᵥ f = hP.eigenvalues₀ ⟨1, hcard⟩ • f ∧ ∑ z, f z = 0 ∧ f ≠ 0) ∧
      ∀ f, ∑ z, f z = 0 →
        ∑ z, (P *ᵥ f) z ^ 2 ≤ hP.eigenvalues₀ ⟨1, hcard⟩ ^ 2 * ∑ z, f z ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (one_pos.trans hcard)
  set v : ι → ι → ℝ := fun i => ⇑(hP.eigenvectorBasis i) with hv
  have hvP (i : ι) : P *ᵥ v i = hP.eigenvalues i • v i := hP.mulVec_eigenvectorBasis i
  have hcoeff (i : ι) (f : ι → ℝ) : v i ⬝ᵥ (P *ᵥ f) = hP.eigenvalues i * (v i ⬝ᵥ f) :=
    coeff_mulVec hP i f
  have hne (i : ι) : ∃ z, v i z ≠ 0 := by
    by_contra! h
    refine hP.eigenvectorBasis.orthonormal.ne_zero i ?_
    ext z
    exact h z
  have hconst (i : ι) (hi : hP.eigenvalues i = 1) : ∀ z w, v i z = v i w :=
    hc _ (by rw [hvP, hi, one_smul])
  -- the constant function is not orthogonal to some `v j`, which is therefore constant
  obtain ⟨j, hj⟩ : ∃ j, v j ⬝ᵥ 1 ≠ 0 := by
    by_contra! h
    have h2 := sum_coeff_sq hP (1 : ι → ℝ)
    rw [Finset.sum_eq_zero fun i _ => by rw [show _ ⬝ᵥ (1 : ι → ℝ) = 0 from h i]; norm_num] at h2
    have h3 : 0 < ∑ z : ι, (1 : ι → ℝ) z ^ 2 :=
      Finset.sum_pos (fun z _ => by simp) Finset.univ_nonempty
    exact h3.ne h2
  have hlj : hP.eigenvalues j = 1 := by
    have h2 := hcoeff j 1
    rw [h1] at h2
    exact (mul_right_cancel₀ hj (by rw [one_mul]; exact h2)).symm
  have horth (i : ι) (hi : i ≠ j) : ∑ z, v i z = 0 := by
    obtain ⟨z₀, hz₀⟩ := hne j
    have h2 : inner ℝ (hP.eigenvectorBasis i) (hP.eigenvectorBasis j) = (0 : ℝ) :=
      hP.eigenvectorBasis.orthonormal.2 hi
    rw [PiLp.inner_apply] at h2
    have h3 : ∑ z, v j z₀ * v i z = 0 := by
      rw [← h2]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hconst j hlj z₀ z]
      simp [hv]
    rw [← Finset.mul_sum] at h3
    exact (mul_eq_zero.1 h3).resolve_left hz₀
  have hlt (i : ι) (hi : i ≠ j) : hP.eigenvalues i < 1 := by
    refine lt_of_le_of_ne (hI i).2 fun h => ?_
    obtain ⟨z₀, hz₀⟩ := hne i
    have h2 := horth i hi
    rw [Finset.sum_congr rfl fun z _ => hconst i h z z₀, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).elim (Nat.cast_ne_zero.2 (one_pos.trans hcard).ne') hz₀
  -- `j` has index zero in the decreasing enumeration
  set e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hl (i : ι) : hP.eigenvalues i = hP.eigenvalues₀ (e.symm i) := rfl
  have hl' (i : Fin (Fintype.card ι)) : hP.eigenvalues (e i) = hP.eigenvalues₀ i := by
    rw [hl, e.symm_apply_apply]
  have hj0 : e ⟨0, one_pos.trans hcard⟩ = j := by
    by_contra h
    have h2 := hlt _ h
    rw [hl'] at h2
    have h3 : hP.eigenvalues₀ (e.symm j) ≤ hP.eigenvalues₀ ⟨0, one_pos.trans hcard⟩ :=
      hP.eigenvalues₀_antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
    rw [← hl, hlj] at h3
    exact absurd h2 (not_lt.2 h3)
  have hj1 : e ⟨1, hcard⟩ ≠ j := by
    rw [← hj0]
    exact fun h => by simpa using e.injective h
  have hle (i : ι) (hi : i ≠ j) : hP.eigenvalues i ≤ hP.eigenvalues₀ ⟨1, hcard⟩ := by
    rw [hl]
    refine hP.eigenvalues₀_antitone (Fin.mk_le_of_le_val ?_)
    refine Nat.one_le_iff_ne_zero.2 fun h => hi ?_
    rw [← hj0, ← e.apply_symm_apply i]
    exact congrArg e (Fin.ext h)
  refine ⟨hl' ⟨1, hcard⟩ ▸ hlt _ hj1, ⟨v (e ⟨1, hcard⟩), ?_, horth _ hj1, ?_⟩, fun f hf => ?_⟩
  · rw [hvP, hl']
  · obtain ⟨z, hz⟩ := hne (e ⟨1, hcard⟩)
    exact fun h => hz (congrFun h z)
  · rw [← sum_coeff_sq hP (P *ᵥ f), ← sum_coeff_sq hP f, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (v i ⬝ᵥ (P *ᵥ f)) ^ 2 ≤ _ * (v i ⬝ᵥ f) ^ 2
    rw [hcoeff, mul_pow]
    by_cases hi : i = j
    · have h2 : v i ⬝ᵥ f = 0 := by
        subst hi
        obtain ⟨z₀, -⟩ := hne i
        simp only [dotProduct]
        rw [Finset.sum_congr rfl fun z _ => by rw [hconst i hlj z z₀], ← Finset.mul_sum, hf,
          mul_zero]
      rw [h2]
      simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hI i).1 (hle i hi) 2) (sq_nonneg _)

end Matrix

/-! ### The walk on one fiber -/

section Walk

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The second largest eigenvalue `θ` of `P`. -/
noncomputable def theta : ℝ := 1 - F.eigenvalue k 1 / (F.scale k : ℝ) ^ 2

theorem rate_eq : Contract.rate F k = -(F.scale k : ℝ) ^ 2 * Real.log (theta F k) := rfl

variable {F k}

/-- The convention `eigenvalue k 1 = 0` for a single state does not interfere. -/
theorem one_lt_card (h : F.eigenvalue k 1 ≠ 0) : 1 < F.card k := by
  by_contra hc
  exact h (by rw [FiberFamily.eigenvalue, dite_eq_right hc])

theorem theta_eq (h : 1 < F.card k) :
    theta F k = (D.P_isHermitian (F.rhs k)).eigenvalues₀ ⟨1, h⟩ := by
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  rw [theta, FiberFamily.eigenvalue, dite_eq_left h, mul_div_cancel_left₀ _ hL, sub_sub_cancel]

theorem eigenvalues_P_mem_Icc (i : F.State k) :
    (D.P_isHermitian (F.rhs k)).eigenvalues i ∈ Icc (0 : ℝ) 1 := by
  have key : ∀ (Q : Matrix (F.State k) (F.State k) ℝ) (hQ : Q.IsHermitian),
      Q = Walk.transition D (F.rhs k) → ∀ i, hQ.eigenvalues i ∈ Icc (0 : ℝ) 1 := by
    rintro _ hQ rfl i
    exact Walk.eigenvalues_mem_Icc i
  exact key _ _ (Walk.eq_transition (fun _ _ h => D.P_apply_of_ne h) D.sum_P) i

theorem P_mulVec_one : F.P k *ᵥ 1 = 1 := by
  ext z
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
  exact D.sum_P z

theorem const_of_P_mulVec_eq (f : F.State k → ℝ) (h : F.P k *ᵥ f = f) (z w : F.State k) :
    f z = f w := by
  have e : F.P k = Walk.transition D (F.rhs k) :=
    Walk.eq_transition (fun _ _ h => D.P_apply_of_ne h) D.sum_P
  rw [e] at h
  exact Walk.eq_of_transition_mulVec_eq (F.preconnected k) h z w

/-- **The gap of the walk on one fiber.** -/
theorem gap (h : 1 < F.card k) : 0 ≤ theta F k ∧ theta F k < 1 ∧
    (∃ f, F.P k *ᵥ f = theta F k • f ∧ ∑ z, f z = 0 ∧ f ≠ 0) ∧
    ∀ f, ∑ z, f z = 0 → ∑ z, (F.P k *ᵥ f) z ^ 2 ≤ theta F k ^ 2 * ∑ z, f z ^ 2 := by
  have h2 := spectral_gap (D.P_isHermitian (F.rhs k)) P_mulVec_one eigenvalues_P_mem_Icc
    const_of_P_mulVec_eq h
  rw [theta_eq h]
  refine ⟨?_, h2⟩
  have h3 := eigenvalues_P_mem_Icc (F := F) (k := k)
    (Fintype.equivOfCardEq (Fintype.card_fin _) ⟨1, h⟩)
  rw [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h3
  exact h3.1

/-- **Lower bound for the worst start.** The start depends on `k`; for a prescribed start the
eigenfunction may be small and the bound fails. -/
theorem worst_lower (h : 1 < F.card k) (m : ℕ) : 1 / 2 * theta F k ^ m ≤ F.worstTV k m := by
  obtain ⟨h0, -, ⟨f, hf, hsum, hne⟩, -⟩ := gap h
  have hpow : ∀ m : ℕ, (F.P k ^ m) *ᵥ f = theta F k ^ m • f := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hf, mulVec_smul, ih, smul_smul, pow_succ']
  obtain ⟨z, hz⟩ := Finite.exists_max fun z => |f z|
  have hz0 : 0 < |f z| := by
    refine (abs_nonneg _).lt_of_ne' fun h2 => hne ?_
    ext w
    exact abs_eq_zero.1 (((hz w).trans_eq h2).antisymm (abs_nonneg _))
  have e : theta F k ^ m * f z = ∑ w, ((F.P k ^ m) z w - (F.card k : ℝ)⁻¹) * f w := by
    have h2 := congrFun (hpow m) z
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero, h2]
  have h3 : theta F k ^ m * |f z| ≤ 2 * F.tv k m z * |f z| := by
    calc theta F k ^ m * |f z| = |theta F k ^ m * f z| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg h0 m)]
      _ ≤ ∑ w, |((F.P k ^ m) z w - (F.card k : ℝ)⁻¹) * f w| := by
          rw [e]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w, |(F.P k ^ m) z w - (F.card k : ℝ)⁻¹| * |f z| :=
          Finset.sum_le_sum fun w _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz w) (abs_nonneg _)
      _ = 2 * F.tv k m z * |f z| := by
          rw [← Finset.sum_mul, FiberFamily.tv]; ring
  have h4 := le_of_mul_le_mul_right h3 hz0
  have h5 := Profile.tv_le_worstTV' F k m z
  linarith

/-- The centered rows are contracted in `L²`. -/
theorem sum_sq_row_le (h : 1 < F.card k) (a j : ℕ) (z : F.State k) :
    ∑ w, ((F.P k ^ (a + j)) z w - (F.card k : ℝ)⁻¹) ^ 2 ≤
      (theta F k ^ j) ^ 2 * ∑ w, ((F.P k ^ a) z w - (F.card k : ℝ)⁻¹) ^ 2 := by
  obtain ⟨-, -, -, hcon⟩ := gap h
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  induction j with
  | zero => simp
  | succ j ih =>
    set g : F.State k → ℝ := fun w => (F.P k ^ (a + j)) z w - (F.card k : ℝ)⁻¹ with hg
    have hg0 : ∑ w, g w = 0 := by
      simp only [hg, Finset.sum_sub_distrib, Profile.sum_pow, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change 1 - (F.card k : ℝ) * _ = 0
      rw [mul_inv_cancel₀ hM, sub_self]
    have e : ∀ w, (F.P k ^ (a + (j + 1))) z w - (F.card k : ℝ)⁻¹ = (F.P k *ᵥ g) w := fun w => by
      simp only [mulVec, dotProduct, hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [D.sum_P, one_mul, ← add_assoc, pow_succ, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm]
      exact congrArg (· * (F.P k ^ (a + j)) z u) (D.P_comm u w)
    simp only [e]
    calc _ ≤ theta F k ^ 2 * ∑ w, g w ^ 2 := hcon g hg0
      _ ≤ theta F k ^ 2 * ((theta F k ^ j) ^ 2 *
          ∑ w, ((F.P k ^ a) z w - (F.card k : ℝ)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

/-- **Upper bound after a smoothing block.** -/
theorem worst_upper (h : 1 < F.card k) {a : ℕ} {B : ℝ} (hB : ∀ z w, F.density k a z w ≤ B)
    (j : ℕ) : F.worstTV k (a + j) ≤ (B + 1) / 2 * theta F k ^ j := by
  have h0 := (gap h).1
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  refine ciSup_le fun z => ?_
  have hd (w : F.State k) : 0 ≤ F.density k a z w :=
    mul_nonneg hM.le (Profile.pow_nonneg' F k a z w)
  have hB0 : 0 ≤ B := (hd z).trans (hB z z)
  have hg (w : F.State k) :
      ((F.P k ^ a) z w - (F.card k : ℝ)⁻¹) ^ 2 ≤ ((B + 1) / F.card k) ^ 2 := by
    have e : (F.P k ^ a) z w - (F.card k : ℝ)⁻¹ = (F.density k a z w - 1) / F.card k := by
      rw [FiberFamily.density]
      field_simp
    rw [e, sq_le_sq, abs_div, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith : 0 ≤ B + 1), abs_le]
    constructor <;> linarith [hd w, hB z w]
  have h1 : ∑ w, ((F.P k ^ a) z w - (F.card k : ℝ)⁻¹) ^ 2 ≤ (B + 1) ^ 2 / F.card k := by
    refine (Finset.sum_le_sum fun w _ => hg w).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (F.card k : ℝ) * _ = _
    field_simp
  have h2 : (∑ w, |(F.P k ^ (a + j)) z w - (F.card k : ℝ)⁻¹|) ^ 2 ≤
      ((B + 1) * theta F k ^ j) ^ 2 := by
    calc _ ≤ (F.card k : ℝ) * ∑ w, |(F.P k ^ (a + j)) z w - (F.card k : ℝ)⁻¹| ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun w => |(F.P k ^ (a + j)) z w - (F.card k : ℝ)⁻¹|)
          rwa [Finset.card_univ] at this
      _ ≤ (F.card k : ℝ) * ((theta F k ^ j) ^ 2 * ((B + 1) ^ 2 / F.card k)) := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_left ((sum_sq_row_le h a j z).trans
            (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) hM.le
      _ = _ := by field_simp
  have h3 := (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (by linarith) (pow_nonneg h0 j)) two_ne_zero).1 h2
  rw [FiberFamily.tv]
  linarith

/-! ### Both bounds with the logarithmic rate -/

theorem theta_pow (h : 0 < theta F k) (m : ℕ) :
    theta F k ^ m = Real.exp (-(Contract.rate F k / (F.scale k : ℝ) ^ 2 * m)) := by
  have hL : (F.scale k : ℝ) ≠ 0 := (F.scale_cast_pos k).ne'
  have e : -(Contract.rate F k / (F.scale k : ℝ) ^ 2 * m) = m * Real.log (theta F k) := by
    rw [rate_eq]
    field_simp
  rw [e, Real.exp_nat_mul, Real.exp_log h]

theorem rate_pos (h : 0 < theta F k) (h1 : theta F k < 1) : 0 < Contract.rate F k := by
  rw [rate_eq, neg_mul, ← mul_neg]
  exact mul_pos (pow_pos (F.scale_cast_pos k) 2) (neg_pos.2 (Real.log_neg h h1))

/-- **Exponential bounds at all times.** The initial block of `L²` steps costs the factor
`exp ρ`. -/
theorem worst_bounds (h : 1 < F.card k) (h0 : 0 < theta F k) {B : ℝ}
    (hB : ∀ z w, F.density k (F.scale k ^ 2) z w ≤ B) (m : ℕ) :
    1 / 2 * Real.exp (-(Contract.rate F k / (F.scale k : ℝ) ^ 2 * m)) ≤ F.worstTV k m ∧
      F.worstTV k m ≤ max 1 ((B + 1) / 2) * Real.exp (Contract.rate F k) *
        Real.exp (-(Contract.rate F k / (F.scale k : ℝ) ^ 2 * m)) := by
  have hL : 0 < (F.scale k : ℝ) ^ 2 := pow_pos (F.scale_cast_pos k) 2
  have hL1 : (F.scale k : ℝ) ≠ 0 := (F.scale_cast_pos k).ne'
  have hr := rate_pos h0 (gap h).2.1
  refine ⟨by rw [← theta_pow h0]; exact worst_lower h m, ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total (F.scale k ^ 2) m with hm | hm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : Contract.rate F k + -(Contract.rate F k / (F.scale k : ℝ) ^ 2 *
        ((F.scale k ^ 2 + j : ℕ) : ℝ)) = -(Contract.rate F k / (F.scale k : ℝ) ^ 2 * j) := by
      push_cast
      field_simp
      ring
    rw [e, ← theta_pow h0]
    exact (worst_upper h hB j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg h0.le j))
  · refine (Profile.worstTV_mem_Icc F k m).2.trans ?_
    have h1 : Contract.rate F k / (F.scale k : ℝ) ^ 2 * m ≤ Contract.rate F k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hr.le
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by linarith))

end Walk

end ReflectedFiber.Precision
