import ReflectedFiber.Applications.StripModes.PointEval
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral localization and exclusion of extra slow strip modes (Chapter 53, Sections 2–3)

Implements Sections 2 and 3 of Chapter 53 (`paper/strip.tex` lines 87–106):
- Construction of the orthonormal eigenbasis `stripEigenbasis` of `A_op m n` (and `P_box m n`),
  step eigenvalue bounds `0 ≤ 1 - λ_i / N² ≤ 1`, and spectral expansion of `h N P_box^s`.
- Disjoint spectral intervals `[ν_k - 1/10, ν_k + 1/10]` and energy-norm projection error
  `‖(I - Q_k) u_k‖_+ ≤ 9600 (k + 1)^6 δ`.
- Exclusion of any additional unit vector in the spectral subspace `λ ≤ R = p K² / 2` orthogonal
  to all `Q_k u_k` (`0 ≤ k ≤ K = ⌈log N⌉`).
- Simplicity of each interval `0 ≤ k ≤ J = ⌊K / 10⌋`, unique eigenvalue `λ_k`, normalized
  eigenfunction `φ_k = Q_k u_k / ‖Q_k u_k‖₂` (with positive alignment `⟨u_k, φ_k⟩ > 0`, and
  exact `λ_0 = 0`, `φ_0 = 1`), and lower bound `λ_i ≥ J² / 2` on all remaining eigenvalues.
- Uniform localization `‖φ_k - u_k‖_∞ + |λ_k - ν_k| ≤ C_k δ` for `0 ≤ k ≤ J`, both under explicit
  smallness conditions `StripModeHyp m n` and eventually for `n ≥ N₀` on the paper range
  `1 ≤ m ≤ n^(3/5)`.
-/

namespace ReflectedFiber.Applications.StripModes

open Finset Matrix
open ReflectedFiber.Applications.StripSpeed
open ReflectedFiber.Applications.StripResidual

noncomputable section

/-! ### Orthonormal eigenbasis of `P_box` and `A_op` -/

theorem P_box_isHermitian (m n : ℕ) : (P_box m n).IsHermitian := by
  ext z w
  simp [Matrix.conjTranspose_apply, P_box_symm]

/-- Orthonormal eigenbasis of `A_op m n` with respect to `uinner`, constructed from the
spectral theorem for the symmetric transition matrix `P_box m n`. -/
def stripEigenbasis (m n : ℕ) : Eigenbasis m n where
  ι := Box m n
  e i z := Real.sqrt (h m * N n) * ⇑((P_box_isHermitian m n).eigenvectorBasis i) z
  lam i := (N n) ^ 2 * (1 - (P_box_isHermitian m n).eigenvalues i)
  orthonormal i j := by
    let b := (P_box_isHermitian m n).eigenvectorBasis
    have hpos : 0 < h m * N n := mul_pos (h_pos m) (N_pos n)
    unfold uinner
    have hpull : ∑ z : Box m n,
        (Real.sqrt (h m * N n) * ⇑(b i) z) * (Real.sqrt (h m * N n) * ⇑(b j) z) =
        (h m * N n) * ∑ z : Box m n, ⇑(b i) z * ⇑(b j) z := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have hsq : Real.sqrt (h m * N n) * Real.sqrt (h m * N n) = h m * N n :=
        Real.mul_self_sqrt (le_of_lt hpos)
      linear_combination (⇑(b i) z * ⇑(b j) z) * hsq
    rw [hpull, inv_mul_cancel_left₀ (ne_of_gt hpos)]
    have hinner : ∑ z : Box m n, ⇑(b i) z * ⇑(b j) z = @inner ℝ _ _ (b j) (b i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j i]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  eigen i z := by
    let hP := P_box_isHermitian m n
    have hmul := congr_fun (hP.mulVec_eigenvectorBasis i) z
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
    unfold A_op
    have hsum : ∑ w : Box m n, P_box m n z w * (Real.sqrt (h m * N n) * ⇑(hP.eigenvectorBasis i) w) =
        Real.sqrt (h m * N n) * (hP.eigenvalues i * ⇑(hP.eigenvectorBasis i) z) := by
      calc ∑ w : Box m n, P_box m n z w * (Real.sqrt (h m * N n) * ⇑(hP.eigenvectorBasis i) w)
          = Real.sqrt (h m * N n) * ∑ w : Box m n, P_box m n z w * ⇑(hP.eigenvectorBasis i) w := by
            rw [mul_sum]; refine sum_congr rfl fun w _ => by ring
        _ = Real.sqrt (h m * N n) * (hP.eigenvalues i * ⇑(hP.eigenvectorBasis i) z) := by
            rw [hmul]
    rw [hsum]
    ring
  complete v z := by
    let b := (P_box_isHermitian m n).eigenvectorBasis
    have hpos : 0 < h m * N n := mul_pos (h_pos m) (N_pos n)
    let x : EuclideanSpace ℝ (Box m n) := WithLp.toLp 2 v
    have hrepr := congr_fun (congrArg WithLp.ofLp (b.sum_repr x)) z
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, b.repr_apply_apply] at hrepr
    refine hrepr.symm.trans (sum_congr rfl fun i _ => ?_)
    have hinner : @inner ℝ _ _ (b i) x = ∑ w : Box m n, v w * ⇑(b i) w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, x]
    rw [hinner]
    unfold uinner
    have hsq : Real.sqrt (h m * N n) * Real.sqrt (h m * N n) = h m * N n :=
      Real.mul_self_sqrt (le_of_lt hpos)
    symm
    calc (h m * N n)⁻¹ * (∑ w : Box m n, v w * (Real.sqrt (h m * N n) * ⇑(b i) w)) *
          (Real.sqrt (h m * N n) * ⇑(b i) z)
        = (h m * N n)⁻¹ * (Real.sqrt (h m * N n) * Real.sqrt (h m * N n)) *
          (∑ w : Box m n, v w * ⇑(b i) w) * ⇑(b i) z := by
          have : ∑ w : Box m n, v w * (Real.sqrt (h m * N n) * ⇑(b i) w) =
              Real.sqrt (h m * N n) * ∑ w : Box m n, v w * ⇑(b i) w := by
            rw [mul_sum]; refine sum_congr rfl fun w _ => by ring
          rw [this]; ring
      _ = (∑ w : Box m n, v w * ⇑(b i) w) * ⇑(b i) z := by
          rw [hsq, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

/-- Eigenfunction `e_i` of `stripEigenbasis`, indexed concretely by `Box m n`. -/
def eigE (m n : ℕ) (i : Box m n) : Box m n → ℝ := (stripEigenbasis m n).e i

/-- Eigenvalue `λ_i` of `stripEigenbasis`, indexed concretely by `Box m n`. -/
def eigL (m n : ℕ) (i : Box m n) : ℝ := (stripEigenbasis m n).lam i

theorem eigE_orthonormal (m n : ℕ) (i j : Box m n) :
    uinner (eigE m n i) (eigE m n j) = if i = j then 1 else 0 :=
  (stripEigenbasis m n).orthonormal i j

theorem eigE_eigen (m n : ℕ) (i z : Box m n) :
    A_op m n (eigE m n i) z = eigL m n i * eigE m n i z :=
  (stripEigenbasis m n).eigen i z

theorem eigE_complete (m n : ℕ) (v : Box m n → ℝ) (z : Box m n) :
    v z = ∑ i : Box m n, uinner v (eigE m n i) * eigE m n i z :=
  (stripEigenbasis m n).complete v z

theorem eigL_nonneg (m n : ℕ) (i : Box m n) : 0 ≤ eigL m n i :=
  (stripEigenbasis m n).lam_nonneg i

theorem eigE_uinner_expand (m n : ℕ) (u v : Box m n → ℝ) :
    uinner u v = ∑ i : Box m n, uinner u (eigE m n i) * uinner v (eigE m n i) :=
  (stripEigenbasis m n).uinner_expand u v

theorem eigE_plusNormSq_eq (m n : ℕ) (v : Box m n → ℝ) :
    plusNormSq v = ∑ i : Box m n, (1 + eigL m n i) * (uinner v (eigE m n i)) ^ 2 :=
  (stripEigenbasis m n).plusNormSq_eq v

theorem eigE_dualNorm_sq_eq (m n : ℕ) (r : Box m n → ℝ) :
    (dualNorm r) ^ 2 = ∑ i : Box m n, (1 + eigL m n i)⁻¹ * (uinner r (eigE m n i)) ^ 2 :=
  (stripEigenbasis m n).dualNorm_sq_eq r

theorem uinner_sub_right {m n : ℕ} (u v₁ v₂ : Box m n → ℝ) :
    uinner u (fun z => v₁ z - v₂ z) = uinner u v₁ - uinner u v₂ := by
  rw [uinner_comm, uinner_sub_left, uinner_comm v₁, uinner_comm v₂]

theorem uinner_neg_right {m n : ℕ} (u v : Box m n → ℝ) :
    uinner u (fun z => -v z) = -uinner u v := by
  rw [uinner_comm, uinner_neg_left, uinner_comm]

/-- Bound on `ν_k` from `D ≤ 1/8` and `π² ≤ 10`. -/
theorem nu_le (m k : ℕ) : nu m k ≤ (10 / 8 : ℝ) * (k : ℝ) ^ 2 := by
  have hD : speed m ≤ 1 / 8 := by
    unfold speed
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have h : speed m * Real.pi ^ 2 ≤ 1 / 8 * 10 :=
    mul_le_mul hD hpi (sq_nonneg _) (by norm_num)
  unfold nu
  exact mul_le_mul_of_nonneg_right (h.trans (by norm_num)) (sq_nonneg _)

/-- Bound on `ν_k` from `D ≥ 1/12` and `π² ≥ 9`. -/
theorem le_nu (m k : ℕ) : (3 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ nu m k := by
  have hD : 1 / 12 ≤ speed m := by
    unfold speed
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h : (1 / 12 : ℝ) * 9 ≤ speed m * Real.pi ^ 2 :=
    mul_le_mul hD hpi (by norm_num) (le_trans (by norm_num) hD)
  unfold nu
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h) (sq_nonneg _)

theorem nu_nonneg (m k : ℕ) : 0 ≤ nu m k :=
  le_trans (by positivity) (le_nu m k)

/-- Step eigenvalue `μ_i = 1 - λ_i / N²` of `P_box m n`. -/
def stepEig (m n : ℕ) (i : Box m n) : ℝ :=
  1 - eigL m n i / (N n) ^ 2

theorem P_box_mulVec_eigenbasis (m n : ℕ) (i : Box m n) :
    P_box m n *ᵥ eigE m n i = stepEig m n i • eigE m n i := by
  funext z
  have heig := eigE_eigen m n i z
  unfold A_op at heig
  have hN2 : (N n) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (N_pos n))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, stepEig]
  have h1 : eigE m n i z - ∑ w : Box m n, P_box m n z w * eigE m n i w =
      eigL m n i / (N n) ^ 2 * eigE m n i z := by
    rw [div_mul_eq_mul_div, eq_div_iff hN2]
    linarith
  linarith

theorem P_box_pow_mulVec_eigenbasis (m n s : ℕ) (i : Box m n) :
    (P_box m n ^ s) *ᵥ eigE m n i =
      (stepEig m n i) ^ s • eigE m n i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, P_box_mulVec_eigenbasis, Matrix.mulVec_smul, ih, smul_smul]
    congr 1; ring

/-- `energy v ≤ N² * L2NormSq v` because `P_box` is half-lazy (at most 6 neighbors, each weight `1/12`). -/
theorem energy_le_N_sq_mul_L2NormSq {m n : ℕ} (v : Box m n → ℝ) :
    energy v ≤ (N n) ^ 2 * L2NormSq v := by
  unfold energy L2NormSq uinner
  have hhpos : 0 < h m := h_pos m
  have hNpos : 0 < N n := N_pos n
  have h2sq : ∀ x y : ℝ, (x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by nlinarith [sq_nonneg (x + y)]
  -- In each of the 3 edge families a vertex lies on at most 2 edges, so the family is at most
  -- `4 ∑ v z ^ 2`. The total `12 ∑ v z ^ 2` is compensated by `p = 1/12`.
  have h1 : ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 ≤
      4 * ∑ z : Box m n, v z * v z := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun a _ => ?_
    have hle : ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 ≤
        2 * ∑ j : Fin n, v (a, j.succ) ^ 2 + 2 * ∑ j : Fin n, v (a, j.castSucc) ^ 2 := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j _ => h2sq _ _
    have hs1 : ∑ j : Fin n, v (a, j.succ) ^ 2 ≤ ∑ j : Fin (n + 1), v (a, j) * v (a, j) := by
      rw [Fin.sum_univ_succ]
      simp_rw [← sq]
      linarith [sq_nonneg (v (a, 0))]
    have hs2 : ∑ j : Fin n, v (a, j.castSucc) ^ 2 ≤ ∑ j : Fin (n + 1), v (a, j) * v (a, j) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [← sq]
      linarith [sq_nonneg (v (a, Fin.last n))]
    linarith
  have h2 : ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 ≤
      4 * ∑ z : Box m n, v z * v z := by
    conv_rhs => rw [Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hle : ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 ≤
        2 * ∑ a : Fin m, v (a.succ, j) ^ 2 + 2 * ∑ a : Fin m, v (a.castSucc, j) ^ 2 := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun a _ => h2sq _ _
    have hs1 : ∑ a : Fin m, v (a.succ, j) ^ 2 ≤ ∑ a : Fin (m + 1), v (a, j) * v (a, j) := by
      rw [Fin.sum_univ_succ]
      simp_rw [← sq]
      linarith [sq_nonneg (v (0, j))]
    have hs2 : ∑ a : Fin m, v (a.castSucc, j) ^ 2 ≤ ∑ a : Fin (m + 1), v (a, j) * v (a, j) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [← sq]
      linarith [sq_nonneg (v (Fin.last m, j))]
    linarith
  have h3 : ∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 ≤
      4 * ∑ z : Box m n, v z * v z := by
    have hle : ∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 ≤
        2 * (∑ a : Fin m, ∑ j : Fin n, v (a.succ, j.castSucc) ^ 2) +
        2 * (∑ a : Fin m, ∑ j : Fin n, v (a.castSucc, j.succ) ^ 2) := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j _ => h2sq _ _
    have hs1 : ∑ a : Fin m, ∑ j : Fin n, v (a.succ, j.castSucc) ^ 2 ≤
        ∑ z : Box m n, v z * v z := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      have h0 : 0 ≤ ∑ j : Fin (n + 1), v (0, j) * v (0, j) :=
        sum_nonneg fun j _ => mul_self_nonneg _
      have hsub : ∑ a : Fin m, ∑ j : Fin n, v (a.succ, j.castSucc) ^ 2 ≤
          ∑ a : Fin m, ∑ j : Fin (n + 1), v (a.succ, j) * v (a.succ, j) := by
        refine sum_le_sum fun a _ => ?_
        rw [Fin.sum_univ_castSucc]; simp_rw [← sq]; linarith [sq_nonneg (v (a.succ, Fin.last n))]
      linarith
    have hs2 : ∑ a : Fin m, ∑ j : Fin n, v (a.castSucc, j.succ) ^ 2 ≤
        ∑ z : Box m n, v z * v z := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h0 : 0 ≤ ∑ j : Fin (n + 1), v (Fin.last m, j) * v (Fin.last m, j) :=
        sum_nonneg fun j _ => mul_self_nonneg _
      have hsub : ∑ a : Fin m, ∑ j : Fin n, v (a.castSucc, j.succ) ^ 2 ≤
          ∑ a : Fin m, ∑ j : Fin (n + 1), v (a.castSucc, j) * v (a.castSucc, j) := by
        refine sum_le_sum fun a _ => ?_
        rw [Fin.sum_univ_succ]; simp_rw [← sq]; linarith [sq_nonneg (v (a.castSucc, 0))]
      linarith
    linarith
  have hsum : (∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2) +
      (∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2) +
      (∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2) ≤
      12 * ∑ z : Box m n, v z * v z := by linarith
  have hp : p = 1 / 12 := rfl
  have hc : 0 ≤ p * N n / h m := by rw [hp]; positivity
  calc p * N n / h m * _
      ≤ p * N n / h m * (12 * ∑ z : Box m n, v z * v z) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = (N n) ^ 2 * ((h m * N n)⁻¹ * ∑ z : Box m n, v z * v z) := by
        rw [hp]; field_simp [ne_of_gt hhpos, ne_of_gt hNpos]

theorem stripEigenbasis_lam_le_N_sq (m n : ℕ) (i : Box m n) :
    eigL m n i ≤ (N n) ^ 2 := by
  have h1 : uinner (A_op m n (eigE m n i)) (eigE m n i) = eigL m n i := by
    have : A_op m n (eigE m n i) = fun z => eigL m n i * eigE m n i z := funext (eigE_eigen m n i)
    rw [this, uinner_smul_left, eigE_orthonormal, if_pos rfl, mul_one]
  have h2 : L2NormSq (eigE m n i) = 1 := by
    unfold L2NormSq; rw [eigE_orthonormal, if_pos rfl]
  rw [← h1, uinner_A_op_self]
  simpa [h2] using energy_le_N_sq_mul_L2NormSq (eigE m n i)

theorem stepEig_nonneg (m n : ℕ) (i : Box m n) : 0 ≤ stepEig m n i := by
  unfold stepEig
  have hle := stripEigenbasis_lam_le_N_sq m n i
  have hN2 : 0 < (N n) ^ 2 := pow_pos (N_pos n) 2
  rw [sub_nonneg, div_le_one hN2]
  exact hle

theorem stepEig_le_one (m n : ℕ) (i : Box m n) : stepEig m n i ≤ 1 := by
  unfold stepEig
  have hge := eigL_nonneg m n i
  have hN2 : 0 < (N n) ^ 2 := pow_pos (N_pos n) 2
  linarith [div_nonneg hge (le_of_lt hN2)]

/-- Spectral expansion of the `s`-step transition kernel:
`h N P_box^s(z, w) = ∑_i μ_i^s e_i(z) e_i(w)`. -/
theorem h_mul_N_mul_P_box_pow (m n s : ℕ) (z w : Box m n) :
    h m * N n * (P_box m n ^ s) z w =
      ∑ i : Box m n, (stepEig m n i) ^ s *
        eigE m n i z * eigE m n i w := by
  let δw : Box m n → ℝ := fun u => if u = w then 1 else 0
  have hδ : (P_box m n ^ s *ᵥ δw) z = (P_box m n ^ s) z w := by
    simp [Matrix.mulVec, dotProduct, δw]
  have hu : ∀ i, uinner δw (eigE m n i) = (h m * N n)⁻¹ * eigE m n i w := by
    intro i; unfold uinner δw; simp
  have hcomp : δw = fun u => ∑ i : Box m n, ((h m * N n)⁻¹ * eigE m n i w) * eigE m n i u := by
    funext u
    exact (eigE_complete m n δw u).trans (sum_congr rfl fun i _ => by rw [hu])
  have hmul : (P_box m n ^ s *ᵥ δw) z =
      ∑ i : Box m n, ((h m * N n)⁻¹ * eigE m n i w) *
        ((stepEig m n i) ^ s * eigE m n i z) := by
    conv_lhs => rw [hcomp]
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ u : Box m n, (P_box m n ^ s) z u *
            ∑ i : Box m n, (h m * N n)⁻¹ * eigE m n i w * eigE m n i u
        = ∑ i : Box m n, ((h m * N n)⁻¹ * eigE m n i w) *
            ∑ u : Box m n, (P_box m n ^ s) z u * eigE m n i u := by
          simp_rw [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          refine sum_congr rfl fun u _ => by ring
      _ = ∑ i : Box m n, ((h m * N n)⁻¹ * eigE m n i w) *
            ((stepEig m n i) ^ s * eigE m n i z) := by
          refine sum_congr rfl fun i _ => ?_
          have hp := congr_fun (P_box_pow_mulVec_eigenbasis m n s i) z
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hp
          rw [hp]
  rw [← hδ, hmul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hpos : h m * N n ≠ 0 := ne_of_gt (mul_pos (h_pos m) (N_pos n))
  linear_combination (stepEig m n i ^ s * eigE m n i z * eigE m n i w) * mul_inv_cancel₀ hpos

/-- Squared sum of normalized eigenfunctions at any state is `h N` (`paper/strip.tex`: 110). -/
theorem sum_eigenbasis_sq (m n : ℕ) (z : Box m n) :
    ∑ i : Box m n, (eigE m n i z) ^ 2 = h m * N n := by
  have h0 := h_mul_N_mul_P_box_pow m n 0 z z
  simp only [pow_zero, Matrix.one_apply_eq, mul_one, one_mul] at h0
  rw [h0]
  refine sum_congr rfl fun i _ => by rw [sq]

/-! ### Spectral cutoff parameters and projections (`paper/strip.tex`: 87–94) -/

/-- Mode cutoff `K = ⌈log N⌉`. -/
def K_cut (n : ℕ) : ℕ := Nat.ceil (Real.log (N n))

/-- Retained mode cutoff `J = ⌊K / 10⌋`. -/
def J_cut (n : ℕ) : ℕ := K_cut n / 10

/-- Spectral energy threshold `R = p K² / 2`. -/
def R_cut (n : ℕ) : ℝ := p * ((K_cut n : ℝ)) ^ 2 / 2

/-- Spectral index set for interval `[ν_k - 1/10, ν_k + 1/10]`. -/
def specIdx (m n k : ℕ) : Finset (Box m n) :=
  Finset.univ.filter (fun i => |eigL m n i - nu m k| ≤ 1 / 10)

/-- Spectral projection `Q_k` onto `[ν_k - 1/10, ν_k + 1/10]`. -/
def Q_proj (m n k : ℕ) (v : Box m n → ℝ) (z : Box m n) : ℝ :=
  ∑ i ∈ specIdx m n k, uinner v (eigE m n i) * eigE m n i z

theorem speed_ge_one_twelfth (m : ℕ) : 1 / 12 ≤ speed m := by
  unfold speed
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem speed_le_one_eighth (m : ℕ) : speed m ≤ 1 / 8 := by
  unfold speed
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem nu_gap_ge {m k₁ k₂ : ℕ} (h : k₁ < k₂) : 3 / 4 ≤ nu m k₂ - nu m k₁ := by
  have hD : 1 / 12 ≤ speed m := speed_ge_one_twelfth m
  have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hk : (1 : ℝ) ≤ (k₂ : ℝ) ^ 2 - (k₁ : ℝ) ^ 2 := by
    have hlt : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
    nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
  have hfact : nu m k₂ - nu m k₁ = speed m * Real.pi ^ 2 * ((k₂ : ℝ) ^ 2 - (k₁ : ℝ) ^ 2) := by
    unfold nu; ring
  rw [hfact]
  have hDpi : (3 / 4 : ℝ) ≤ speed m * Real.pi ^ 2 := by nlinarith
  nlinarith

/-- The intervals `[ν_k - 1/10, ν_k + 1/10]` are pairwise disjoint for all `k`. -/
theorem specIdx_disjoint (m n : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (specIdx m n k₁) (specIdx m n k₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hdist : |nu m k₂ - nu m k₁| ≤ 1 / 5 := by
    have htri : |nu m k₂ - nu m k₁| ≤
        |nu m k₂ - eigL m n i| + |eigL m n i - nu m k₁| := by
      simpa [sub_add_sub_cancel] using abs_add_le (nu m k₂ - eigL m n i)
        (eigL m n i - nu m k₁)
    rw [abs_sub_comm (nu m k₂) (eigL m n i)] at htri
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hg := nu_gap_ge (m := m) hlt
    rw [abs_of_pos (by linarith)] at hdist
    linarith
  · have hg := nu_gap_ge (m := m) hgt
    rw [abs_sub_comm, abs_of_pos (by linarith)] at hdist
    linarith

theorem uinner_Q_proj_eigen (m n k : ℕ) (v : Box m n → ℝ) (i : Box m n) :
    uinner (Q_proj m n k v) (eigE m n i) =
      if i ∈ specIdx m n k then uinner v (eigE m n i) else 0 := by
  unfold Q_proj
  have hexp : uinner (fun z => ∑ j ∈ specIdx m n k, uinner v (eigE m n j) * eigE m n j z) (eigE m n i) =
      ∑ j ∈ specIdx m n k, uinner v (eigE m n j) * uinner (eigE m n j) (eigE m n i) := by
    unfold uinner
    calc (h m * N n)⁻¹ * ∑ z : Box m n, (∑ j ∈ specIdx m n k, uinner v (eigE m n j) * eigE m n j z) * eigE m n i z
        = ∑ j ∈ specIdx m n k, uinner v (eigE m n j) * ((h m * N n)⁻¹ * ∑ z : Box m n, eigE m n j z * eigE m n i z) := by
          simp_rw [sum_mul]; rw [sum_comm, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun z _ => by ring
      _ = ∑ j ∈ specIdx m n k, uinner v (eigE m n j) * uinner (eigE m n j) (eigE m n i) := rfl
  rw [hexp]
  simp_rw [eigE_orthonormal]
  by_cases hi : i ∈ specIdx m n k
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hmem; exact absurd hi hmem
  · rw [if_neg hi]
    refine sum_eq_zero fun j hj => ?_
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    simp [hne]

theorem uinner_sub_Q_proj_eigen (m n k : ℕ) (v : Box m n → ℝ) (i : Box m n) :
    uinner (fun z => v z - Q_proj m n k v z) (eigE m n i) =
      if i ∈ specIdx m n k then 0 else uinner v (eigE m n i) := by
  rw [uinner_sub_left, uinner_Q_proj_eigen]
  split_ifs <;> ring

/-- Energy-norm projection error (`paper/strip.tex`: 90–92):
`‖(I - Q_k) u_k‖_+ ≤ (1 + 10 (1 + ν_k)) ‖(A - ν_k) u_k‖_-`. -/
theorem plusNorm_sub_Q_proj_le_dual (m n k : ℕ) :
    plusNorm (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) ≤
      (1 + 10 * (1 + nu m k)) * dualNorm (residual m n k) := by
  have hnu : 0 ≤ nu m k := by exact nu_nonneg m k
  have hC : 0 ≤ 1 + 10 * (1 + nu m k) := by linarith
  have hsq : plusNormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) ≤
      ((1 + 10 * (1 + nu m k)) * dualNorm (residual m n k)) ^ 2 := by
    rw [eigE_plusNormSq_eq, mul_pow, eigE_dualNorm_sq_eq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [uinner_sub_Q_proj_eigen]
    split_ifs with hi
    · simp only [sq, mul_zero]
      have hpos : 0 ≤ (1 + eigL m n i)⁻¹ := inv_nonneg.mpr (by linarith [eigL_nonneg m n i])
      exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hpos (mul_self_nonneg _))
    · simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hres : uinner (residual m n k) (eigE m n i) =
          (eigL m n i - nu m k) * uinner (testFn m n k) (eigE m n i) := by
        have hr : residual m n k = fun z => A_op m n (testFn m n k) z - nu m k * testFn m n k z := rfl
        rw [hr, uinner_sub_left, uinner_A_op_symm, uinner_smul_left]
        have heig : A_op m n (eigE m n i) = fun z => eigL m n i * eigE m n i z := funext (eigE_eigen m n i)
        rw [heig, uinner_smul_right]; ring
      rw [hres, mul_pow]
      have hratio : (1 + eigL m n i) / |eigL m n i - nu m k| ≤ 1 + 10 * (1 + nu m k) := by
        have hpos : 0 < |eigL m n i - nu m k| := lt_trans (by norm_num) hi
        have h1 : 1 + eigL m n i ≤ (1 + nu m k) + |eigL m n i - nu m k| := by
          have := le_abs_self (eigL m n i - nu m k); linarith
        rw [div_le_iff₀ hpos]
        have h10 : 1 + nu m k ≤ 10 * (1 + nu m k) * |eigL m n i - nu m k| := by nlinarith
        linarith
      have hpos1 : 0 < 1 + eigL m n i := by linarith [eigL_nonneg m n i]
      have hsq_rat : (1 + eigL m n i) ^ 2 ≤
          (1 + 10 * (1 + nu m k)) ^ 2 * (eigL m n i - nu m k) ^ 2 := by
        have hpos : 0 < |eigL m n i - nu m k| := lt_trans (by norm_num) hi
        have hmul : 1 + eigL m n i ≤ (1 + 10 * (1 + nu m k)) * |eigL m n i - nu m k| :=
          (div_le_iff₀ hpos).mp hratio
        have := pow_le_pow_left₀ (le_of_lt hpos1) hmul 2
        simpa [mul_pow, sq_abs] using this
      have hdiv : 1 + eigL m n i ≤
          (1 + 10 * (1 + nu m k)) ^ 2 * ((1 + eigL m n i)⁻¹ * (eigL m n i - nu m k) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hsq_rat (inv_nonneg.mpr (le_of_lt hpos1))
        have hl : (1 + eigL m n i)⁻¹ * (1 + eigL m n i) ^ 2 = 1 + eigL m n i := by
          field_simp [ne_of_gt hpos1]
        rw [hl] at h1
        linarith
      have hu2 : 0 ≤ (uinner (testFn m n k) (eigE m n i)) ^ 2 := sq_nonneg _
      nlinarith
  rw [plusNorm, Real.sqrt_le_left (mul_nonneg hC (dualNorm_nonneg _))]
  exact hsq

/-- Explicit polynomial projection error bound for all `m ≤ n` and `k : ℕ`:
`‖(I - Q_k) u_k‖_+ ≤ 9600 (k + 1)^6 δ`. -/
theorem plusNorm_sub_Q_proj_le {m n : ℕ} (hmn : m ≤ n) (k : ℕ) :
    plusNorm (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) ≤
      9600 * ((k : ℝ) + 1) ^ 6 * delta m n := by
  have h1 := plusNorm_sub_Q_proj_le_dual m n k
  have h2 := dualNorm_residual_le hmn k
  have hfac : 1 + 10 * (1 + nu m k) ≤ 24 * ((k : ℝ) + 1) ^ 2 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [nu_le m k]
  have hnu : 0 ≤ nu m k := by exact nu_nonneg m k
  calc plusNorm (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z)
      ≤ (1 + 10 * (1 + nu m k)) * dualNorm (residual m n k) := h1
    _ ≤ (24 * ((k : ℝ) + 1) ^ 2) * (polyConst k * delta m n) :=
        mul_le_mul hfac h2 (dualNorm_nonneg _) (by positivity)
    _ = 9600 * ((k : ℝ) + 1) ^ 6 * delta m n := by unfold polyConst; ring

/-! ### Exclusion of additional directions below `R` (`paper/strip.tex`: 96–103) -/

/-- No unit vector in the spectral subspace `λ ≤ R` is orthogonal to all `Q_k u_k` (`0 ≤ k ≤ K`). -/
theorem no_ortho_unit_below_R {m n : ℕ} (hmn : m ≤ n)
    (hK1 : 1 ≤ K_cut n) (hKN : K_cut n < n + 1)
    (hηK : eta m n * (K_cut n : ℝ) ≤ 1)
    (hsmall : ((K_cut n : ℝ) + 1) *
      ((K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 < 7 / 8)
    (v : Box m n → ℝ) (hv_unit : L2NormSq v = 1)
    (hv_spec : ∀ i : Box m n, R_cut n < eigL m n i →
      uinner v (eigE m n i) = 0)
    (hv_ortho : ∀ k ≤ K_cut n, uinner v (Q_proj m n k (testFn m n k)) = 0) : False := by
  have hKpos : (0 : ℝ) < (K_cut n : ℝ) := by exact_mod_cast hK1
  -- 1. Energy bound: `energy v ≤ R_cut n`
  have hv_energy : energy v ≤ R_cut n := by
    have h1 : plusNormSq v = L2NormSq v + energy v := rfl
    have h2 : energy v = ∑ i : Box m n, eigL m n i * (uinner v (eigE m n i)) ^ 2 := by
      have hp := eigE_plusNormSq_eq m n v
      have hl : L2NormSq v = ∑ i : Box m n, (uinner v (eigE m n i)) ^ 2 := by
        unfold L2NormSq; rw [eigE_uinner_expand]; refine sum_congr rfl fun i _ => by rw [sq]
      rw [h1, hl] at hp
      have hadd : ∑ i : Box m n, (1 + eigL m n i) * (uinner v (eigE m n i)) ^ 2 =
          (∑ i : Box m n, (uinner v (eigE m n i)) ^ 2) + ∑ i : Box m n, eigL m n i * (uinner v (eigE m n i)) ^ 2 := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => by ring
      linarith
    rw [h2]
    calc ∑ i : Box m n, eigL m n i * (uinner v (eigE m n i)) ^ 2
        ≤ ∑ i : Box m n, R_cut n * (uinner v (eigE m n i)) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          by_cases hR : R_cut n < eigL m n i
          · rw [hv_spec i hR]; simp
          · exact mul_le_mul_of_nonneg_right (not_lt.mp hR) (sq_nonneg _)
      _ = R_cut n * ∑ i : Box m n, (uinner v (eigE m n i)) ^ 2 := by rw [← mul_sum]
      _ = R_cut n := by
          have hl : ∑ i : Box m n, (uinner v (eigE m n i)) ^ 2 = L2NormSq v := by
            unfold L2NormSq; rw [eigE_uinner_expand]; refine sum_congr rfl fun i _ => by rw [sq]
          rw [hl, hv_unit, mul_one]
  -- 2. Split product cosine expansion into inside `S_K = {(0, l) | l ≤ K}` and outside
  let S_K : Finset (Box m n) :=
    Finset.univ.filter (fun il => il.1.val = 0 ∧ il.2.val ≤ K_cut n)
  have hsplit : (∑ il ∈ S_K, (uinner v (prodCos m n il)) ^ 2) +
      (∑ il ∈ S_Kᶜ, (uinner v (prodCos m n il)) ^ 2) = 1 := by
    rw [Finset.sum_add_sum_compl, sum_prodCos_sq_eq_L2NormSq, hv_unit]
  -- 3. Outside bound: `∑_{il ∉ S_K} ⟨v, ψ_{il}⟩² ≤ 1/8`
  have hout : ∑ il ∈ S_Kᶜ, (uinner v (prodCos m n il)) ^ 2 ≤ 1 / 8 := by
    have h4pK2_pos : 0 < 4 * p * ((K_cut n : ℝ)) ^ 2 := by unfold p; positivity
    have hlam_ge : ∀ il ∈ S_Kᶜ, 4 * p * ((K_cut n : ℝ)) ^ 2 ≤ p * lamB m n il := by
      intro il hil
      simp only [S_K, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and_or, not_le] at hil
      have hp_pos : (0 : ℝ) < p := by unfold p; norm_num
      have hge := lamB_ge m n il
      rcases hil with hi | hl
      · have hi1 : (1 : ℝ) ≤ (il.1.val : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi)
        have hK_le : (K_cut n : ℝ) ≤ (il.1.val : ℝ) / eta m n := by
          rw [le_div_iff₀ (eta_pos m n)]
          linarith
        have hsq : ((K_cut n : ℝ)) ^ 2 ≤ ((il.1.val : ℝ) / eta m n) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hKpos) hK_le 2
        nlinarith [sq_nonneg (il.2.val : ℝ)]
      · have hl_ge : (K_cut n : ℝ) ≤ (il.2.val : ℝ) := by exact_mod_cast le_of_lt hl
        have hsq : ((K_cut n : ℝ)) ^ 2 ≤ (il.2.val : ℝ) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hKpos) hl_ge 2
        nlinarith [sq_nonneg ((il.1.val : ℝ) / eta m n)]
    have hmul : 4 * p * ((K_cut n : ℝ)) ^ 2 * ∑ il ∈ S_Kᶜ, (uinner v (prodCos m n il)) ^ 2 ≤
        R_cut n := by
      calc 4 * p * ((K_cut n : ℝ)) ^ 2 * ∑ il ∈ S_Kᶜ, (uinner v (prodCos m n il)) ^ 2
          = ∑ il ∈ S_Kᶜ, (4 * p * ((K_cut n : ℝ)) ^ 2) * (uinner v (prodCos m n il)) ^ 2 := by
            rw [mul_sum]
        _ ≤ ∑ il ∈ S_Kᶜ, (p * lamB m n il) * (uinner v (prodCos m n il)) ^ 2 :=
            sum_le_sum fun il hil => mul_le_mul_of_nonneg_right (hlam_ge il hil) (sq_nonneg _)
        _ ≤ ∑ il : Box m n, (p * lamB m n il) * (uinner v (prodCos m n il)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun il => by
              have := lamB_nonneg m n il; unfold p; positivity
        _ = p * energyB v := by
            rw [energyB_eq_sum, mul_sum]; refine sum_congr rfl fun il _ => by ring
        _ ≤ energy v := p_mul_energyB_le_energy v
        _ ≤ R_cut n := hv_energy
    have hR : R_cut n = (4 * p * ((K_cut n : ℝ)) ^ 2) * (1 / 8) := by unfold R_cut; ring
    rw [hR] at hmul
    exact le_of_mul_le_mul_left hmul h4pK2_pos
  -- 4. Inside bound: `∑_{il ∈ S_K} ⟨v, ψ_{il}⟩² < 7/8`
  have hin : ∑ il ∈ S_K, (uinner v (prodCos m n il)) ^ 2 < 7 / 8 := by
    have hv_L2 : L2Norm v = 1 := by unfold L2Norm; rw [hv_unit, Real.sqrt_one]
    have hterm : ∀ il ∈ S_K, |uinner v (prodCos m n il)| ≤
        (K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n := by
      intro il hil
      simp only [S_K, Finset.mem_filter, Finset.mem_univ, true_and] at hil
      have hi0 : il.1 = 0 := Fin.ext hil.1
      have hil_eq : il = (0, il.2) := Prod.ext hi0 rfl
      rw [hil_eq]
      have hdecomp : uinner v (prodCos m n (0, il.2)) =
          uinner v (fun z => prodCos m n (0, il.2) z - testFn m n il.2.val z) +
          uinner v (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z) := by
        have h0 := hv_ortho il.2.val hil.2
        have h1 : uinner v (fun z => prodCos m n (0, il.2) z - testFn m n il.2.val z) =
            uinner v (prodCos m n (0, il.2)) - uinner v (testFn m n il.2.val) := uinner_sub_right _ _ _
        have h2 : uinner v (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z) =
            uinner v (testFn m n il.2.val) - uinner v (Q_proj m n il.2.val (testFn m n il.2.val)) :=
          uinner_sub_right _ _ _
        linarith
      rw [hdecomp]
      have h1 : |uinner v (fun z => prodCos m n (0, il.2) z - testFn m n il.2.val z)| ≤
          (il.2.val : ℝ) * Real.pi * eta m n := by
        have hneg : (fun z => prodCos m n (0, il.2) z - testFn m n il.2.val z) =
            fun z => -(testFn m n il.2.val z - prodCos m n (0, il.2) z) := by funext z; ring
        rw [hneg, uinner_neg_right, abs_neg]
        have hcs := abs_uinner_le_L2 v (fun z => testFn m n il.2.val z - prodCos m n (0, il.2) z)
        rw [hv_L2, one_mul] at hcs
        exact hcs.trans (L2Norm_testFn_sub_prodCos_le m n il.2)
      have h2 : |uinner v (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z)| ≤
          9600 * ((il.2.val : ℝ) + 1) ^ 6 * delta m n := by
        have hcs := abs_uinner_le_L2 v
          (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z)
        rw [hv_L2, one_mul] at hcs
        have hle_plus : L2Norm (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z) ≤
            plusNorm (fun z => testFn m n il.2.val z - Q_proj m n il.2.val (testFn m n il.2.val) z) :=
          Real.sqrt_le_sqrt (L2NormSq_le_plusNormSq _)
        exact (hcs.trans hle_plus).trans (plusNorm_sub_Q_proj_le hmn il.2.val)
      have hlK : (il.2.val : ℝ) ≤ (K_cut n : ℝ) := by exact_mod_cast hil.2
      have h1' : (il.2.val : ℝ) * Real.pi * eta m n ≤ (K_cut n : ℝ) * Real.pi * eta m n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlK (le_of_lt Real.pi_pos)) (le_of_lt (eta_pos m n))
      have h2' : 9600 * ((il.2.val : ℝ) + 1) ^ 6 * delta m n ≤
          9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n := by
        have hpow : ((il.2.val : ℝ) + 1) ^ 6 ≤ ((K_cut n : ℝ) + 1) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        have := delta_pos m n; nlinarith
      exact (abs_add_le _ _).trans (add_le_add (h1.trans h1') (h2.trans h2'))
    have hcard : (S_K.card : ℝ) ≤ (K_cut n : ℝ) + 1 := by
      have hsub : S_K ⊆ (Finset.range (K_cut n + 1)).image
          (fun l => (0, ⟨min l n, by omega⟩)) := by
        intro il hil
        simp only [S_K, Finset.mem_filter, Finset.mem_univ, true_and] at hil
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨il.2.val, by omega, ?_⟩
        ext
        · exact hil.1.symm
        · simp; omega
      have hle : S_K.card ≤ K_cut n + 1 :=
        (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      exact_mod_cast hle
    calc ∑ il ∈ S_K, (uinner v (prodCos m n il)) ^ 2
        ≤ ∑ _il ∈ S_K, ((K_cut n : ℝ) * Real.pi * eta m n +
            9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 := by
          refine sum_le_sum fun il hil => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hterm il hil) 2
      _ = (S_K.card : ℝ) * ((K_cut n : ℝ) * Real.pi * eta m n +
            9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ ((K_cut n : ℝ) + 1) * ((K_cut n : ℝ) * Real.pi * eta m n +
            9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ < 7 / 8 := hsmall
  linarith

/-! ### Bundle of quantitative smallness hypotheses for Chapter 53 -/

/-- Explicit smallness hypotheses under which all of Chapter 53's spectral localization and
exclusion results hold simultaneously for `0 ≤ k ≤ J_cut n`. -/
structure StripModeHyp (m n : ℕ) : Prop where
  hn : 1 ≤ n
  hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)
  hK10 : 10 ≤ K_cut n
  hKN : K_cut n < n + 1
  hηK : eta m n * (K_cut n : ℝ) ≤ 1
  hsmall_excl : ((K_cut n : ℝ) + 1) *
    ((K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 < 7 / 8
  hsmall_norm : (4 * ((J_cut n : ℝ) + 1) ^ 2 * (eta m n) ^ 2 +
    (9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2) ≤ 1 / 2
  hsmall_R : R_cut n ≤ (N n) ^ 2 / 2

theorem StripModeHyp.hmn {m n : ℕ} (H : StripModeHyp m n) : m ≤ n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast H.hn
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  exact_mod_cast H.hm.trans hpow

theorem nu_add_le_R_cut (m n : ℕ) (hK2 : 2 ≤ K_cut n) {k : ℕ} (hk : k ≤ J_cut n) :
    nu m k + 1 / 10 ≤ R_cut n := by
  unfold R_cut p
  have hnu := nu_le m k
  have hkJ : (k : ℝ) ≤ (K_cut n : ℝ) / 10 := by
    have h1 : k * 10 ≤ K_cut n := by
      have : J_cut n * 10 ≤ K_cut n := Nat.div_mul_le_self (K_cut n) 10
      omega
    have h2 : (k : ℝ) * 10 ≤ (K_cut n : ℝ) := by exact_mod_cast h1
    linarith
  have hk2 : (k : ℝ) ^ 2 ≤ ((K_cut n : ℝ)) ^ 2 / 100 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg k) hkJ 2
    linarith
  have hK : (2 : ℝ) ≤ (K_cut n : ℝ) := by exact_mod_cast hK2
  nlinarith

/-- Norm of `Q_k u_k` is close to `1` for `0 ≤ k ≤ J_cut n`. -/
theorem abs_L2NormSq_Q_proj_sub_one_le {m n : ℕ} (H : StripModeHyp m n)
    {k : ℕ} (hk : k ≤ J_cut n) :
    |L2NormSq (Q_proj m n k (testFn m n k)) - 1| ≤
      4 * ((k : ℝ) + 1) ^ 2 * (eta m n) ^ 2 +
      (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 := by
  have hkN : k < n + 1 := by
    have h1 : J_cut n ≤ K_cut n := Nat.div_le_self _ _
    have h2 := H.hKN
    omega
  -- `L2NormSq u_k = L2NormSq (Q_k u_k) + L2NormSq ((I - Q_k) u_k)`
  have hpyth : L2NormSq (testFn m n k) =
      L2NormSq (Q_proj m n k (testFn m n k)) +
      L2NormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) := by
    unfold L2NormSq
    rw [eigE_uinner_expand, eigE_uinner_expand, eigE_uinner_expand, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [uinner_Q_proj_eigen, uinner_sub_Q_proj_eigen]
    split_ifs <;> ring
  have hgram := abs_uinner_testFn_sub_delta_le m n hkN hkN
  simp only [↓reduceIte] at hgram
  have hgram' : |L2NormSq (testFn m n k) - 1| ≤ 4 * ((k : ℝ) + 1) ^ 2 * (eta m n) ^ 2 := by
    have hpi : Real.pi ^ 2 ≤ 10 := by
      have : Real.pi < 3.15 := Real.pi_lt_d2; nlinarith [Real.pi_pos]
    have h1 : (((k : ℝ) + (k : ℝ)) * Real.pi) ^ 2 / 16 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      have : (((k : ℝ) + (k : ℝ)) * Real.pi) ^ 2 / 16 = (k : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by ring
      rw [this]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact hgram.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  have herr : L2NormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) ≤
      (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 := by
    have h1 := L2NormSq_le_plusNormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z)
    have h2 := plusNorm_sub_Q_proj_le H.hmn k
    have h3 : plusNormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) ≤
        (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 := by
      rw [← Real.sq_sqrt (plusNormSq_nonneg _)]
      exact pow_le_pow_left₀ (plusNorm_nonneg _) h2 2
    linarith
  have herr0 : 0 ≤ L2NormSq (fun z => testFn m n k z - Q_proj m n k (testFn m n k) z) :=
    L2NormSq_nonneg _
  rw [abs_le] at hgram' ⊢
  constructor <;> linarith

theorem L2Norm_Q_proj_ge_half {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    1 / 2 ≤ L2Norm (Q_proj m n k (testFn m n k)) := by
  have h1 := abs_L2NormSq_Q_proj_sub_one_le H hk
  have hkJ : (k : ℝ) ≤ (J_cut n : ℝ) := by exact_mod_cast hk
  have hmono : 4 * ((k : ℝ) + 1) ^ 2 * (eta m n) ^ 2 +
      (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤ 1 / 2 := by
    have h2 : ((k : ℝ) + 1) ^ 2 ≤ ((J_cut n : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6 : ((k : ℝ) + 1) ^ 6 ≤ ((J_cut n : ℝ) + 1) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h6sq : (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤
        (9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 :=
      pow_le_pow_left₀ (by have := delta_pos m n; positivity)
        (by have := delta_pos m n; nlinarith) 2
    linarith [H.hsmall_norm, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg (eta m n))]
  have hge : 1 / 2 ≤ L2NormSq (Q_proj m n k (testFn m n k)) := by
    rw [abs_le] at h1; linarith
  unfold L2Norm
  rw [Real.le_sqrt (by norm_num) (L2NormSq_nonneg _)]
  linarith

/-- Simplicity of each spectral interval `[ν_k - 1/10, ν_k + 1/10]` for `0 ≤ k ≤ J_cut n`:
`(specIdx m n k).card = 1`. -/
theorem specIdx_card_eq_one {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    (specIdx m n k).card = 1 := by
  -- First, nonempty because `L2Norm (Q_k u_k) ≥ 1/2 > 0`
  have hne : (specIdx m n k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : Q_proj m n k (testFn m n k) = 0 := by
      funext z; unfold Q_proj; rw [hemp, sum_empty]; rfl
    have hge := L2Norm_Q_proj_ge_half H hk
    rw [hzero] at hge
    simp [L2Norm, L2NormSq, uinner] at hge
    linarith
  -- Second, card ≤ 1 by `no_ortho_unit_below_R`
  have hle1 : (specIdx m n k).card ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp hgt
    let c₁ := uinner (testFn m n k) (eigE m n i₁)
    let c₂ := uinner (testFn m n k) (eigE m n i₂)
    -- Construct a unit combination `α e_{i₁} + β e_{i₂}` orthogonal to `Q_k u_k`
    let α : ℝ := if c₁ = 0 ∧ c₂ = 0 then 1 else c₂ / Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
    let β : ℝ := if c₁ = 0 ∧ c₂ = 0 then 0 else -c₁ / Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β]
      split_ifs with h0
      · norm_num
      · have hpos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
          rcases not_and_or.mp h0 with h1 | h2
          · linarith [sq_pos_of_ne_zero h1, sq_nonneg c₂]
          · linarith [sq_pos_of_ne_zero h2, sq_nonneg c₁]
        have hne_s : Real.sqrt (c₁ ^ 2 + c₂ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hpos), ← add_div]
        have : c₂ ^ 2 + (-c₁) ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by ring
        rw [this, div_self (ne_of_gt hpos)]
    have horth_k : α * c₁ + β * c₂ = 0 := by
      dsimp only [α, β]
      split_ifs with h0
      · rw [h0.1, h0.2]; ring
      · ring
    let v : Box m n → ℝ := fun z => α * eigE m n i₁ z + β * eigE m n i₂ z
    have hv_inner : ∀ i : Box m n, uinner v (eigE m n i) =
        (if i = i₁ then α else 0) + (if i = i₂ then β else 0) := by
      intro i
      have : uinner v (eigE m n i) = α * uinner (eigE m n i₁) (eigE m n i) + β * uinner (eigE m n i₂) (eigE m n i) := by
        show uinner (fun z => α * eigE m n i₁ z + β * eigE m n i₂ z) (eigE m n i) = _
        rw [uinner_add_left, uinner_smul_left, uinner_smul_left]
      rw [this, eigE_orthonormal, eigE_orthonormal]
      simp only [eq_comm (a := i₁), eq_comm (a := i₂), mul_ite, mul_one, mul_zero]
    have hv_unit : L2NormSq v = 1 := by
      unfold L2NormSq
      rw [eigE_uinner_expand]
      simp_rw [hv_inner]
      have hsum : ∑ i : Box m n,
          ((if i = i₁ then α else 0) + (if i = i₂ then β else 0)) *
          ((if i = i₁ then α else 0) + (if i = i₂ then β else 0)) = α ^ 2 + β ^ 2 := by
        rw [Finset.sum_eq_add i₁ i₂ hine]
        · simp [hine, hine.symm, sq]
        · intro i _ h1; simp [h1.1, h1.2]
        · intro h; exact absurd (mem_univ _) h
        · intro h; exact absurd (mem_univ _) h
      rw [hsum, hαβ]
    have hv_spec : ∀ i : Box m n, R_cut n < eigL m n i → uinner v (eigE m n i) = 0 := by
      intro i hR
      rw [hv_inner]
      have hnuR := nu_add_le_R_cut m n (by have := H.hK10; omega) hk
      have h1 : i ≠ i₁ := by
        rintro rfl
        simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
        rw [abs_le] at hi₁; linarith
      have h2 : i ≠ i₂ := by
        rintro rfl
        simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
        rw [abs_le] at hi₂; linarith
      simp [h1, h2]
    have hv_ortho : ∀ l ≤ K_cut n, uinner v (Q_proj m n l (testFn m n l)) = 0 := by
      intro l _
      rw [eigE_uinner_expand]
      simp_rw [hv_inner, uinner_Q_proj_eigen]
      rw [Finset.sum_eq_add i₁ i₂ hine]
      · simp only [↓reduceIte, hine, hine.symm, add_zero, zero_add]
        by_cases hlk : l = k
        · subst hlk; simp only [hi₁, hi₂, ↓reduceIte]; exact horth_k
        · have hdisj := specIdx_disjoint m n hlk
          have hni₁ : i₁ ∉ specIdx m n l := fun h => Finset.disjoint_left.mp hdisj h hi₁
          have hni₂ : i₂ ∉ specIdx m n l := fun h => Finset.disjoint_left.mp hdisj h hi₂
          simp [hni₁, hni₂]
      · intro i _ h1; simp [h1.1, h1.2]
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    exact no_ortho_unit_below_R H.hmn (by have := H.hK10; omega) H.hKN H.hηK H.hsmall_excl
      v hv_unit hv_spec hv_ortho
  exact le_antisymm hle1 (Finset.one_le_card.mpr hne)

/-- Unique spectral index `i_k` in `specIdx m n k` for `0 ≤ k ≤ J_cut n`. -/
def modeIdx {m n : ℕ} (H : StripModeHyp m n) (k : ℕ) (hk : k ≤ J_cut n) : Box m n :=
  (Finset.card_eq_one.mp (specIdx_card_eq_one H hk)).choose

theorem specIdx_eq_singleton {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    specIdx m n k = {modeIdx H k hk} :=
  (Finset.card_eq_one.mp (specIdx_card_eq_one H hk)).choose_spec

/-- Simple eigenvalue `λ_k` in `[ν_k - 1/10, ν_k + 1/10]` for `0 ≤ k ≤ J_cut n`. -/
def modeLam {m n : ℕ} (H : StripModeHyp m n) (k : ℕ) (hk : k ≤ J_cut n) : ℝ :=
  eigL m n (modeIdx H k hk)

/-- Normalized eigenfunction `φ_k = Q_k u_k / ‖Q_k u_k‖₂` with positive alignment `⟨u_k, φ_k⟩ > 0`. -/
def modePhi {m n : ℕ} (_H : StripModeHyp m n) (k : ℕ) (_hk : k ≤ J_cut n) (z : Box m n) : ℝ :=
  (L2Norm (Q_proj m n k (testFn m n k)))⁻¹ * Q_proj m n k (testFn m n k) z

theorem modeIdx_injective {m n : ℕ} (H : StripModeHyp m n)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ J_cut n) (hk₂ : k₂ ≤ J_cut n)
    (heq : modeIdx H k₁ hk₁ = modeIdx H k₂ hk₂) : k₁ = k₂ := by
  by_contra hne
  have hdisj := specIdx_disjoint m n hne
  rw [specIdx_eq_singleton H hk₁, specIdx_eq_singleton H hk₂, heq] at hdisj
  exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

theorem modePhi_L2NormSq {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    L2NormSq (modePhi H k hk) = 1 := by
  have hpos : 0 < L2Norm (Q_proj m n k (testFn m n k)) :=
    lt_of_lt_of_le (by norm_num) (L2Norm_Q_proj_ge_half H hk)
  have hsq : L2NormSq (Q_proj m n k (testFn m n k)) = (L2Norm (Q_proj m n k (testFn m n k))) ^ 2 :=
    (Real.sq_sqrt (L2NormSq_nonneg _)).symm
  have hphi : modePhi H k hk = fun z =>
      (L2Norm (Q_proj m n k (testFn m n k)))⁻¹ * Q_proj m n k (testFn m n k) z := rfl
  rw [hphi, L2NormSq, uinner_smul_left, uinner_smul_right]
  change _ * (_ * L2NormSq (Q_proj m n k (testFn m n k))) = 1
  rw [hsq]
  field_simp

theorem modePhi_L2Norm {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    L2Norm (modePhi H k hk) = 1 := by
  rw [L2Norm, modePhi_L2NormSq, Real.sqrt_one]

theorem modePhi_uinner_testFn {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    uinner (testFn m n k) (modePhi H k hk) = L2Norm (Q_proj m n k (testFn m n k)) := by
  have hpos : 0 < L2Norm (Q_proj m n k (testFn m n k)) :=
    lt_of_lt_of_le (by norm_num) (L2Norm_Q_proj_ge_half H hk)
  have hQ : uinner (testFn m n k) (Q_proj m n k (testFn m n k)) =
      L2NormSq (Q_proj m n k (testFn m n k)) := by
    unfold L2NormSq
    rw [eigE_uinner_expand, eigE_uinner_expand]
    refine sum_congr rfl fun i _ => ?_
    rw [uinner_Q_proj_eigen]
    split_ifs <;> ring
  unfold modePhi
  rw [uinner_smul_right, hQ]
  have hsq : L2NormSq (Q_proj m n k (testFn m n k)) = (L2Norm (Q_proj m n k (testFn m n k))) ^ 2 :=
    (Real.sq_sqrt (L2NormSq_nonneg _)).symm
  rw [hsq, sq, inv_mul_cancel_left₀ (ne_of_gt hpos)]

theorem modePhi_eigen {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) (z : Box m n) :
    A_op m n (modePhi H k hk) z = modeLam H k hk * modePhi H k hk z := by
  have hQ : Q_proj m n k (testFn m n k) =
      fun w => uinner (testFn m n k) (eigE m n (modeIdx H k hk)) * eigE m n (modeIdx H k hk) w := by
    funext w; unfold Q_proj; rw [specIdx_eq_singleton H hk, Finset.sum_singleton]
  have hphi : modePhi H k hk =
      fun w => ((L2Norm (Q_proj m n k (testFn m n k)))⁻¹ * uinner (testFn m n k) (eigE m n (modeIdx H k hk))) *
        eigE m n (modeIdx H k hk) w := by
    funext w; unfold modePhi; rw [hQ]; ring
  rw [hphi]
  unfold A_op
  beta_reduce
  have hmul := eigE_eigen m n (modeIdx H k hk) z
  unfold A_op at hmul
  have hsum : ∑ w : Box m n, P_box m n z w *
      ((L2Norm (Q_proj m n k (testFn m n k)))⁻¹ * uinner (testFn m n k) (eigE m n (modeIdx H k hk)) *
        eigE m n (modeIdx H k hk) w) =
      ((L2Norm (Q_proj m n k (testFn m n k)))⁻¹ * uinner (testFn m n k) (eigE m n (modeIdx H k hk))) *
      ∑ w : Box m n, P_box m n z w * eigE m n (modeIdx H k hk) w := by
    rw [mul_sum]; refine sum_congr rfl fun w _ => by ring
  rw [hsum]
  unfold modeLam
  linear_combination ((L2Norm (Q_proj m n k (testFn m n k)))⁻¹ *
    uinner (testFn m n k) (eigE m n (modeIdx H k hk))) * hmul

theorem modePhi_outer_eq {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) (z w : Box m n) :
    modePhi H k hk z * modePhi H k hk w =
      eigE m n (modeIdx H k hk) z * eigE m n (modeIdx H k hk) w := by
  have hQ : Q_proj m n k (testFn m n k) =
      fun u => uinner (testFn m n k) (eigE m n (modeIdx H k hk)) * eigE m n (modeIdx H k hk) u := by
    funext u; unfold Q_proj; rw [specIdx_eq_singleton H hk, Finset.sum_singleton]
  have hL2 : L2Norm (Q_proj m n k (testFn m n k)) = |uinner (testFn m n k) (eigE m n (modeIdx H k hk))| := by
    unfold L2Norm L2NormSq
    rw [hQ, uinner_smul_left, uinner_smul_right, eigE_orthonormal, if_pos rfl, mul_one, ← sq,
      Real.sqrt_sq_eq_abs]
  have hne : uinner (testFn m n k) (eigE m n (modeIdx H k hk)) ≠ 0 := by
    have hge := L2Norm_Q_proj_ge_half H hk
    rw [hL2] at hge
    intro h0; rw [h0, abs_zero] at hge; linarith
  unfold modePhi
  rw [hL2, hQ]
  have hc2 : (|uinner (testFn m n k) (eigE m n (modeIdx H k hk))|⁻¹ *
      uinner (testFn m n k) (eigE m n (modeIdx H k hk))) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hne)]
  calc (|uinner (testFn m n k) (eigE m n (modeIdx H k hk))|⁻¹ *
        (uinner (testFn m n k) (eigE m n (modeIdx H k hk)) * eigE m n (modeIdx H k hk) z)) *
       (|uinner (testFn m n k) (eigE m n (modeIdx H k hk))|⁻¹ *
        (uinner (testFn m n k) (eigE m n (modeIdx H k hk)) * eigE m n (modeIdx H k hk) w))
      = (|uinner (testFn m n k) (eigE m n (modeIdx H k hk))|⁻¹ *
          uinner (testFn m n k) (eigE m n (modeIdx H k hk))) ^ 2 *
        (eigE m n (modeIdx H k hk) z * eigE m n (modeIdx H k hk) w) := by ring
    _ = eigE m n (modeIdx H k hk) z * eigE m n (modeIdx H k hk) w := by rw [hc2, one_mul]

/-- Mode `0` is exact: `λ_0 = 0` and `φ_0 ≡ 1`. -/
theorem modeLam_zero {m n : ℕ} (H : StripModeHyp m n) :
    modeLam H 0 (Nat.zero_le _) = 0 := by
  have hres : residual m n 0 = 0 := by
    funext z
    unfold StripResidual.residual nu testFn modeFn
    simp only [Nat.cast_zero, sq, mul_zero, zero_mul, ↓reduceIte, sub_zero]
    rw [A_op_eq_sum_diff]
    simp
  have hinner : modeLam H 0 (Nat.zero_le _) * uinner (testFn m n 0) (modePhi H 0 (Nat.zero_le _)) = 0 := by
    have h1 : uinner (residual m n 0) (modePhi H 0 (Nat.zero_le _)) = 0 := by
      rw [hres]; simp [uinner]
    have h2 : uinner (residual m n 0) (modePhi H 0 (Nat.zero_le _)) =
        modeLam H 0 (Nat.zero_le _) * uinner (testFn m n 0) (modePhi H 0 (Nat.zero_le _)) := by
      have : residual m n 0 = A_op m n (testFn m n 0) := by
        funext z; unfold StripResidual.residual nu; simp
      rw [this, uinner_A_op_symm]
      have he : A_op m n (modePhi H 0 (Nat.zero_le _)) =
          fun z => modeLam H 0 (Nat.zero_le _) * modePhi H 0 (Nat.zero_le _) z :=
        funext (modePhi_eigen H (Nat.zero_le _))
      rw [he, uinner_smul_right]
    linarith
  have hpos : uinner (testFn m n 0) (modePhi H 0 (Nat.zero_le _)) ≠ 0 := by
    rw [modePhi_uinner_testFn]
    linarith [L2Norm_Q_proj_ge_half H (Nat.zero_le (J_cut n))]
  exact (mul_eq_zero.mp hinner).resolve_right hpos

theorem modePhi_zero {m n : ℕ} (H : StripModeHyp m n) (z : Box m n) :
    modePhi H 0 (Nat.zero_le _) z = 1 := by
  have hres : residual m n 0 = 0 := by
    funext w; unfold StripResidual.residual nu testFn modeFn
    simp only [Nat.cast_zero, sq, mul_zero, zero_mul, ↓reduceIte, sub_zero]
    rw [A_op_eq_sum_diff]; simp
  have hdiff0 : plusNorm (fun w => testFn m n 0 w - Q_proj m n 0 (testFn m n 0) w) = 0 := by
    have hle := plusNorm_sub_Q_proj_le_dual m n 0
    have hd0 : dualNorm (residual m n 0) = 0 := by
      rw [hres]
      exact le_antisymm (dualNorm_le_of_bound le_rfl fun v => by simp [uinner]) (dualNorm_nonneg _)
    rw [hd0, mul_zero] at hle
    exact le_antisymm hle (plusNorm_nonneg _)
  have hQeq : Q_proj m n 0 (testFn m n 0) = fun _ => 1 := by
    have h0 := (plusNorm_eq_zero_iff _).mp hdiff0
    funext w
    have hw := congr_fun h0 w
    simp only [Pi.zero_apply, testFn, modeFn, ↓reduceIte] at hw
    linarith
  have hL2 : L2Norm (Q_proj m n 0 (testFn m n 0)) = 1 := by
    rw [hQeq]
    unfold L2Norm L2NormSq uinner
    simp only [mul_one, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    have hh : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
    have hN : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
    rw [hh, hN, inv_mul_cancel₀ (ne_of_gt (mul_pos (h_pos m) (N_pos n))), Real.sqrt_one]
  unfold modePhi
  rw [hL2, inv_one, one_mul, hQeq]

/-- Set of retained spectral indices `{i_0, ..., i_J}`. -/
def retainedIdx {m n : ℕ} (H : StripModeHyp m n) : Finset (Box m n) :=
  (Finset.univ : Finset (Fin (J_cut n + 1))).image
    (fun k => modeIdx H k.val (Nat.le_of_lt_succ k.isLt))

/-- Every eigenvalue outside `{i_0, ..., i_J}` satisfies `λ_i ≥ J² / 2` (`paper/strip.tex`: 102–103). -/
theorem other_lam_ge {m n : ℕ} (H : StripModeHyp m n) {i : Box m n}
    (hi : i ∉ retainedIdx H) :
    ((J_cut n : ℝ)) ^ 2 / 2 ≤ eigL m n i := by
  by_cases hR : R_cut n < eigL m n i
  · -- `R_cut n = K² / 24 ≥ (10 J)² / 24 ≥ J² / 2`
    have hJ : (J_cut n : ℝ) * 10 ≤ (K_cut n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (K_cut n) 10
    have hJ2 : 100 * ((J_cut n : ℝ)) ^ 2 ≤ ((K_cut n : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hJ 2; linarith
    unfold R_cut p at hR
    linarith [sq_nonneg (J_cut n : ℝ)]
  · push_neg at hR
    -- `eigE m n i` is a unit vector in `λ ≤ R`, so it cannot be orthogonal to all `Q_k u_k` (`k ≤ K`)
    have hex : ∃ k ≤ K_cut n, uinner (eigE m n i) (Q_proj m n k (testFn m n k)) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hv_unit : L2NormSq (eigE m n i) = 1 := by
        unfold L2NormSq; rw [eigE_orthonormal, if_pos rfl]
      have hv_spec : ∀ j : Box m n, R_cut n < eigL m n j → uinner (eigE m n i) (eigE m n j) = 0 := by
        intro j hj
        rw [eigE_orthonormal]
        have hne : i ≠ j := fun h => by subst h; linarith
        simp [hne]
      exact no_ortho_unit_below_R H.hmn (by have := H.hK10; omega) H.hKN H.hηK H.hsmall_excl
        (eigE m n i) hv_unit hv_spec hall
    obtain ⟨k, hkK, hne⟩ := hex
    have himem : i ∈ specIdx m n k := by
      by_contra hnot
      apply hne
      rw [uinner_comm, uinner_Q_proj_eigen, if_neg hnot]
    have hkgt : J_cut n < k := by
      by_contra hle
      push_neg at hle
      rw [specIdx_eq_singleton H hle, Finset.mem_singleton] at himem
      apply hi
      unfold retainedIdx
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨k, Nat.lt_succ_of_le hle⟩, himem.symm⟩
    simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at himem
    rw [abs_le] at himem
    have hnu : 3 / 4 * ((J_cut n : ℝ) + 1) ^ 2 ≤ nu m k := by
      have hk1 : (J_cut n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkgt
      have hk2 : ((J_cut n : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hk1 2
      linarith [le_nu m k]
    have hJ0 : (0 : ℝ) ≤ (J_cut n : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Uniform eigenfunction and eigenvalue localization (`paper/strip.tex`: 104–106) -/

/-- Explicit polynomial constant for eigenvalue localization `|λ_k - ν_k| ≤ C_lam k * δ`. -/
def C_lam (k : ℕ) : ℝ := 1600 * ((k : ℝ) + 1) ^ 5

/-- Explicit polynomial constant for uniform eigenfunction localization `‖φ_k - u_k‖_∞ ≤ C_phi k * δ`. -/
def C_phi (k : ℕ) : ℝ := 500000 * ((k : ℝ) + 1) ^ 7

/-- Eigenvalue localization (`paper/strip.tex`: 104–106):
`|λ_k - ν_k| ≤ C_lam k * δ` for all `0 ≤ k ≤ J_cut n`. -/
theorem abs_modeLam_sub_nu_le {m n : ℕ} (H : StripModeHyp m n) {k : ℕ} (hk : k ≤ J_cut n) :
    |modeLam H k hk - nu m k| ≤ C_lam k * delta m n := by
  -- Test residual `(A - ν_k) u_k` against `φ_k`
  have htest : uinner (residual m n k) (modePhi H k hk) =
      (modeLam H k hk - nu m k) * uinner (testFn m n k) (modePhi H k hk) := by
    have hr : residual m n k = fun z => A_op m n (testFn m n k) z - nu m k * testFn m n k z := rfl
    rw [hr, uinner_sub_left, uinner_A_op_symm, uinner_smul_left]
    have he : A_op m n (modePhi H k hk) = fun z => modeLam H k hk * modePhi H k hk z :=
      funext (modePhi_eigen H hk)
    rw [he, uinner_smul_right]; ring
  have hbound : |uinner (residual m n k) (modePhi H k hk)| ≤
      dualNorm (residual m n k) * plusNorm (modePhi H k hk) :=
    abs_uinner_le_dualNorm _ _
  have hplus : plusNorm (modePhi H k hk) ≤ 2 * ((k : ℝ) + 1) := by
    have hsq : plusNormSq (modePhi H k hk) = 1 + modeLam H k hk := by
      rw [plusNormSq_eq_inner]
      have he : A_op m n (modePhi H k hk) = fun z => modeLam H k hk * modePhi H k hk z :=
        funext (modePhi_eigen H hk)
      rw [he, uinner_smul_left]
      have hl : uinner (modePhi H k hk) (modePhi H k hk) = 1 := modePhi_L2NormSq H hk
      rw [hl, mul_one]
    have hlam : modeLam H k hk ≤ nu m k + 1 / 10 := by
      have hmem : modeIdx H k hk ∈ specIdx m n k := by
        rw [specIdx_eq_singleton H hk]; exact Finset.mem_singleton_self _
      simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [abs_le] at hmem
      unfold modeLam; linarith
    have hnu : nu m k ≤ (10 / 8 : ℝ) * (k : ℝ) ^ 2 := nu_le m k
    unfold plusNorm
    rw [hsq, Real.sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hinner_ge : 1 / 2 ≤ uinner (testFn m n k) (modePhi H k hk) := by
    rw [modePhi_uinner_testFn]; exact L2Norm_Q_proj_ge_half H hk
  rw [htest, abs_mul, abs_of_pos (by linarith : 0 < uinner (testFn m n k) (modePhi H k hk))] at hbound
  have hres := dualNorm_residual_le H.hmn k
  have hmul : |modeLam H k hk - nu m k| * (1 / 2) ≤
      (polyConst k * delta m n) * (2 * ((k : ℝ) + 1)) := by
    calc |modeLam H k hk - nu m k| * (1 / 2)
        ≤ |modeLam H k hk - nu m k| * uinner (testFn m n k) (modePhi H k hk) :=
          mul_le_mul_of_nonneg_left hinner_ge (abs_nonneg _)
      _ ≤ dualNorm (residual m n k) * plusNorm (modePhi H k hk) := hbound
      _ ≤ (polyConst k * delta m n) * (2 * ((k : ℝ) + 1)) :=
          mul_le_mul hres hplus (plusNorm_nonneg _) (by unfold polyConst; have := delta_pos m n; positivity)
  unfold C_lam
  unfold polyConst at hmul
  linarith

/-- Uniform eigenfunction localization (`paper/strip.tex`: 104–106):
`|φ_k(z) - u_k(z)| ≤ C_phi k * δ` for all `0 ≤ k ≤ J_cut n` and all `z : Box m n`. -/
theorem abs_modePhi_sub_testFn_le {m n : ℕ} (H : StripModeHyp m n)
    {k : ℕ} (hk : k ≤ J_cut n) (z : Box m n) :
    |modePhi H k hk z - testFn m n k z| ≤ C_phi k * delta m n := by
  -- `φ_k - u_k = (1 - ‖Q_k u_k‖₂) φ_k - (u_k - Q_k u_k)`
  have hdecomp : (fun w => modePhi H k hk w - testFn m n k w) =
      fun w => ((1 - L2Norm (Q_proj m n k (testFn m n k))) * modePhi H k hk w) -
        (testFn m n k w - Q_proj m n k (testFn m n k) w) := by
    funext w
    have hpos : L2Norm (Q_proj m n k (testFn m n k)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num) (L2Norm_Q_proj_ge_half H hk))
    unfold modePhi
    field_simp [hpos]
    ring
  -- Bound `|1 - L2Norm (Q_k u_k)| ≤ |L2NormSq (Q_k u_k) - 1|`
  have hnorm_diff : |1 - L2Norm (Q_proj m n k (testFn m n k))| ≤
      9604 * ((k : ℝ) + 1) ^ 6 * delta m n := by
    have h1 : |1 - L2Norm (Q_proj m n k (testFn m n k))| ≤
        |L2NormSq (Q_proj m n k (testFn m n k)) - 1| := by
      have hge0 : 0 ≤ L2Norm (Q_proj m n k (testFn m n k)) := Real.sqrt_nonneg _
      have hsq : L2NormSq (Q_proj m n k (testFn m n k)) = (L2Norm (Q_proj m n k (testFn m n k))) ^ 2 :=
        (Real.sq_sqrt (L2NormSq_nonneg _)).symm
      rw [hsq]
      have hfact : (L2Norm (Q_proj m n k (testFn m n k))) ^ 2 - 1 =
          (L2Norm (Q_proj m n k (testFn m n k)) - 1) * (L2Norm (Q_proj m n k (testFn m n k)) + 1) := by ring
      rw [hfact, abs_mul, abs_sub_comm 1,
        abs_of_pos (by linarith : 0 < L2Norm (Q_proj m n k (testFn m n k)) + 1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have h2 := abs_L2NormSq_Q_proj_sub_one_le H hk
    -- `η^2 ≤ η^(3/2) ≤ δ` since `η ≤ 1`, and `(9600 (k+1)^6 δ)^2 ≤ 9600 (k+1)^6 δ` since `≤ 1/2`
    have hη2 : (eta m n) ^ 2 ≤ delta m n := by
      have hηle : eta m n ≤ 1 := eta_le_one H.hmn
      have hηpos : 0 < eta m n := eta_pos m n
      have hpow : (eta m n) ^ 2 ≤ (eta m n) ^ ((3 : ℝ) / 2) := by
        rw [eta_rpow_three_halves]
        have hsq : eta m n ≤ Real.sqrt (eta m n) :=
          (Real.le_sqrt' hηpos).mpr (by nlinarith)
        nlinarith
      unfold delta
      linarith [inv_pos.mpr (N_pos n)]
    have hterm2 : (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤
        9600 * ((k : ℝ) + 1) ^ 6 * delta m n := by
      have hkJ : (k : ℝ) ≤ (J_cut n : ℝ) := by exact_mod_cast hk
      have h6 : ((k : ℝ) + 1) ^ 6 ≤ ((J_cut n : ℝ) + 1) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have hle1 : (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤ 1 / 2 := by
        have h6sq : (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤
            (9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 :=
          pow_le_pow_left₀ (by have := delta_pos m n; positivity)
            (by have := delta_pos m n; nlinarith) 2
        linarith [H.hsmall_norm, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * ((J_cut n : ℝ) + 1) ^ 2) (sq_nonneg (eta m n))]
      have hx0 : 0 ≤ 9600 * ((k : ℝ) + 1) ^ 6 * delta m n := by
        have := delta_pos m n; positivity
      generalize 9600 * ((k : ℝ) + 1) ^ 6 * delta m n = x at hle1 hx0 ⊢
      nlinarith
    have hpow26 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 6 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have hterm1 : 4 * ((k : ℝ) + 1) ^ 2 * (eta m n) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 6 * delta m n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow26 (by norm_num)) hη2 (sq_nonneg _) (by positivity)
    linarith
  -- Point evaluation on both parts of `hdecomp`
  have hpt1 : |(1 - L2Norm (Q_proj m n k (testFn m n k))) * modePhi H k hk z| ≤
      C_pt * (2 * ((k : ℝ) + 1)) * (9604 * ((k : ℝ) + 1) ^ 6 * delta m n) := by
    rw [abs_mul]
    have hphi_pt := abs_le_C_pt_mul_plusNorm H.hn H.hm (modePhi H k hk) z
    have hplus : plusNorm (modePhi H k hk) ≤ 2 * ((k : ℝ) + 1) := by
      have hsq : plusNormSq (modePhi H k hk) = 1 + modeLam H k hk := by
        rw [plusNormSq_eq_inner]
        have he : A_op m n (modePhi H k hk) = fun w => modeLam H k hk * modePhi H k hk w :=
          funext (modePhi_eigen H hk)
        rw [he, uinner_smul_left]
        have hl : uinner (modePhi H k hk) (modePhi H k hk) = 1 := modePhi_L2NormSq H hk
        rw [hl, mul_one]
      have hlam : modeLam H k hk ≤ nu m k + 1 / 10 := by
        have hmem : modeIdx H k hk ∈ specIdx m n k := by
          rw [specIdx_eq_singleton H hk]; exact Finset.mem_singleton_self _
        simp only [specIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [abs_le] at hmem; unfold modeLam; linarith
      have hnu : nu m k ≤ (10 / 8 : ℝ) * (k : ℝ) ^ 2 := nu_le m k
      unfold plusNorm; rw [hsq, Real.sqrt_le_left (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hphi_le : |modePhi H k hk z| ≤ C_pt * (2 * ((k : ℝ) + 1)) :=
      hphi_pt.trans (mul_le_mul_of_nonneg_left hplus (by unfold C_pt; norm_num))
    calc |1 - L2Norm (Q_proj m n k (testFn m n k))| * |modePhi H k hk z|
        ≤ (9604 * ((k : ℝ) + 1) ^ 6 * delta m n) * (C_pt * (2 * ((k : ℝ) + 1))) :=
          mul_le_mul hnorm_diff hphi_le (abs_nonneg _) (by have := delta_pos m n; positivity)
      _ = C_pt * (2 * ((k : ℝ) + 1)) * (9604 * ((k : ℝ) + 1) ^ 6 * delta m n) := by ring
  have hpt2 : |testFn m n k z - Q_proj m n k (testFn m n k) z| ≤
      C_pt * (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) :=
    (abs_le_C_pt_mul_plusNorm H.hn H.hm _ z).trans
      (mul_le_mul_of_nonneg_left (plusNorm_sub_Q_proj_le H.hmn k) (by unfold C_pt; norm_num))
  have htri : |modePhi H k hk z - testFn m n k z| ≤
      |(1 - L2Norm (Q_proj m n k (testFn m n k))) * modePhi H k hk z| +
      |testFn m n k z - Q_proj m n k (testFn m n k) z| := by
    have h := congr_fun hdecomp z
    rw [h]; exact abs_sub _ _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow67 : ((k : ℝ) + 1) ^ 6 ≤ ((k : ℝ) + 1) ^ 7 := pow_le_pow_right₀ hk1 (by norm_num)
  unfold C_phi
  unfold C_pt at hpt1 hpt2
  have hδ : 0 ≤ delta m n := le_of_lt (delta_pos m n)
  -- `17 * 2 * 9604 = 326536`, `17 * 9600 = 163200`, sum `= 489736 ≤ 500000`
  have hcomb : 17 * (2 * ((k : ℝ) + 1)) * (9604 * ((k : ℝ) + 1) ^ 6 * delta m n) +
      17 * (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ≤ 500000 * ((k : ℝ) + 1) ^ 7 * delta m n := by
    have h1 : 17 * (2 * ((k : ℝ) + 1)) * (9604 * ((k : ℝ) + 1) ^ 6 * delta m n) =
        326536 * ((k : ℝ) + 1) ^ 7 * delta m n := by ring
    have h2 : 17 * (9600 * ((k : ℝ) + 1) ^ 6 * delta m n) ≤
        163200 * ((k : ℝ) + 1) ^ 7 * delta m n := by nlinarith
    have h3 : 0 ≤ ((k : ℝ) + 1) ^ 7 * delta m n := by positivity
    linarith
  linarith

/-! ### Asymptotic discharge of `StripModeHyp` on the paper range `1 ≤ m ≤ n^(3/5)` -/

theorem eta_le_paper_range {m n : ℕ} (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) :
    eta m n ≤ 2 * (N n) ^ (-(2 : ℝ) / 5) := by
  have hNpos : 0 < N n := N_pos n
  have hN1 : (1 : ℝ) ≤ N n := N_ge_one n
  have hh_le : h m ≤ 2 * (N n) ^ ((3 : ℝ) / 5) := by
    have hn_le : (n : ℝ) ≤ N n := by unfold N; linarith
    have h1 : (n : ℝ) ^ ((3 : ℝ) / 5) ≤ (N n) ^ ((3 : ℝ) / 5) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
    have h2 : (1 : ℝ) ≤ (N n) ^ ((3 : ℝ) / 5) := Real.one_le_rpow hN1 (by norm_num)
    unfold h; linarith
  unfold eta
  rw [div_eq_mul_inv]
  calc h m * (N n)⁻¹
      ≤ 2 * (N n) ^ ((3 : ℝ) / 5) * (N n)⁻¹ :=
        mul_le_mul_of_nonneg_right hh_le (inv_nonneg.mpr (le_of_lt hNpos))
    _ = 2 * ((N n) ^ ((3 : ℝ) / 5) * (N n) ^ (-(1 : ℝ))) := by
        rw [Real.rpow_neg_one]; ring
    _ = 2 * (N n) ^ (-(2 : ℝ) / 5) := by
        rw [← Real.rpow_add hNpos]; norm_num

theorem delta_le_paper_range {m n : ℕ} (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) :
    delta m n ≤ 4 * (N n) ^ (-(3 : ℝ) / 5) := by
  have hNpos : 0 < N n := N_pos n
  have hN1 : (1 : ℝ) ≤ N n := N_ge_one n
  have h1 : (N n)⁻¹ ≤ (N n) ^ (-(3 : ℝ) / 5) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have h2 : (eta m n) ^ ((3 : ℝ) / 2) ≤ 3 * (N n) ^ (-(3 : ℝ) / 5) := by
    have hη := eta_le_paper_range hn hm
    calc (eta m n) ^ ((3 : ℝ) / 2)
        ≤ (2 * (N n) ^ (-(2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (le_of_lt (eta_pos m n)) hη (by norm_num)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((N n) ^ (-(2 : ℝ) / 5)) ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * (N n) ^ (-(3 : ℝ) / 5) := by
          rw [← Real.rpow_mul (le_of_lt hNpos)]; norm_num
      _ ≤ 3 * (N n) ^ (-(3 : ℝ) / 5) := by
          have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
            rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
              Real.rpow_one, ← Real.sqrt_eq_rpow]
            have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            linarith
          exact mul_le_mul_of_nonneg_right h23 (Real.rpow_nonneg (le_of_lt hNpos) _)
  unfold delta
  linarith

/-- For sufficiently large `n`, `StripModeHyp m n` holds uniformly for all `m ≤ n^(3/5)`. -/
theorem exists_stripModeHyp :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      StripModeHyp m n := by
  -- Use `isLittleO_log_rpow_atTop`: `(log x)^a / x^b → 0` as `x → ∞` for any `b > 0`
  have hlog_pow : ∀ (a : ℕ) (b : ℝ), 0 < b →
      Filter.Tendsto (fun x : ℝ => (Real.log x) ^ a * x ^ (-b)) Filter.atTop (nhds 0) := by
    intro a b hb
    by_cases ha : a = 0
    · subst ha
      simpa using tendsto_rpow_neg_atTop hb
    · have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero ha)
      have h1 := isLittleO_log_rpow_atTop (div_pos hb ha_pos)
      have h2 := h1.tendsto_div_nhds_zero
      have h3 := h2.pow a
      rw [zero_pow ha] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (b / (a : ℝ))), ← Real.rpow_mul (le_of_lt hx),
        div_mul_cancel₀ _ (ne_of_gt ha_pos), div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hx)]
  -- Compose with `n ↦ N n = (n : ℝ) + 1`
  have hN_atTop : Filter.Tendsto (fun n : ℕ => N n) Filter.atTop Filter.atTop := by
    unfold N
    exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log (N n)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => (Real.log (N n) + 2) ^ 15 * (N n) ^ (-(2 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun n : ℕ => (2 * Real.log (N n)) ^ 15 * (N n) ^ (-(2 : ℝ) / 5))
        Filter.atTop (nhds 0) := by
      have ht := (hlog_pow 15 (2 / 5) (by norm_num)).comp hN_atTop
      have := ht.const_mul ((2 : ℝ) ^ 15)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards with n; simp [mul_pow]; ring
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [h1.eventually_ge_atTop 2] with n hn
      have hNpos : 0 < N n := N_pos n
      positivity
    · filter_upwards [h1.eventually_ge_atTop 2] with n hn
      have hNpos : 0 < N n := N_pos n
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) (by linarith) 15) (Real.rpow_nonneg (le_of_lt hNpos) _)
  -- Extract a single `N₀` from all eventually-true conditions
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧
      10 ≤ Real.log (N n) ∧
      Real.log (N n) + 2 < N n ∧
      (Real.log (N n) + 2) ^ 15 * (N n) ^ (-(2 : ℝ) / 5) < 1 / 10 ^ 12 := by
    refine Filter.Eventually.and (Filter.eventually_ge_atTop 1) ?_
    refine Filter.Eventually.and (h1.eventually_ge_atTop 10) ?_
    have hltN : ∀ᶠ n : ℕ in Filter.atTop, Real.log (N n) + 2 < N n := by
      filter_upwards [h1.eventually_ge_atTop 10, (hlog_pow 1 1 (by norm_num)).comp hN_atTop |>.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), Filter.eventually_ge_atTop 10] with n hn1 hn2 hn3
      simp only [Function.comp_apply, pow_one, Real.rpow_neg_one] at hn2
      have hNpos : 0 < N n := N_pos n
      have hlog_le : Real.log (N n) < N n / 2 := by
        have := mul_lt_mul_of_pos_right hn2 hNpos
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), mul_one] at this
        linarith
      have hN10 : (10 : ℝ) ≤ N n := by unfold N; exact_mod_cast (by omega : 10 ≤ n + 1)
      linarith
    refine Filter.Eventually.and hltN ?_
    exact h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10 ^ 12))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun n hn m hm => ?_⟩
  obtain ⟨hn1, hlog10, hlogN, htiny⟩ := hN₀ n hn
  have hNpos : 0 < N n := N_pos n
  have hN1 : (1 : ℝ) ≤ N n := N_ge_one n
  have hK_le : (K_cut n : ℝ) ≤ Real.log (N n) + 1 := by
    unfold K_cut
    exact le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hK1_le : (K_cut n : ℝ) + 1 ≤ Real.log (N n) + 2 := by linarith
  have hK10 : 10 ≤ K_cut n := by
    unfold K_cut
    exact_mod_cast hlog10.trans (Nat.le_ceil (Real.log (N n)))
  have hKN : K_cut n < n + 1 := by
    have : (K_cut n : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast this
  have hL : (12 : ℝ) ≤ Real.log (N n) + 2 := by linarith
  have hη := eta_le_paper_range hn1 hm
  have hδ := delta_le_paper_range hn1 hm
  -- `N^(-3/5) ≤ N^(-2/5)` since `N ≥ 1`
  have hN35_le : (N n) ^ (-(3 : ℝ) / 5) ≤ (N n) ^ (-(2 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpow_le : ∀ r : ℕ, r ≤ 15 →
      (Real.log (N n) + 2) ^ r * (N n) ^ (-(2 : ℝ) / 5) ≤ 1 / 10 ^ 12 := by
    intro r hr
    have h1 : (Real.log (N n) + 2) ^ r ≤ (Real.log (N n) + 2) ^ 15 :=
      pow_le_pow_right₀ (by linarith) hr
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hNpos) _)).trans (le_of_lt htiny)
  have hηK : eta m n * (K_cut n : ℝ) ≤ 1 := by
    calc eta m n * (K_cut n : ℝ)
        ≤ (2 * (N n) ^ (-(2 : ℝ) / 5)) * (Real.log (N n) + 2) :=
          mul_le_mul hη (by linarith) (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((Real.log (N n) + 2) ^ 1 * (N n) ^ (-(2 : ℝ) / 5)) := by ring
      _ ≤ 2 * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left (hpow_le 1 (by omega)) (by norm_num)
      _ ≤ 1 := by norm_num
  have htermA : (K_cut n : ℝ) * Real.pi * eta m n ≤ 1 / 10 ^ 10 := by
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    calc (K_cut n : ℝ) * Real.pi * eta m n
        ≤ (Real.log (N n) + 2) * 4 * (2 * (N n) ^ (-(2 : ℝ) / 5)) := by
          have := mul_le_mul (mul_le_mul (by linarith : (K_cut n : ℝ) ≤ Real.log (N n) + 2)
            hpi (le_of_lt Real.pi_pos) (by linarith)) hη (le_of_lt (eta_pos m n)) (by positivity)
          exact this
      _ = 8 * ((Real.log (N n) + 2) ^ 1 * (N n) ^ (-(2 : ℝ) / 5)) := by ring
      _ ≤ 8 * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left (hpow_le 1 (by omega)) (by norm_num)
      _ ≤ 1 / 10 ^ 10 := by norm_num
  have htermB : 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n ≤ 1 / 10 ^ 7 := by
    have h6 : ((K_cut n : ℝ) + 1) ^ 6 ≤ (Real.log (N n) + 2) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hK1_le 6
    calc 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n
        ≤ 9600 * (Real.log (N n) + 2) ^ 6 * (4 * (N n) ^ (-(2 : ℝ) / 5)) := by
          have hδ' : delta m n ≤ 4 * (N n) ^ (-(2 : ℝ) / 5) := hδ.trans (by linarith)
          exact mul_le_mul (by linarith) hδ' (le_of_lt (delta_pos m n)) (by positivity)
      _ = 38400 * ((Real.log (N n) + 2) ^ 6 * (N n) ^ (-(2 : ℝ) / 5)) := by ring
      _ ≤ 38400 * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left (hpow_le 6 (by omega)) (by norm_num)
      _ ≤ 1 / 10 ^ 7 := by norm_num
  have hsmall_excl : ((K_cut n : ℝ) + 1) *
      ((K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 < 7 / 8 := by
    have hsum : (K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n ≤
        (100000 : ℝ) * (Real.log (N n) + 2) ^ 6 * (N n) ^ (-(2 : ℝ) / 5) := by
      have h1 : (K_cut n : ℝ) * Real.pi * eta m n ≤ 8 * (Real.log (N n) + 2) ^ 6 * (N n) ^ (-(2 : ℝ) / 5) := by
        have h16 : (Real.log (N n) + 2) ^ 1 ≤ (Real.log (N n) + 2) ^ 6 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
        have hA : (K_cut n : ℝ) * Real.pi * eta m n ≤
            8 * ((Real.log (N n) + 2) ^ 1 * (N n) ^ (-(2 : ℝ) / 5)) := by
          have := mul_le_mul (mul_le_mul (by linarith : (K_cut n : ℝ) ≤ Real.log (N n) + 2)
            hpi (le_of_lt Real.pi_pos) (by linarith)) hη (le_of_lt (eta_pos m n)) (by positivity)
          linarith
        have hNnn := Real.rpow_nonneg (le_of_lt hNpos) (-(2 : ℝ) / 5)
        nlinarith
      have h2 : 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n ≤
          38400 * (Real.log (N n) + 2) ^ 6 * (N n) ^ (-(2 : ℝ) / 5) := by
        have h6 : ((K_cut n : ℝ) + 1) ^ 6 ≤ (Real.log (N n) + 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) hK1_le 6
        have hδ' : delta m n ≤ 4 * (N n) ^ (-(2 : ℝ) / 5) := hδ.trans (by linarith)
        have := mul_le_mul (by linarith : 9600 * ((K_cut n : ℝ) + 1) ^ 6 ≤ 9600 * (Real.log (N n) + 2) ^ 6)
          hδ' (le_of_lt (delta_pos m n)) (by positivity)
        linarith
      have hNnn := Real.rpow_nonneg (le_of_lt hNpos) (-(2 : ℝ) / 5)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log (N n) + 2) 6]
    have hsq_le : ((K_cut n : ℝ) + 1) *
        ((K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤
        (100000 : ℝ) ^ 2 * ((Real.log (N n) + 2) ^ 13 * (N n) ^ (-(2 : ℝ) / 5)) := by
      have hNle1 : (N n) ^ (-(2 : ℝ) / 5) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      have hN2 : ((N n) ^ (-(2 : ℝ) / 5)) ^ 2 ≤ (N n) ^ (-(2 : ℝ) / 5) := by
        nlinarith [Real.rpow_nonneg (le_of_lt hNpos) (-(2 : ℝ) / 5)]
      calc ((K_cut n : ℝ) + 1) *
            ((K_cut n : ℝ) * Real.pi * eta m n + 9600 * ((K_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2
          ≤ (Real.log (N n) + 2) *
            ((100000 : ℝ) * (Real.log (N n) + 2) ^ 6 * (N n) ^ (-(2 : ℝ) / 5)) ^ 2 :=
            mul_le_mul hK1_le (pow_le_pow_left₀ (by have := eta_pos m n; have := delta_pos m n; positivity) hsum 2)
              (sq_nonneg _) (by linarith)
        _ = (100000 : ℝ) ^ 2 * (Real.log (N n) + 2) ^ 13 * ((N n) ^ (-(2 : ℝ) / 5)) ^ 2 := by ring
        _ ≤ (100000 : ℝ) ^ 2 * (Real.log (N n) + 2) ^ 13 * (N n) ^ (-(2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hN2 (by positivity)
        _ = (100000 : ℝ) ^ 2 * ((Real.log (N n) + 2) ^ 13 * (N n) ^ (-(2 : ℝ) / 5)) := by ring
    calc _ ≤ (100000 : ℝ) ^ 2 * (1 / 10 ^ 12) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left (hpow_le 13 (by omega)) (by positivity))
      _ < 7 / 8 := by norm_num
  have hsmall_norm : 4 * ((J_cut n : ℝ) + 1) ^ 2 * (eta m n) ^ 2 +
      (9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤ 1 / 2 := by
    have hJK : (J_cut n : ℝ) ≤ (K_cut n : ℝ) := by exact_mod_cast Nat.div_le_self (K_cut n) 10
    have h1 : 4 * ((J_cut n : ℝ) + 1) ^ 2 * (eta m n) ^ 2 ≤ 1 / 4 := by
      have hJ2 : ((J_cut n : ℝ) + 1) ^ 2 ≤ (Real.log (N n) + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hηle1 : (eta m n) ^ 2 ≤ 2 * (N n) ^ (-(2 : ℝ) / 5) := by
        have hη1 : eta m n ≤ 1 := by
          have : (N n) ^ (-(2 : ℝ) / 5) ≤ 1 / 2 := by
            -- from `hpow_le 0`: `N^(-2/5) ≤ 1/10^12`
            have h0 := hpow_le 0 (by omega); simp at h0; linarith
          linarith
        nlinarith [eta_pos m n]
      calc 4 * ((J_cut n : ℝ) + 1) ^ 2 * (eta m n) ^ 2
          ≤ 4 * (Real.log (N n) + 2) ^ 2 * (2 * (N n) ^ (-(2 : ℝ) / 5)) :=
            mul_le_mul (by linarith) hηle1 (sq_nonneg _) (by positivity)
        _ = 8 * ((Real.log (N n) + 2) ^ 2 * (N n) ^ (-(2 : ℝ) / 5)) := by ring
        _ ≤ 8 * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left (hpow_le 2 (by omega)) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have h2 : (9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n) ^ 2 ≤ 1 / 4 := by
      have h6 : ((J_cut n : ℝ) + 1) ^ 6 ≤ ((K_cut n : ℝ) + 1) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have hle : 9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n ≤ 1 / 10 ^ 7 := by
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (by norm_num))
          (le_of_lt (delta_pos m n))).trans htermB
      have hge0 : 0 ≤ 9600 * ((J_cut n : ℝ) + 1) ^ 6 * delta m n := by
        have := delta_pos m n; positivity
      exact (pow_le_pow_left₀ hge0 hle 2).trans (by norm_num)
    linarith
  have hsmall_R : R_cut n ≤ (N n) ^ 2 / 2 := by
    unfold R_cut p
    have hK_lt : (K_cut n : ℝ) ≤ N n := by linarith
    have hK2 : ((K_cut n : ℝ)) ^ 2 ≤ (N n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hK_lt 2
    linarith [sq_nonneg (N n)]
  exact ⟨hn1, hm, hK10, hKN, hηK, hsmall_excl, hsmall_norm, hsmall_R⟩

end
end ReflectedFiber.Applications.StripModes
