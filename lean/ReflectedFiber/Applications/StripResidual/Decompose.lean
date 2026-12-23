import ReflectedFiber.Applications.StripResidual.Setup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Operator decomposition, Taylor residual, and endpoint cancellation (Chapter 52)

Decomposes `A_op u_k` into the extended interior operator `A_ext` minus the two boundary
corrections `R_left` and `R_right`, proves exact sign cancellation at both ends (`∑ r_left = 0`,
`∑ r_right = 0`), checks `m = 1`, and proves uniform pointwise bounds for the Taylor remainder
and the boundary residuals.
-/

namespace ReflectedFiber.Applications.StripResidual

open Finset
open ReflectedFiber.Applications.StripSpeed

noncomputable section

/-! ### Path degree and local speed `D_a` -/

/-- Degree of label `a` on the path `{0, ..., m}`. -/
def labelDeg (m a : ℕ) : ℕ :=
  (if a < m then 1 else 0) + (if 0 < a then 1 else 0)

/-- Local longitudinal speed `D_a = p (1 + deg(a) / 4)`. -/
def D_a (m a : ℕ) : ℝ :=
  p * (1 + (labelDeg m a : ℝ) / 4)

theorem labelDeg_le_two (m a : ℕ) : labelDeg m a ≤ 2 := by
  unfold labelDeg; split_ifs <;> omega

theorem sum_labelDeg (m : ℕ) :
    ∑ a : Fin (m + 1), labelDeg m a.val = 2 * m := by
  unfold labelDeg
  rw [sum_add_distrib]
  have h1 : (∑ a : Fin (m + 1), if a.val < m then (1 : ℕ) else 0) = m := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_self_iff_false, ite_false,
      add_zero, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h2 : (∑ a : Fin (m + 1), if 0 < a.val then (1 : ℕ) else 0) = m := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ite_false, zero_add, Fin.val_succ,
      Nat.succ_pos, ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [h1, h2]
  omega

theorem sum_D_a_sub_speed (m : ℕ) :
    ∑ a : Fin (m + 1), (D_a m a.val - speed m) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold D_a
  simp_rw [mul_add, mul_one, sum_add_distrib, ← mul_sum, ← sum_div]
  have hdeg : (∑ a : Fin (m + 1), (labelDeg m a.val : ℝ)) = 2 * (m : ℝ) := by
    exact_mod_cast sum_labelDeg m
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hdeg, speed_eq_p]
  unfold h
  have hh : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hh]
  ring

theorem sum_abs_D_a_sub_speed_le (m : ℕ) :
    ∑ a : Fin (m + 1), |D_a m a.val - speed m| ≤ p := by
  have hh : (0 : ℝ) < h m := h_pos m
  have hp : (0 : ℝ) < p := by unfold p; norm_num
  rcases m with _ | _ | m'
  · -- m = 0
    simp [D_a, labelDeg, speed_eq_p, h, p]
  · -- m = 1
    rw [Fin.sum_univ_two]
    simp [D_a, labelDeg, speed_eq_p, h, p]
    norm_num
  · -- m = m' + 2 ≥ 2
    set m := m' + 2
    have hsplit : ∀ a : Fin (m + 1),
        |D_a m a.val - speed m| =
        if a.val = 0 ∨ a.val = m then p * ((m : ℝ) - 1) / (4 * h m)
        else p / (2 * h m) := by
      intro a
      rw [D_a, speed_eq_p]
      split_ifs with ha
      · have hdeg : labelDeg m a.val = 1 := by
          unfold labelDeg
          rcases ha with h0 | hm
          · simp [h0, m]
          · simp [hm, m]
        rw [hdeg]
        have hval : p * (1 + ((1 : ℕ) : ℝ) / 4) - p * (1 + (m : ℝ) / (2 * h m)) =
            -(p * ((m : ℝ) - 1) / (4 * h m)) := by
          unfold h; push_cast; field_simp; ring
        rw [hval, abs_neg, abs_of_nonneg]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hm1
        positivity
      · push_neg at ha
        have hlt : a.val < m := by have := a.isLt; omega
        have hgt : 0 < a.val := by omega
        have hdeg : labelDeg m a.val = 2 := by
          unfold labelDeg; simp [hlt, hgt]
        rw [hdeg]
        have hval : p * (1 + ((2 : ℕ) : ℝ) / 4) - p * (1 + (m : ℝ) / (2 * h m)) =
            p / (2 * h m) := by
          unfold h; push_cast; field_simp; ring
        rw [hval, abs_of_nonneg (by positivity)]
    simp_rw [hsplit]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (m + 1)).val = 0 ∨ (0 : Fin (m + 1)).val = m := Or.inl rfl
    have hlast : (Fin.last (m' + 1) : Fin (m' + 2)).succ.val = 0 ∨
        (Fin.last (m' + 1) : Fin (m' + 2)).succ.val = m := by
      right; simp [m]
    have hmid : ∀ x : Fin (m' + 1),
        ¬ (x.castSucc.succ.val = 0 ∨ x.castSucc.succ.val = m) := by
      intro x; simp [m]; omega
    rw [if_pos h0, if_pos hlast]
    have hsum_mid : (∑ x : Fin (m' + 1),
        if x.castSucc.succ.val = 0 ∨ x.castSucc.succ.val = m then
          p * ((m : ℝ) - 1) / (4 * h m)
        else p / (2 * h m)) = (m' + 1 : ℝ) * (p / (2 * h m)) := by
      trans ∑ _x : Fin (m' + 1), p / (2 * h m)
      · refine sum_congr rfl fun x _ => if_neg (hmid x)
      · simp
    rw [hsum_mid]
    have hm_cast : (m : ℝ) = (m' : ℝ) + 2 := by simp [m]
    have heq : p * ((m : ℝ) - 1) / (4 * h m) +
        ((m' + 1 : ℝ) * (p / (2 * h m)) + p * ((m : ℝ) - 1) / (4 * h m)) =
        p * (((m : ℝ) - 1) / h m) := by
      rw [hm_cast]; field_simp; ring
    rw [heq]
    have hle1 : ((m : ℝ) - 1) / h m ≤ 1 := by
      rw [div_le_one hh]; unfold h; linarith
    nlinarith

/-- Explicit check for `m = 1`: `D_a = D` for both layers `a = 0, 1`. -/
theorem D_a_eq_speed_of_one (a : Fin 2) : D_a 1 a.val = speed 1 := by
  fin_cases a <;> simp [D_a, labelDeg, speed_eq_p, h, p] <;> norm_num

/-! ### Extended operator and boundary corrections -/

/-- Extended strip operator `A_ext` applied to `u_k`. -/
def A_ext (m n k : ℕ) (z : Box m n) : ℝ :=
  p * (N n) ^ 2 * (
    (2 * modeFn k (coord m n z.1.val z.2.val) -
      modeFn k (coord m n z.1.val z.2.val + 1 / N n) -
      modeFn k (coord m n z.1.val z.2.val - 1 / N n)) +
    (labelDeg m z.1.val : ℝ) *
      (2 * modeFn k (coord m n z.1.val z.2.val) -
        modeFn k (coord m n z.1.val z.2.val + 1 / (2 * N n)) -
        modeFn k (coord m n z.1.val z.2.val - 1 / (2 * N n))))

/-- Left-end difference `L_d(a) = f_k(x_{a,0}) - f_k(x_{a,0} - d / N)`. -/
def L_left (m n k : ℕ) (d : ℝ) (a : Fin (m + 1)) : ℝ :=
  modeFn k (coord m n a.val 0) - modeFn k (coord m n a.val 0 - d / N n)

/-- Right-end difference `f_k(x_{a,n}) - f_k(x_{a,n} + d / N)`. -/
def L_right (m n k : ℕ) (d : ℝ) (a : Fin (m + 1)) : ℝ :=
  modeFn k (coord m n a.val n) - modeFn k (coord m n a.val n + d / N n)

/-- Left-end boundary residual `r_a` at `j = 0`. -/
def r_left (m n k : ℕ) (a : Fin (m + 1)) : ℝ :=
  p * (N n) ^ 2 * (L_left m n k 1 a + if a.val < m then L_left m n k (1 / 2) a else 0)

/-- Right-end boundary residual at `j = n`. -/
def r_right (m n k : ℕ) (a : Fin (m + 1)) : ℝ :=
  p * (N n) ^ 2 * (L_right m n k 1 a + if 0 < a.val then L_right m n k (1 / 2) a else 0)

/-- Left-end residual supported on `{j = 0}`. -/
def R_left (m n k : ℕ) (z : Box m n) : ℝ :=
  if z.2.val = 0 then r_left m n k z.1 else 0

/-- Right-end residual supported on `{j = n}`. -/
def R_right (m n k : ℕ) (z : Box m n) : ℝ :=
  if z.2.val = n then r_right m n k z.1 else 0

private theorem coord_succ_j (m n a j : ℕ) :
    coord m n a (j + 1) = coord m n a j + 1 / N n := by
  unfold coord; push_cast; ring

private theorem coord_pred_j (m n a j : ℕ) (hj : 0 < j) :
    coord m n a (j - 1) = coord m n a j - 1 / N n := by
  unfold coord
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hj
  rw [hcast]; ring

private theorem coord_succ_a (m n a j : ℕ) :
    coord m n (a + 1) j = coord m n a j + 1 / (2 * N n) := by
  unfold coord b; push_cast; ring

private theorem coord_pred_a (m n a j : ℕ) (ha : 0 < a) :
    coord m n (a - 1) j = coord m n a j - 1 / (2 * N n) := by
  unfold coord b
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub ha
  rw [hcast]; ring

private theorem coord_diag_down (m n a j : ℕ) (hj : 0 < j) :
    coord m n (a + 1) (j - 1) = coord m n a j - 1 / (2 * N n) := by
  unfold coord b
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hj
  rw [hcast]; push_cast; ring

private theorem coord_diag_up (m n a j : ℕ) (ha : 0 < a) :
    coord m n (a - 1) (j + 1) = coord m n a j + 1 / (2 * N n) := by
  unfold coord b
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub ha
  rw [hcast]; push_cast; ring

/-- Exact decomposition `A_op u_k = A_ext u_k - R_left - R_right`, valid for all `m, n, k : ℕ`. -/
theorem A_op_testFn_decompose (m n k : ℕ) (z : Box m n) :
    A_op m n (testFn m n k) z = A_ext m n k z - R_left m n k z - R_right m n k z := by
  rcases z with ⟨a, j⟩
  rw [A_op_explicit]
  unfold A_ext R_left R_right r_left r_right L_left L_right labelDeg testFn
  simp only
  -- Rewrite every neighbor coordinate in terms of `coord m n a.val j.val`
  have hj1 : (if hj : j.val + 1 < n + 1 then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val (j.val + 1)) else 0) =
      (modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val + 1 / N n)) -
      (if j.val = n then
        modeFn k (coord m n a.val n) - modeFn k (coord m n a.val n + 1 / N n) else 0) := by
    by_cases hjn : j.val = n
    · have hnot : ¬ j.val + 1 < n + 1 := by omega
      simp [hjn, hnot]
    · have hlt : j.val + 1 < n + 1 := by have := j.isLt; omega
      simp [hjn, hlt, coord_succ_j]
  have hj2 : (if hj : 0 < j.val then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val (j.val - 1)) else 0) =
      (modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val - 1 / N n)) -
      (if j.val = 0 then
        modeFn k (coord m n a.val 0) - modeFn k (coord m n a.val 0 - 1 / N n) else 0) := by
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · have hpos : 0 < j.val := by omega
      simp [hj0, hpos, coord_pred_j m n a.val j.val hpos]
  have ha1 : (if ha : a.val + 1 < m + 1 then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n (a.val + 1) j.val) else 0) =
      if a.val < m then
        modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val + 1 / (2 * N n))
      else 0 := by
    by_cases ham : a.val < m
    · have hlt : a.val + 1 < m + 1 := by omega
      simp [ham, hlt, coord_succ_a]
    · have hnot : ¬ a.val + 1 < m + 1 := by omega
      simp [ham, hnot]
  have ha2 : (if ha : 0 < a.val then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n (a.val - 1) j.val) else 0) =
      if 0 < a.val then
        modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val - 1 / (2 * N n))
      else 0 := by
    by_cases ha0 : 0 < a.val
    · simp [ha0, coord_pred_a m n a.val j.val ha0]
    · simp [ha0]
  have hd1 : (if h : a.val + 1 < m + 1 ∧ 0 < j.val then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n (a.val + 1) (j.val - 1)) else 0) =
      (if a.val < m then
        modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val - 1 / (2 * N n))
      else 0) -
      (if j.val = 0 then
        if a.val < m then
          modeFn k (coord m n a.val 0) - modeFn k (coord m n a.val 0 - 1 / 2 / N n)
        else 0
      else 0) := by
    have hhalf : (1 / 2 : ℝ) / N n = 1 / (2 * N n) := by ring
    by_cases ham : a.val < m <;> by_cases hj0 : j.val = 0
    · rw [hhalf]; simp [ham, hj0]
    · have h1 : a.val + 1 < m + 1 := by omega
      have h2 : 0 < j.val := by omega
      simp [ham, hj0, h1, h2, coord_diag_down m n a.val j.val h2]
    · have h1 : ¬ a.val + 1 < m + 1 := by omega
      simp [ham, hj0, h1]
    · have h1 : ¬ a.val + 1 < m + 1 := by omega
      simp [ham, hj0, h1]
  have hd2 : (if h : 0 < a.val ∧ j.val + 1 < n + 1 then
      modeFn k (coord m n a.val j.val) - modeFn k (coord m n (a.val - 1) (j.val + 1)) else 0) =
      (if 0 < a.val then
        modeFn k (coord m n a.val j.val) - modeFn k (coord m n a.val j.val + 1 / (2 * N n))
      else 0) -
      (if j.val = n then
        if 0 < a.val then
          modeFn k (coord m n a.val n) - modeFn k (coord m n a.val n + 1 / 2 / N n)
        else 0
      else 0) := by
    have hhalf : (1 / 2 : ℝ) / N n = 1 / (2 * N n) := by ring
    by_cases ha0 : 0 < a.val <;> by_cases hjn : j.val = n
    · have hnot : ¬ j.val + 1 < n + 1 := by omega
      rw [hhalf]; simp [ha0, hjn, hnot]
    · have h2 : j.val + 1 < n + 1 := by have := j.isLt; omega
      simp [ha0, hjn, h2, coord_diag_up m n a.val j.val ha0]
    · simp [ha0, hjn]
    · simp [ha0, hjn]
  rw [hj1, hj2, ha1, ha2, hd1, hd2]
  split_ifs <;> (push_cast; ring)

/-! ### Trigonometric identities and elementary Taylor bounds -/

theorem modeFn_even (k : ℕ) (x : ℝ) : modeFn k (-x) = modeFn k x := by
  unfold modeFn
  split_ifs
  · rfl
  · rw [mul_neg, Real.cos_neg]

theorem modeFn_one_sub (k : ℕ) (x : ℝ) :
    modeFn k (1 - x) = (-1 : ℝ) ^ k * modeFn k x := by
  unfold modeFn
  split_ifs with hk
  · subst hk; simp
  · have harg : (k : ℝ) * Real.pi * (1 - x) = (k : ℝ) * Real.pi - (k : ℝ) * Real.pi * x := by ring
    rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    ring

theorem modeFn_second_diff (k : ℕ) (x d : ℝ) :
    2 * modeFn k x - modeFn k (x + d) - modeFn k (x - d) =
    2 * (1 - Real.cos ((k : ℝ) * Real.pi * d)) * modeFn k x := by
  unfold modeFn
  split_ifs with hk
  · subst hk; simp; norm_num
  · have h1 : (k : ℝ) * Real.pi * (x + d) = (k : ℝ) * Real.pi * x + (k : ℝ) * Real.pi * d := by ring
    have h2 : (k : ℝ) * Real.pi * (x - d) = (k : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * d := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

theorem abs_modeFn_le (k : ℕ) (x : ℝ) : |modeFn k x| ≤ Real.sqrt 2 := by
  unfold modeFn
  split_ifs
  · rw [abs_one]
    have : (1 : ℝ) ≤ 2 := by norm_num
    simpa using Real.sqrt_le_sqrt this
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc Real.sqrt 2 * |Real.cos _| ≤ Real.sqrt 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 := mul_one _

theorem abs_modeFn_sub_le (k : ℕ) (x y : ℝ) :
    |modeFn k x - modeFn k y| ≤ Real.sqrt 2 * ((k : ℝ) * Real.pi) * |x - y| := by
  unfold modeFn
  split_ifs with hk
  · subst hk; simp
  · rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hcos : |Real.cos ((k : ℝ) * Real.pi * x) - Real.cos ((k : ℝ) * Real.pi * y)| ≤
        |(k : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * y| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul
        ((k : ℝ) * Real.pi * x) ((k : ℝ) * Real.pi * y)
    have hfac : |(k : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * y| =
        (k : ℝ) * Real.pi * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    calc Real.sqrt 2 * |Real.cos ((k : ℝ) * Real.pi * x) - Real.cos ((k : ℝ) * Real.pi * y)|
        ≤ Real.sqrt 2 * ((k : ℝ) * Real.pi * |x - y|) :=
          mul_le_mul_of_nonneg_left (hfac ▸ hcos) (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * ((k : ℝ) * Real.pi) * |x - y| := by ring

/-- Quadratic difference bound near 0 using `cos α - cos β = -2 sin((α+β)/2) sin((α-β)/2)`. -/
theorem abs_modeFn_sub_le_quad (k : ℕ) (x y : ℝ) :
    |modeFn k x - modeFn k y| ≤
    (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * |x + y| * |x - y| := by
  unfold modeFn
  split_ifs with hk
  · subst hk; simp
  · rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [Real.cos_sub_cos]
    have h1 : |-2 * Real.sin (((k : ℝ) * Real.pi * x + (k : ℝ) * Real.pi * y) / 2) *
        Real.sin (((k : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * y) / 2)| =
        2 * |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)| *
          |Real.sin (((k : ℝ) * Real.pi * (x - y)) / 2)| := by
      rw [show ((k : ℝ) * Real.pi * x + (k : ℝ) * Real.pi * y) / 2 =
            (k : ℝ) * Real.pi * (x + y) / 2 by ring,
          show ((k : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * y) / 2 =
            (k : ℝ) * Real.pi * (x - y) / 2 by ring,
          abs_mul, abs_mul, abs_neg, abs_two]
    rw [h1]
    have hs1 : |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)| ≤
        ((k : ℝ) * Real.pi) * |x + y| / 2 := by
      calc |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)|
          ≤ |((k : ℝ) * Real.pi * (x + y)) / 2| := Real.abs_sin_le_abs
        _ = (k : ℝ) * Real.pi * |x + y| / 2 := by
            rw [abs_div, abs_mul, abs_of_nonneg (by positivity), abs_two]
    have hs2 : |Real.sin (((k : ℝ) * Real.pi * (x - y)) / 2)| ≤
        ((k : ℝ) * Real.pi) * |x - y| / 2 := by
      calc |Real.sin (((k : ℝ) * Real.pi * (x - y)) / 2)|
          ≤ |((k : ℝ) * Real.pi * (x - y)) / 2| := Real.abs_sin_le_abs
        _ = (k : ℝ) * Real.pi * |x - y| / 2 := by
            rw [abs_div, abs_mul, abs_of_nonneg (by positivity), abs_two]
    have hprod : 2 * |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)| *
        |Real.sin (((k : ℝ) * Real.pi * (x - y)) / 2)| ≤
        2 * (((k : ℝ) * Real.pi) * |x + y| / 2) * (((k : ℝ) * Real.pi) * |x - y| / 2) := by
      have h12 : 2 * |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)| ≤
          2 * (((k : ℝ) * Real.pi) * |x + y| / 2) :=
        mul_le_mul_of_nonneg_left hs1 (by norm_num)
      have hnn : 0 ≤ 2 * (((k : ℝ) * Real.pi) * |x + y| / 2) :=
        mul_nonneg (by norm_num)
          (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (le_of_lt Real.pi_pos)) (abs_nonneg _))
            (by norm_num))
      exact mul_le_mul h12 hs2 (abs_nonneg _) hnn
    calc Real.sqrt 2 * (2 * |Real.sin (((k : ℝ) * Real.pi * (x + y)) / 2)| *
            |Real.sin (((k : ℝ) * Real.pi * (x - y)) / 2)|)
        ≤ Real.sqrt 2 * (2 * (((k : ℝ) * Real.pi) * |x + y| / 2) *
            (((k : ℝ) * Real.pi) * |x - y| / 2)) :=
          mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * |x + y| * |x - y| := by ring

/-- Elementary cosine Taylor inequality `0 ≤ θ^2 / 2 - (1 - cos θ) ≤ θ^4 / 24`. -/
theorem one_sub_cos_approx (θ : ℝ) :
    0 ≤ θ ^ 2 / 2 - (1 - Real.cos θ) ∧ θ ^ 2 / 2 - (1 - Real.cos θ) ≤ θ ^ 4 / 24 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ t ^ 2 / 2 - (1 - Real.cos t) ∧ t ^ 2 / 2 - (1 - Real.cos t) ≤ t ^ 4 / 24 := by
    intro t ht
    -- f2(x) = x^2 / 2 - (1 - cos x) has f2(0) = 0 and f2'(x) = x - sin x ≥ 0 on [0, ∞)
    let f2 : ℝ → ℝ := fun x => x ^ 2 / 2 - (1 - Real.cos x)
    have hf2_deriv : ∀ x, HasDerivAt f2 (x - Real.sin x) x := fun x => by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        convert this using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin x) x := by
        have := (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
        convert this using 1; ring
      exact h1.sub h2
    have hf2_mono : MonotoneOn f2 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf2_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf2_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf2_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          linarith [Real.sin_le hx0])
    have h1 : 0 ≤ f2 t := by
      have := hf2_mono (le_refl (0 : ℝ)) ht ht
      simpa [f2] using this
    -- f1(x) = x^3 / 6 - x + sin x has f1(0) = 0 and f1'(x) = f2(x) ≥ 0 on [0, ∞)
    let f1 : ℝ → ℝ := fun x => x ^ 3 / 6 - x + Real.sin x
    have hf1_deriv : ∀ x, HasDerivAt f1 (f2 x) x := fun x => by
      have ha : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        have := (hasDerivAt_pow 3 x).div_const 6
        convert this using 1; ring
      have hb : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have hc : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
      convert (ha.sub hb).add hc using 1
      simp [f2]; ring
    have hf1_mono : MonotoneOn f1 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf1_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf1_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf1_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have := hf2_mono (le_refl (0 : ℝ)) hx0 hx0
          simpa [f2] using this)
    -- f0(x) = x^4 / 24 - f2(x) has f0(0) = 0 and f0'(x) = f1(x) ≥ 0 on [0, ∞)
    let f0 : ℝ → ℝ := fun x => x ^ 4 / 24 - f2 x
    have hf0_deriv : ∀ x, HasDerivAt f0 (f1 x) x := fun x => by
      have ha : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (x ^ 3 / 6) x := by
        have := (hasDerivAt_pow 4 x).div_const 24
        convert this using 1; ring
      convert ha.sub (hf2_deriv x) using 1
      simp [f1]; ring
    have hf0_mono : MonotoneOn f0 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hf0_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hf0_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hf0_deriv x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have := hf1_mono (le_refl (0 : ℝ)) hx0 hx0
          simpa [f1] using this)
    have h2 : 0 ≤ f0 t := by
      have := hf0_mono (le_refl (0 : ℝ)) ht ht
      simpa [f0, f2] using this
    exact ⟨h1, by simp [f0, f2] at h2; linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · exact hnonneg θ hθ
  · have h := hnonneg (-θ) (neg_nonneg.mpr hθ)
    rw [Real.cos_neg, show (-θ) ^ 2 = θ ^ 2 by ring, show (-θ) ^ 4 = θ ^ 4 by ring] at h
    exact h

/-! ### Taylor residual bound for `A_ext` -/

/-- Pointwise Taylor remainder `A_ext u_k - D_a (k π)^2 u_k`. -/
def taylorErr (m n k : ℕ) (z : Box m n) : ℝ :=
  A_ext m n k z - D_a m z.1.val * ((k : ℝ) * Real.pi) ^ 2 * testFn m n k z

theorem abs_taylorErr_le (m n k : ℕ) (z : Box m n) :
    |taylorErr m n k z| ≤ ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 := by
  unfold taylorErr A_ext D_a testFn
  rw [modeFn_second_diff, modeFn_second_diff]
  set θ1 : ℝ := (k : ℝ) * Real.pi * (1 / N n)
  set θ2 : ℝ := (k : ℝ) * Real.pi * (1 / (2 * N n))
  have hN : N n ≠ 0 := ne_of_gt (N_pos n)
  have hθ1_sq : (N n) ^ 2 * θ1 ^ 2 = ((k : ℝ) * Real.pi) ^ 2 := by
    simp only [θ1]; field_simp [hN]
  have hθ2_sq : (N n) ^ 2 * θ2 ^ 2 = ((k : ℝ) * Real.pi) ^ 2 / 4 := by
    simp only [θ2]; field_simp [hN]; ring
  have hrew :
      p * (N n) ^ 2 *
        (2 * (1 - Real.cos θ1) * modeFn k (coord m n z.1.val z.2.val) +
          (labelDeg m z.1.val : ℝ) * (2 * (1 - Real.cos θ2) * modeFn k (coord m n z.1.val z.2.val))) -
      p * (1 + (labelDeg m z.1.val : ℝ) / 4) * ((k : ℝ) * Real.pi) ^ 2 *
        modeFn k (coord m n z.1.val z.2.val) =
      -(p * (N n) ^ 2 *
        (2 * (θ1 ^ 2 / 2 - (1 - Real.cos θ1)) +
          (labelDeg m z.1.val : ℝ) * (2 * (θ2 ^ 2 / 2 - (1 - Real.cos θ2))))) *
        modeFn k (coord m n z.1.val z.2.val) := by
    have hA : p * (1 + (labelDeg m z.1.val : ℝ) / 4) * ((k : ℝ) * Real.pi) ^ 2 =
        p * (N n) ^ 2 * (θ1 ^ 2 + (labelDeg m z.1.val : ℝ) * θ2 ^ 2) := by
      simp only [θ1, θ2]; field_simp [hN]; ring
    rw [hA]; ring
  rw [hrew, abs_mul, abs_neg]
  have ha1 := one_sub_cos_approx θ1
  have ha2 := one_sub_cos_approx θ2
  have hdeg0 : (0 : ℝ) ≤ (labelDeg m z.1.val : ℝ) := Nat.cast_nonneg _
  have hdeg2 : (labelDeg m z.1.val : ℝ) ≤ 2 := by exact_mod_cast labelDeg_le_two m z.1.val
  have hp0 : (0 : ℝ) ≤ p := by unfold p; norm_num
  have hinner_nonneg : 0 ≤ p * (N n) ^ 2 *
      (2 * (θ1 ^ 2 / 2 - (1 - Real.cos θ1)) +
        (labelDeg m z.1.val : ℝ) * (2 * (θ2 ^ 2 / 2 - (1 - Real.cos θ2)))) := by
    refine mul_nonneg (mul_nonneg hp0 (sq_nonneg _)) ?_
    exact add_nonneg (by linarith [ha1.1]) (mul_nonneg hdeg0 (by linarith [ha2.1]))
  rw [abs_of_nonneg hinner_nonneg]
  have hbound : p * (N n) ^ 2 *
      (2 * (θ1 ^ 2 / 2 - (1 - Real.cos θ1)) +
        (labelDeg m z.1.val : ℝ) * (2 * (θ2 ^ 2 / 2 - (1 - Real.cos θ2)))) ≤
      p * (N n) ^ 2 * (2 * (θ1 ^ 4 / 24) + 2 * (2 * (θ2 ^ 4 / 24))) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp0 (sq_nonneg _))
    refine add_le_add (by linarith [ha1.2]) ?_
    exact mul_le_mul hdeg2 (by linarith [ha2.2]) (by linarith [ha2.1]) (by norm_num)
  have hsimp : p * (N n) ^ 2 * (2 * (θ1 ^ 4 / 24) + 2 * (2 * (θ2 ^ 4 / 24))) =
      (3 / 384 : ℝ) * (((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2) := by
    simp only [θ1, θ2, p]
    field_simp [hN]
    ring
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc p * (N n) ^ 2 *
        (2 * (θ1 ^ 2 / 2 - (1 - Real.cos θ1)) +
          (labelDeg m z.1.val : ℝ) * (2 * (θ2 ^ 2 / 2 - (1 - Real.cos θ2)))) *
        |modeFn k (coord m n z.1.val z.2.val)|
      ≤ ((3 / 384 : ℝ) * (((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2)) * Real.sqrt 2 :=
        mul_le_mul (hsimp ▸ hbound) (abs_modeFn_le k _) (abs_nonneg _) (by positivity)
    _ ≤ ((3 / 384 : ℝ) * (((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
    _ ≤ ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 := by
        have : 0 ≤ ((k : ℝ) * Real.pi) ^ 4 / (N n) ^ 2 := by positivity
        linarith

/-! ### Exact cancellation and pointwise bounds at both ends -/

theorem b_rev (m : ℕ) (a : Fin (m + 1)) :
    b m (Fin.rev a).val = -b m a.val := by
  unfold b
  rw [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
  have hle : a.val ≤ m := Nat.le_of_lt_succ a.isLt
  rw [Nat.cast_sub hle]; ring

theorem b_rev_short (m : ℕ) (a : Fin m) :
    b m (Fin.rev a).val = -1 / 2 - b m a.val := by
  unfold b
  rw [Fin.val_rev]
  have hle : a.val + 1 ≤ m := a.isLt
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; ring

theorem coord_rev_end (m n : ℕ) (a : Fin (m + 1)) :
    coord m n (Fin.rev a).val n = 1 - coord m n a.val 0 := by
  unfold coord N
  rw [b_rev]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN]
  ring

theorem L_right_rev (m n k : ℕ) (d : ℝ) (a : Fin (m + 1)) :
    L_right m n k d (Fin.rev a) = (-1 : ℝ) ^ k * L_left m n k d a := by
  unfold L_right L_left
  rw [coord_rev_end,
    show 1 - coord m n a.val 0 + d / N n = 1 - (coord m n a.val 0 - d / N n) by ring,
    modeFn_one_sub, modeFn_one_sub]
  ring

/-- Right-end residual equals `(-1)^k` times the reflected left-end residual. -/
theorem r_right_rev (m n k : ℕ) (a : Fin (m + 1)) :
    r_right m n k (Fin.rev a) = (-1 : ℝ) ^ k * r_left m n k a := by
  unfold r_right r_left
  rw [L_right_rev, L_right_rev]
  have hiff : 0 < (Fin.rev a).val ↔ a.val < m := by
    rw [Fin.val_rev]; have := a.isLt; omega
  simp only [hiff]
  split_ifs <;> ring

theorem L_left_one_rev (m n k : ℕ) (a : Fin (m + 1)) :
    L_left m n k 1 (Fin.rev a) = -L_left m n k 1 a := by
  unfold L_left
  have h1 : coord m n (Fin.rev a).val 0 = -(coord m n a.val 0 - 1 / N n) := by
    unfold coord; rw [b_rev]; ring
  have h2 : coord m n (Fin.rev a).val 0 - 1 / N n = -coord m n a.val 0 := by
    unfold coord; rw [b_rev]; ring
  rw [h2, h1, modeFn_even, modeFn_even]
  ring

theorem L_left_half_rev (m n k : ℕ) (a : Fin m) :
    L_left m n k (1 / 2) (Fin.rev a).castSucc = -L_left m n k (1 / 2) a.castSucc := by
  unfold L_left
  simp only [Fin.val_castSucc]
  have h1 : coord m n (Fin.rev a).val 0 = -(coord m n a.val 0 - (1 / 2) / N n) := by
    unfold coord; rw [b_rev_short]; ring
  have h2 : coord m n (Fin.rev a).val 0 - (1 / 2) / N n = -coord m n a.val 0 := by
    unfold coord; rw [b_rev_short]; ring
  rw [h2, h1, modeFn_even, modeFn_even]
  ring

/-- Explicit check for `m = 1`: the single `a < m` term `L_{1/2}(0)` vanishes identically. -/
theorem L_left_half_zero_of_one (n k : ℕ) :
    L_left 1 n k (1 / 2) 0 = 0 := by
  have h := L_left_half_rev 1 n k 0
  have hrev : (Fin.rev (0 : Fin 1)).castSucc = (0 : Fin 2) := by decide
  rw [hrev, Fin.castSucc_zero] at h
  linarith

/-- Exact cancellation at the left end: `∑_a r_left a = 0` (for all `m, n, k : ℕ`). -/
theorem sum_r_left (m n k : ℕ) :
    ∑ a : Fin (m + 1), r_left m n k a = 0 := by
  unfold r_left
  rw [← mul_sum, sum_add_distrib]
  have s1 : ∑ a : Fin (m + 1), L_left m n k 1 a = 0 := by
    have hrev : ∑ a : Fin (m + 1), L_left m n k 1 (Fin.rev a) =
        ∑ a : Fin (m + 1), L_left m n k 1 a :=
      Equiv.sum_comp Fin.revPerm (fun a => L_left m n k 1 a)
    simp_rw [L_left_one_rev, sum_neg_distrib] at hrev
    linarith
  have s2 : ∑ a : Fin (m + 1), (if a.val < m then L_left m n k (1 / 2) a else 0) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_self_iff_false, ite_false,
      add_zero]
    have hrev : ∑ a : Fin m, L_left m n k (1 / 2) (Fin.rev a).castSucc =
        ∑ a : Fin m, L_left m n k (1 / 2) a.castSucc :=
      Equiv.sum_comp Fin.revPerm (fun a : Fin m => L_left m n k (1 / 2) a.castSucc)
    simp_rw [L_left_half_rev, sum_neg_distrib] at hrev
    linarith
  rw [s1, s2, add_zero, mul_zero]

/-- Exact cancellation at the right end: `∑_a r_right a = 0` (for all `m, n, k : ℕ`). -/
theorem sum_r_right (m n k : ℕ) :
    ∑ a : Fin (m + 1), r_right m n k a = 0 := by
  have hrev : ∑ a : Fin (m + 1), r_right m n k (Fin.rev a) =
      ∑ a : Fin (m + 1), r_right m n k a :=
    Equiv.sum_comp Fin.revPerm (fun a => r_right m n k a)
  rw [← hrev]
  simp_rw [r_right_rev, ← mul_sum, sum_r_left, mul_zero]

theorem abs_L_left_le (m n k : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (a : Fin (m + 1)) :
    |L_left m n k d a| ≤
    (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * d * h m / (N n) ^ 2 := by
  unfold L_left
  have hq := abs_modeFn_sub_le_quad k (coord m n a.val 0) (coord m n a.val 0 - d / N n)
  have hdiff : |coord m n a.val 0 - (coord m n a.val 0 - d / N n)| = d / N n := by
    rw [sub_sub_cancel, abs_of_nonneg (div_nonneg hd0 (le_of_lt (N_pos n)))]
  have hsum : |coord m n a.val 0 + (coord m n a.val 0 - d / N n)| ≤ h m / N n := by
    have heq : coord m n a.val 0 + (coord m n a.val 0 - d / N n) =
        ((1 - d) + ((a.val : ℝ) - (m : ℝ) / 2)) / N n := by
      unfold coord b; ring
    rw [heq, abs_div, abs_of_pos (N_pos n)]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (N_pos n))
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have ham : (a.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    have hab : |(a.val : ℝ) - (m : ℝ) / 2| ≤ (m : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_abs : |1 - d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold h
    calc |(1 - d) + ((a.val : ℝ) - (m : ℝ) / 2)|
        ≤ |1 - d| + |(a.val : ℝ) - (m : ℝ) / 2| := abs_add_le _ _
      _ ≤ 1 + (m : ℝ) / 2 := add_le_add hd_abs hab
      _ ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hdiff] at hq
  calc |modeFn k (coord m n a.val 0) - modeFn k (coord m n a.val 0 - d / N n)|
      ≤ (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 *
          |coord m n a.val 0 + (coord m n a.val 0 - d / N n)| * (d / N n) := hq
    _ ≤ (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * (h m / N n) * (d / N n) := by
        have hdN : 0 ≤ d / N n := div_nonneg hd0 (le_of_lt (N_pos n))
        gcongr
    _ = (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * d * h m / (N n) ^ 2 := by ring

/-- Pointwise bound on left-end residual `|r_left a| ≤ (1/8) (k π)^2 h`. -/
theorem abs_r_left_le (m n k : ℕ) (a : Fin (m + 1)) :
    |r_left m n k a| ≤ (1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by
  unfold r_left
  have hpN : 0 ≤ p * (N n) ^ 2 := by unfold p; positivity
  rw [abs_mul, abs_of_nonneg hpN]
  have h1 := abs_L_left_le m n k (d := 1) (by norm_num) (by norm_num) a
  have h2 : |if a.val < m then L_left m n k (1 / 2) a else 0| ≤
      (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * (1 / 2) * h m / (N n) ^ 2 := by
    split_ifs
    · exact abs_L_left_le m n k (d := 1 / 2) (by norm_num) (by norm_num) a
    · rw [abs_zero]; have := h_pos m; positivity
  have hN : N n ≠ 0 := ne_of_gt (N_pos n)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc p * (N n) ^ 2 * |L_left m n k 1 a + if a.val < m then L_left m n k (1 / 2) a else 0|
      ≤ p * (N n) ^ 2 *
          (|L_left m n k 1 a| + |if a.val < m then L_left m n k (1 / 2) a else 0|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hpN
    _ ≤ p * (N n) ^ 2 *
          ((Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * 1 * h m / (N n) ^ 2 +
            (Real.sqrt 2 / 2) * ((k : ℝ) * Real.pi) ^ 2 * (1 / 2) * h m / (N n) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hpN
    _ = (Real.sqrt 2 / 16) * ((k : ℝ) * Real.pi) ^ 2 * h m := by
        unfold p; field_simp [hN]; ring
    _ ≤ (2 / 16 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by
        have := h_pos m
        gcongr
    _ = (1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by ring

/-- Pointwise bound on right-end residual `|r_right a| ≤ (1/8) (k π)^2 h`. -/
theorem abs_r_right_le (m n k : ℕ) (a : Fin (m + 1)) :
    |r_right m n k a| ≤ (1 / 8 : ℝ) * ((k : ℝ) * Real.pi) ^ 2 * h m := by
  have hrev : r_right m n k a = (-1 : ℝ) ^ k * r_left m n k (Fin.rev a) := by
    simpa [Fin.rev_rev] using r_right_rev m n k (Fin.rev a)
  rw [hrev, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_r_left_le m n k (Fin.rev a)

end
end ReflectedFiber.Applications.StripResidual
