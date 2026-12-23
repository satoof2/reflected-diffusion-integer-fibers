import ReflectedFiber.Applications.Interval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The first two modes next to the midpoint: bounds at finite size

`paper/spectra.tex`, section "A prescribed start one site off center". The interval is `0, …, n`
with `n = k + 1`, and the start is `n / 2 + 1`. All bounds hold for every `k`, or from an explicit
`k` on; they do not need `n` to be even.

* `rate_le`: the eigenvalue of the mode `m` is at most `exp (-(π² / 4) m² / (n + 1)²)`.
* `two_modes_le_tv`: the lower bounds for the distance from the modes one and two.
* `tv_start_le`: the upper bound, with the remaining sum compared to a geometric series.
* `mixTimeFrom_start_le`, `le_mixTimeFrom_start_second`: the bounds for the mixing time.
-/

open Finset Matrix ReflectedFiber.Test ReflectedFiber.Prescribed

namespace ReflectedFiber.Applications.TwoModes

open ReflectedFiber.Applications.Interval

noncomputable section

/-- The first positive eigenvalue `π² / 4` of the limit. -/
def beta : ℝ := Real.pi ^ 2 / 4

theorem beta_pos : 0 < beta := by unfold beta; positivity

/-! ### Eigenvalues -/

theorem cos_le_exp {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 2) :
    Real.cos u ≤ Real.exp (-(u ^ 2 / 2)) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.cos x * Real.exp (x ^ 2 / 2))
      (Real.exp (x ^ 2 / 2) * (x * Real.cos x - Real.sin x)) x := fun x => by
    have h := (Real.hasDerivAt_cos x).mul (((hasDerivAt_pow 2 x).div_const 2).exp)
    convert h using 1
    push_cast
    ring
  have ha : AntitoneOn (fun x => Real.cos x * Real.exp (x ^ 2 / 2)) (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have ht := Real.le_tan hx.1.le hx.2
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h := ha ⟨le_rfl, h0.trans h1⟩ ⟨h0, h1⟩ h0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h

/-- The eigenvalue of the mode `m` is `cos² (m π / (2 (n + 1)))`. -/
theorem rate_eq (k m : ℕ) : rate k m = Real.cos (m * Real.pi / (2 * (k + 2))) ^ 2 := by
  rw [Real.cos_sq, rate, show 2 * (m * Real.pi / (2 * ((k : ℝ) + 2))) = m * Real.pi / (k + 2) by
    field_simp]
  ring

theorem rate_nonneg (k m : ℕ) : 0 ≤ rate k m := by rw [rate_eq]; positivity

theorem rate_le {k m : ℕ} (hm : m ≤ k + 2) :
    rate k m ≤ Real.exp (-(beta * m ^ 2 / (k + 2) ^ 2)) := by
  have hm' : (m : ℝ) ≤ k + 2 := by exact_mod_cast hm
  have h1 : (m : ℝ) * Real.pi / (2 * (k + 2)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [mul_le_mul_of_nonneg_right hm' Real.pi_pos.le]
  have h0 : 0 ≤ (m : ℝ) * Real.pi / (2 * (k + 2)) := by positivity
  have hc : 0 ≤ Real.cos (m * Real.pi / (2 * (k + 2))) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1
  rw [rate_eq]
  refine (pow_le_pow_left₀ hc (cos_le_exp h0 h1) 2).trans_eq ?_
  rw [← Real.exp_nat_mul, beta]
  congr 1
  push_cast
  field_simp
  ring

theorem rate_two_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rate k 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [rate_eq]
  refine pow_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) 2
  · have : (0 : ℝ) ≤ (2 : ℕ) * Real.pi / (2 * (k + 2)) := by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]
    push_cast
    nlinarith [Real.pi_pos]

theorem rate_two_lt_one (k : ℕ) : rate k 2 < 1 := by
  have h : Real.cos ((2 : ℕ) * Real.pi / (k + 2)) < Real.cos 0 := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_nonneg Real.pi_pos.le (k.cast_nonneg (α := ℝ))]
  rw [Real.cos_zero] at h
  unfold rate
  linarith

/-! ### Amplitudes at the start -/

theorem wave_one (k : ℕ) (z : segFamily.State k) : wave k 1 z = mode k (idx z) := by
  unfold wave cosine mode
  congr 1
  push_cast
  field_simp

theorem wave_two (k : ℕ) (z : segFamily.State k) : wave k 2 z = 2 * wave k 1 z ^ 2 - 1 := by
  unfold wave cosine
  rw [← Real.cos_two_mul]
  congr 1
  push_cast
  ring

theorem abs_wave_le (k m : ℕ) (z : segFamily.State k) : |wave k m z| ≤ 1 := Real.abs_cos_le_one _

/-- The amplitude of the first mode at the start is at most `π / (n + 1)`. -/
theorem abs_wave_one_start_le (k : ℕ) : |wave k 1 (start k)| ≤ Real.pi / (k + 2) := by
  have hN : (0 : ℝ) < k + 2 := by positivity
  set i := (k + 1) / 2 + 1 with hi
  have h1 : (k : ℝ) + 3 ≤ 2 * i + 1 := by exact_mod_cast (show k + 3 ≤ 2 * i + 1 by omega)
  have h2 : 2 * (i : ℝ) + 1 ≤ k + 4 := by exact_mod_cast (show 2 * i + 1 ≤ k + 4 by omega)
  have e : wave k 1 (start k) = -Real.sin (Real.pi * ((2 * i + 1 - (k + 2)) / (2 * (k + 2)))) := by
    have e0 : idx (start k) = (i : ℤ) := idx_st _ _ _
    rw [wave_one, e0, mode, ← Real.cos_add_pi_div_two, Int.cast_natCast]
    congr 1
    field_simp
    ring
  have h3 : 0 ≤ Real.pi * ((2 * (i : ℝ) + 1 - (k + 2)) / (2 * (k + 2))) :=
    mul_nonneg Real.pi_pos.le (div_nonneg (by linarith) (by positivity))
  rw [e, abs_neg]
  refine (Real.abs_sin_le_abs).trans ?_
  rw [abs_of_nonneg h3, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le hN.le)]

/-- The amplitude of the second mode at the start tends to one. -/
theorem le_abs_wave_two_start (k : ℕ) :
    1 - 2 * (Real.pi / (k + 2)) ^ 2 ≤ |wave k 2 (start k)| := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_wave_one_start_le k) 2
  rw [sq_abs] at h
  rw [wave_two]
  exact le_trans (by linarith) (neg_le_abs _)

theorem half_le_abs_wave_two_start {k : ℕ} (hk : 5 ≤ k) : 1 / 2 ≤ |wave k 2 (start k)| := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have h : Real.pi / (k + 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith [Real.pi_lt_d2]
  refine le_trans ?_ (le_abs_wave_two_start k)
  nlinarith [sq_nonneg (Real.pi / ((k : ℝ) + 2)), show 0 ≤ Real.pi / ((k : ℝ) + 2) by positivity]

/-! ### The distance -/

/-- **The lower bounds from the first two modes.** -/
theorem two_modes_le_tv (k l : ℕ) :
    max (rate k 1 ^ l * |wave k 1 (start k)|) (rate k 2 ^ l * |wave k 2 (start k)|) ≤
      2 * segFamily.tv k l (start k) := by
  have h (m : ℕ) (hm : rate k m ≠ 1) :
      rate k m ^ l * |wave k m (start k)| ≤ 2 * segFamily.tv k l (start k) := by
    have := abs_eigen_le_tv (f := wave k m) (cosine_eigen k m) hm (abs_wave_le k m) l (start k)
    change |rate k m| ^ l * _ ≤ _ at this
    rwa [abs_of_nonneg (rate_nonneg k m)] at this
  refine max_le (h 1 ?_) (h 2 (rate_two_lt_one k).ne)
  have : rate k 1 = lam k := by simp [rate, lam]
  rw [this]
  exact (lam_lt_one k).ne

/-- Absolute values in the cosine expansion, for every start. -/
theorem tv_le_sum (k l : ℕ) (z : segFamily.State k) : segFamily.tv k l z ≤
    ∑ m ∈ range (k + 1), rate k (m + 1) ^ l * |wave k (m + 1) z| := by
  have hc : (0 : ℝ) < segFamily.card k := Nat.cast_pos.2 (segFamily.card_pos k)
  have hd (w) : |segFamily.density k l z w - 1| ≤
      2 * ∑ m ∈ range (k + 1), rate k (m + 1) ^ l * |wave k (m + 1) z| := by
    have e : segFamily.density k l z w - 1 = ∑ m ∈ range (k + 1),
        2 * rate k (m + 1) ^ l * wave k (m + 1) z * wave k (m + 1) w := by
      rw [FiberFamily.density, card_seg, Nat.cast_add, Nat.cast_ofNat, density,
        Fin.sum_univ_succ, Finset.sum_range]
      norm_num [rate, wave, cosine]
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (pow_nonneg (rate_nonneg _ _) l)),
      ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg two_pos.le
      (pow_nonneg (rate_nonneg _ _) l)) (abs_nonneg _)) (abs_wave_le _ _ _)
  have h := Finset.sum_le_sum fun w (_ : w ∈ univ) => hd w
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Profile.tv_eq]
  have h2 := mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le
  change _ ≤ (segFamily.card k : ℝ)⁻¹ * ((segFamily.card k : ℝ) * _) at h2
  rw [inv_mul_cancel_left₀ hc.ne'] at h2
  linarith

/-- **The upper bound.** With `x = exp (-β l / (n + 1)²)` the first mode contributes `π x / (n + 1)`
and all others together at most `2 x⁴`. -/
theorem tv_start_le (k l : ℕ)
    (hx : Real.exp (-(beta * l / (k + 2) ^ 2)) ^ 4 ≤ 1 / 2) :
    segFamily.tv k l (start k) ≤
      Real.pi / (k + 2) * Real.exp (-(beta * l / (k + 2) ^ 2)) +
        2 * Real.exp (-(beta * l / (k + 2) ^ 2)) ^ 4 := by
  set x := Real.exp (-(beta * l / (k + 2) ^ 2)) with hxdef
  have hx0 : 0 < x := Real.exp_pos _
  have hs : 0 ≤ beta * l / ((k : ℝ) + 2) ^ 2 := by have := beta_pos; positivity
  have hp {m : ℕ} (hm : m ≤ k + 2) : rate k m ^ l ≤
      Real.exp (-(beta * l / (k + 2) ^ 2) * m ^ 2) := by
    refine (pow_le_pow_left₀ (rate_nonneg _ _) (rate_le hm) l).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine (tv_le_sum k l _).trans ?_
  rw [Finset.sum_range_succ', add_comm]
  refine add_le_add ?_ ?_
  · have h := hp (m := 1) (by omega)
    rw [Nat.cast_one, one_pow, mul_one] at h
    rw [mul_comm]
    exact mul_le_mul (abs_wave_one_start_le k) h (pow_nonneg (rate_nonneg _ _) l) (by positivity)
  · calc _ ≤ ∑ j ∈ range k, x ^ 4 * (1 / 2) ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          refine (mul_le_of_le_one_right (pow_nonneg (rate_nonneg _ _) l)
            (abs_wave_le _ _ _)).trans ((hp (by omega)).trans ?_)
          calc _ ≤ (x ^ 4) ^ (j + 1) := by
                rw [hxdef, ← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_comm ((_ : ℕ) : ℝ)]
                refine mul_le_mul_of_nonpos_left ?_ (by linarith)
                push_cast
                nlinarith [sq_nonneg (j : ℝ)]
            _ = x ^ 4 * (x ^ 4) ^ j := pow_succ' _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx j)
                (by positivity)
      _ = x ^ 4 * ∑ j ∈ range k, (1 / 2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ x ^ 4 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by positivity)
      _ = _ := mul_comm _ _

/-! ### The mixing time -/

/-- **Upper bound for the mixing time**, for every size and every accuracy. -/
theorem mixTimeFrom_start_le (k : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    (segFamily.mixTimeFrom k (start k) ε : ℝ) ≤ (k + 2) ^ 2 / beta *
      (max (Real.log (1 / ε) - Real.log (k + 2)) (Real.log (1 / ε) / 4) + 2) + 1 := by
  have hN : (0 : ℝ) < k + 2 := by positivity
  have hb := beta_pos
  set M := max (Real.log (1 / ε) - Real.log (k + 2)) (Real.log (1 / ε) / 4) with hM
  have hu : 0 ≤ Real.log (1 / ε) := Precision.log_one_div_nonneg h0 h1
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ Real.log (1 / ε) / 4).trans (le_max_right _ _)
  have hA : 0 ≤ ((k : ℝ) + 2) ^ 2 / beta * (M + 2) := by positivity
  set l := ⌈((k : ℝ) + 2) ^ 2 / beta * (M + 2)⌉₊ with hl
  have hl1 : M + 2 ≤ beta * l / (k + 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (((k : ℝ) + 2) ^ 2 / beta * (M + 2))) hb.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  set x := Real.exp (-(beta * l / (k + 2) ^ 2)) with hx
  have he : (7 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hx1 : x ≤ Real.exp (-M) * Real.exp (-2) := by
    rw [hx, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have he2 : Real.exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have he0 := Real.exp_pos (-2)
  have hm1 : Real.exp (-M) ≤ ε * (k + 2) := by
    rw [← Real.exp_log (mul_pos h0 hN), Real.exp_le_exp, Real.log_mul h0.ne' hN.ne']
    have := le_max_left (Real.log (1 / ε) - Real.log (k + 2)) (Real.log (1 / ε) / 4)
    rw [← hM] at this
    rw [one_div, Real.log_inv] at this
    linarith
  have hm2 : Real.exp (-M) ^ 4 ≤ ε := by
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log h0)
    have := le_max_right (Real.log (1 / ε) - Real.log (k + 2)) (Real.log (1 / ε) / 4)
    rw [← hM] at this
    rw [one_div, Real.log_inv] at this
    push_cast
    linarith
  have hx4 : x ^ 4 ≤ ε * (1 / 7) := by
    calc x ^ 4 ≤ (Real.exp (-M) * Real.exp (-2)) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le hx1 4
      _ = Real.exp (-M) ^ 4 * Real.exp (-2) ^ 4 := mul_pow _ _ _
      _ ≤ ε * (1 / 7) := mul_le_mul hm2 ((pow_le_of_le_one he0.le (by linarith)
          (by norm_num)).trans he2) (by positivity) h0.le
  have htv : segFamily.tv k l (start k) ≤ ε := by
    refine (tv_start_le k l (hx4.trans (by linarith))).trans ?_
    have h2 : Real.pi / (k + 2) * x ≤ Real.pi / 7 * ε := by
      calc _ ≤ Real.pi / (k + 2) * (ε * (k + 2) * (1 / 7)) :=
            mul_le_mul_of_nonneg_left (hx1.trans (mul_le_mul hm1 he2 he0.le (by positivity)))
              (by positivity)
        _ = _ := by field_simp
    have h3 := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le h0.le
    linarith
  refine (Nat.cast_le.2 (mixTimeFrom_le htv)).trans (Nat.ceil_lt_add_one hA).le

/-- **Lower bound from the second mode.** The one from the first mode is
`Prescribed.le_mixTimeFrom_start`. -/
theorem le_mixTimeFrom_start_second {k : ℕ} (hk : 5 ≤ k) {ε : ℝ} (h0 : 0 < ε) :
    Real.log (1 / ε) - Real.log 4 ≤
      -Real.log (rate k 2) * segFamily.mixTimeFrom k (start k) ε := by
  set T := segFamily.mixTimeFrom k (start k) ε
  have h1 : segFamily.tv k T (start k) ≤ ε :=
    Nat.sInf_mem (s := {i | segFamily.tv k i (start k) ≤ ε})
      (exists_tv_le (by rw [card_seg]; omega) (start k) h0)
  have h2 := (le_max_right _ _).trans (two_modes_le_tv k T)
  have hr := rate_two_pos (k := k) (by omega)
  have h3 := mul_le_mul_of_nonneg_left (half_le_abs_wave_two_start hk) (pow_nonneg hr.le T)
  have h4 : rate k 2 ^ T ≤ ε * 4 := by linarith
  have h5 := Real.log_le_log (pow_pos hr T) h4
  rw [Real.log_pow, Real.log_mul h0.ne' four_ne_zero] at h5
  rw [one_div, Real.log_inv]
  linarith

/-! ### Even `n`, as in the text -/

/-- For `n = 2 r + 2` the first cosine at `n / 2 + 1` has magnitude `sin (π / (n + 1))`. -/
theorem wave_one_start_even (r : ℕ) :
    wave (2 * r + 1) 1 (start (2 * r + 1)) = -Real.sin (Real.pi / ((2 * r + 2 : ℕ) + 1)) := by
  have e0 : idx (start (2 * r + 1)) = ((r + 2 : ℕ) : ℤ) := by
    rw [start, idx_st]; congr 1; omega
  rw [wave_one, e0, mode, ← Real.cos_add_pi_div_two]
  congr 1
  push_cast
  field_simp
  ring

/-- For `n = 2 r + 2` the first cosine vanishes at the exact center `n / 2`. -/
theorem wave_one_center_even (r : ℕ) :
    wave (2 * r + 1) 1 (st (2 * r + 1) (r + 1) (by omega)) = 0 := by
  rw [wave_one, idx_st, mode, ← Real.cos_pi_div_two]
  congr 1
  push_cast
  field_simp
  ring

end

end ReflectedFiber.Applications.TwoModes
