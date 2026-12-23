import ReflectedFiber.Applications.Interval
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The endpoint profile and its transverse crossing at one quarter (Chapter 54, Section 2)

`paper/strip.tex` lines 129–153.  With `q = e^{-π² u}`,
`G(q, y) = ∑_{k ≥ 1} q^{k²} cos(kπy)` and `d_*(u) = ∫₀¹ |G(q, y)| dy`.

The derivative of the integral is replaced by the finite difference inequality `prof_sub_ge`, so
neither differentiation under the integral nor the zero set of `G` enters.
-/

namespace ReflectedFiber.Applications.StripThreshold

open MeasureTheory intervalIntegral

noncomputable section

/-- `G(q, y) = ∑_{k ≥ 1} q^{k²} cos(kπy)`, summed over `k = j + 1`. -/
def G (q y : ℝ) : ℝ := ∑' j : ℕ, q ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * y)

/-- `I(q) = ∫₀¹ |G(q, y)| dy`. -/
def prof (q : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, |G q y|

/-- `q = e^{-π² u}`. -/
def qOf (u : ℝ) : ℝ := Real.exp (-(Real.pi ^ 2 * u))

/-- The endpoint profile `d_*(u)` of `paper/strip.tex`: 131. -/
def dStar (u : ℝ) : ℝ := prof (qOf u)

theorem qOf_pos (u : ℝ) : 0 < qOf u := Real.exp_pos _

theorem qOf_lt_one {u : ℝ} (hu : 0 < u) : qOf u < 1 := by
  unfold qOf
  rw [Real.exp_lt_one_iff]
  have := Real.pi_pos
  have : 0 < Real.pi ^ 2 * u := by positivity
  linarith

theorem qOf_anti {u v : ℝ} (h : u ≤ v) : qOf v ≤ qOf u := by
  unfold qOf
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h (sq_nonneg _)))

/-- `G` is the cosine series of the interval benchmark, whose clock has speed `1/4`. -/
theorem series_eq (u y : ℝ) : Interval.series (4 * u) y = G (qOf u) y := by
  unfold Interval.series G qOf
  refine tsum_congr fun j => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  · push_cast; ring
  · ring

/-! ### Summability -/

theorem pow_sq_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : ℕ) : q ^ ((j + 1) ^ 2) ≤ q ^ (j + 1) :=
  pow_le_pow_of_le_one h0 h1 (by nlinarith)

theorem summable_pow_sq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun j : ℕ => q ^ ((j + 1) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => pow_nonneg h0 _) (pow_sq_le h0 h1.le)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1))

theorem abs_term_le {q : ℝ} (h0 : 0 ≤ q) (n : ℕ) (x : ℝ) : |q ^ n * Real.cos x| ≤ q ^ n := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_of_le_one_right (pow_nonneg h0 _) (Real.abs_cos_le_one _)

theorem summable_term {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (y : ℝ) :
    Summable fun j : ℕ => q ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * y) :=
  Summable.of_norm_bounded (summable_pow_sq h0 h1) fun _ => abs_term_le h0 _ _

theorem continuous_G {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : Continuous (G q) := by
  unfold G
  exact continuous_tsum (fun j => by fun_prop) (summable_pow_sq h0 h1) fun j y => abs_term_le h0 _ _

theorem intervalIntegrable_abs_G {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (a b : ℝ) :
    IntervalIntegrable (fun y => |G q y|) volume a b :=
  (continuous_G h0 h1).abs.intervalIntegrable _ _

/-! ### Numerical bounds for `0 ≤ q ≤ 0.45` -/

/-- The terms from the third onward, `∑_{k ≥ 3} q^{k²} ≤ q⁹ / 0.99`. -/
theorem abs_G_sub_two_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.45) (y : ℝ) :
    |G q y - q * Real.cos (Real.pi * y) - q ^ 4 * Real.cos (2 * Real.pi * y)| ≤ q ^ 9 / 0.99 := by
  have hq1 : q < 1 := by linarith
  have hs := summable_term h0 hq1 y
  have hsplit : G q y - q * Real.cos (Real.pi * y) - q ^ 4 * Real.cos (2 * Real.pi * y) =
      ∑' j : ℕ, q ^ ((j + 2 + 1) ^ 2) * Real.cos ((((j + 2 : ℕ) : ℝ) + 1) * Real.pi * y) := by
    unfold G
    rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    ring
  have h6 : q ^ 6 ≤ 0.01 := (pow_le_pow_left₀ h0 h1 6).trans (by norm_num)
  have h60 : 0 ≤ q ^ 6 := pow_nonneg h0 _
  have hg := (hasSum_geometric_of_lt_one h60 (by linarith)).mul_left (q ^ 9)
  rw [hsplit]
  refine (tsum_of_norm_bounded (f := fun j : ℕ => q ^ ((j + 2 + 1) ^ 2) *
    Real.cos ((((j + 2 : ℕ) : ℝ) + 1) * Real.pi * y)) hg fun j => ?_).trans ?_
  · refine (abs_term_le h0 _ _).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one h0 hq1.le (by nlinarith)
  · rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)

/-- `S(q) ≤ q⁴ + q⁹/0.99` as a bound on `G(q, ·)` minus its first mode. -/
theorem abs_G_sub_one_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.45) (y : ℝ) :
    |G q y - q * Real.cos (Real.pi * y)| ≤ q ^ 4 + q ^ 9 / 0.99 := by
  have h := abs_le.mp (abs_G_sub_two_le h0 h1 y)
  have h' := abs_le.mp (abs_term_le h0 4 (2 * Real.pi * y))
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b ^ (n + 1) - a ^ (n + 1) ≤ (n + 1) * b ^ n * (b - a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := ha.trans hab
    have h1 : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have h2 := mul_le_mul_of_nonneg_left ih hb
    have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab)
    push_cast
    calc b ^ (n + 1 + 1) - a ^ (n + 1 + 1)
        = b * (b ^ (n + 1) - a ^ (n + 1)) + a ^ (n + 1) * (b - a) := by ring
      _ ≤ b * ((n + 1) * b ^ n * (b - a)) + b ^ (n + 1) * (b - a) := add_le_add h2 h3
      _ = _ := by ring

/-- The increment of all modes `k ≥ 2`; the constant bounds `S'(q) ≤ 4q³ + 9q⁸/0.96`. -/
theorem abs_tail_increment_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.45) (y : ℝ) :
    |(G b y - b * Real.cos (Real.pi * y)) - (G a y - a * Real.cos (Real.pi * y))| ≤
      0.381 * (b - a) := by
  have hb0 := ha.trans hab
  have hsa := summable_term ha (by linarith : a < 1) y
  have hsb := summable_term hb0 (by linarith : b < 1) y
  have hd := hsb.sub hsa
  have hsplit : (G b y - b * Real.cos (Real.pi * y)) - (G a y - a * Real.cos (Real.pi * y)) =
      (b ^ 4 - a ^ 4) * Real.cos (2 * Real.pi * y) +
      ∑' j : ℕ, (b ^ ((j + 2 + 1) ^ 2) - a ^ ((j + 2 + 1) ^ 2)) *
        Real.cos ((((j + 2 : ℕ) : ℝ) + 1) * Real.pi * y) := by
    have e : G b y - G a y = ∑' j : ℕ, (b ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * y) -
        a ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * y)) := (hsb.tsum_sub hsa).symm
    rw [← hd.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one] at e
    simp only [← sub_mul] at e
    norm_num at e ⊢
    linear_combination e
  have h6 : b ^ 6 ≤ 0.01 := (pow_le_pow_left₀ hb0 hb 6).trans (by norm_num)
  have h60 : 0 ≤ b ^ 6 := pow_nonneg hb0 _
  have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 4 * b ^ 6) (by linarith)).mul_left
    (9 * b ^ 8 * (b - a))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have htail := tsum_of_norm_bounded (f := fun j : ℕ => (b ^ ((j + 2 + 1) ^ 2) -
      a ^ ((j + 2 + 1) ^ 2)) * Real.cos ((((j + 2 : ℕ) : ℝ) + 1) * Real.pi * y)) hg fun j => by
    obtain ⟨n, hn⟩ : ∃ n, (j + 2 + 1) ^ 2 = n + 1 := ⟨(j + 2 + 1) ^ 2 - 1, by
      have : 0 < (j + 2 + 1) ^ 2 := by positivity
      omega⟩
    have hle : a ^ (n + 1) ≤ b ^ (n + 1) := pow_le_pow_left₀ ha hab _
    have hn8 : 8 + 6 * j ≤ n := by nlinarith
    have hcoef : ((n : ℝ) + 1) ≤ 9 * 4 ^ j := by
      have h2 : (j : ℝ) + 1 ≤ 2 ^ j := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := j))
      have e : ((n : ℝ) + 1) = ((j : ℝ) + 3) ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hn
        push_cast at this
        linarith
      have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e, h4]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      nlinarith
    rw [hn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    refine (mul_le_of_le_one_right (sub_nonneg.mpr hle) (Real.abs_cos_le_one _)).trans ?_
    refine (pow_sub_pow_le ha hab n).trans ?_
    have hp : b ^ n ≤ b ^ (8 + 6 * j) := pow_le_pow_of_le_one hb0 (by linarith) hn8
    calc ((n : ℝ) + 1) * b ^ n * (b - a) ≤ 9 * 4 ^ j * b ^ (8 + 6 * j) * (b - a) := by gcongr
      _ = 9 * b ^ 8 * (b - a) * (4 * b ^ 6) ^ j := by rw [mul_pow, ← pow_mul, pow_add]; ring
  have h4 := pow_sub_pow_le ha hab 3
  have h4' : 0 ≤ b ^ 4 - a ^ 4 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)
  have hb3 : b ^ 3 ≤ 0.45 ^ 3 := pow_le_pow_left₀ hb0 hb 3
  have hb8 : b ^ 8 ≤ 0.45 ^ 8 := pow_le_pow_left₀ hb0 hb 8
  have hinv : (1 - 4 * b ^ 6)⁻¹ ≤ 1 / 0.96 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hA : |(b ^ 4 - a ^ 4) * Real.cos (2 * Real.pi * y)| ≤ 4 * 0.45 ^ 3 * (b - a) := by
    rw [abs_mul, abs_of_nonneg h4']
    refine (mul_le_of_le_one_right h4' (Real.abs_cos_le_one _)).trans (h4.trans ?_)
    norm_num at hb3 ⊢
    nlinarith
  have hB : 9 * b ^ 8 * (b - a) * (1 - 4 * b ^ 6)⁻¹ ≤ 9 * 0.45 ^ 8 * (b - a) * (1 / 0.96) := by
    have : 0 ≤ (1 - 4 * b ^ 6)⁻¹ := inv_nonneg.mpr (by linarith)
    gcongr
  have hC := (add_le_add hA (htail.trans hB))
  refine hC.trans ?_
  norm_num
  nlinarith

/-! ### Two test integrals -/

theorem integral_cos_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ y in a..b, Real.cos (c * y) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos, smul_eq_mul]
  field_simp

/-- `∫₀¹ |cos πy| dy = 2/π`. -/
theorem integral_abs_cos : ∫ y in (0 : ℝ)..1, |Real.cos (Real.pi * y)| = 2 / Real.pi := by
  have hpi := Real.pi_pos
  have hc : Continuous fun y => |Real.cos (Real.pi * y)| := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), |Real.cos (Real.pi * y)| =
      ∫ y in (0 : ℝ)..(1 / 2), Real.cos (Real.pi * y) := by
    refine integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
  have h2 : ∫ y in (1 / 2 : ℝ)..1, |Real.cos (Real.pi * y)| =
      ∫ y in (1 / 2 : ℝ)..1, -Real.cos (Real.pi * y) := by
    refine integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [hy.1])
      (by nlinarith [hy.2]))
  rw [h1, h2, intervalIntegral.integral_neg, integral_cos_mul hpi.ne', integral_cos_mul hpi.ne',
    show Real.pi * (1 / 2) = Real.pi / 2 by ring]
  simp
  ring

/-- Testing against `sgn(cos πy)` removes the second mode (`paper/strip.tex`: 140–143). -/
theorem prof_ge {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.45) :
    2 * q / Real.pi - q ^ 9 / 0.99 ≤ prof q := by
  have hpi := Real.pi_pos
  have hq1 : q < 1 := by linarith
  have hG := intervalIntegrable_abs_G h0 hq1
  unfold prof
  rw [← integral_add_adjacent_intervals (hG 0 (1 / 2)) (hG (1 / 2) 1)]
  let f : ℝ → ℝ := fun y => q * Real.cos (Real.pi * y) + q ^ 4 * Real.cos (2 * Real.pi * y)
  have hf : Continuous f := by fun_prop
  have hint (a b : ℝ) : ∫ y in a..b, f y =
      q * ((Real.sin (Real.pi * b) - Real.sin (Real.pi * a)) / Real.pi) +
      q ^ 4 * ((Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)) / (2 * Real.pi)) := by
    unfold f
    rw [intervalIntegral.integral_add
        ((show Continuous fun y => q * Real.cos (Real.pi * y) by fun_prop).intervalIntegrable _ _)
        ((show Continuous fun y => q ^ 4 * Real.cos (2 * Real.pi * y) by
          fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul hpi.ne', integral_cos_mul (by positivity)]
  have hL : ∫ y in (0 : ℝ)..(1 / 2), (f y - q ^ 9 / 0.99) ≤ ∫ y in (0 : ℝ)..(1 / 2), |G q y| := by
    refine integral_mono (by norm_num) ((hf.sub continuous_const).intervalIntegrable _ _)
      (hG _ _) fun y => ?_
    have h := (abs_le.mp (abs_G_sub_two_le h0 h1 y)).1
    have := le_abs_self (G q y)
    simp only [f]; linarith
  have hR : ∫ y in (1 / 2 : ℝ)..1, (-f y - q ^ 9 / 0.99) ≤ ∫ y in (1 / 2 : ℝ)..1, |G q y| := by
    refine integral_mono (by norm_num) ((hf.neg.sub continuous_const).intervalIntegrable _ _)
      (hG _ _) fun y => ?_
    have h := (abs_le.mp (abs_G_sub_two_le h0 h1 y)).2
    have := neg_abs_le (G q y)
    simp only [f]; linarith
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), hint, intervalIntegral.integral_const] at hL
  rw [intervalIntegral.integral_sub
    ((show Continuous fun y => -f y from hf.neg).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_neg, hint,
    intervalIntegral.integral_const] at hR
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    at hL hR
  simp only [mul_zero, mul_one, Real.sin_zero, Real.sin_pi, Real.sin_two_pi, Real.sin_pi_div_two,
    smul_eq_mul] at hL hR
  have e : 2 * q / Real.pi = q * (1 / Real.pi) + q * (1 / Real.pi) := by ring
  rw [e]
  norm_num at hL hR ⊢
  have e' : -1 / Real.pi = -Real.pi⁻¹ := by ring
  rw [e'] at hR
  linarith

/-- The upper bound `I(q) ≤ 2q/π + S(q)`. -/
theorem prof_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.45) :
    prof q ≤ 2 * q / Real.pi + (q ^ 4 + q ^ 9 / 0.99) := by
  have hc : Continuous fun y => q * |Real.cos (Real.pi * y)| := by fun_prop
  have h : prof q ≤ ∫ y in (0 : ℝ)..1, (q * |Real.cos (Real.pi * y)| + (q ^ 4 + q ^ 9 / 0.99)) := by
    refine integral_mono (by norm_num) (intervalIntegrable_abs_G h0 (by linarith) _ _)
      ((hc.add continuous_const).intervalIntegrable _ _) fun y => ?_
    have h2 := abs_G_sub_one_le h0 h1 y
    have h3 := abs_sub_abs_le_abs_sub (G q y) (q * Real.cos (Real.pi * y))
    rw [abs_mul, abs_of_nonneg h0] at h3
    simp only; linarith
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_abs_cos, intervalIntegral.integral_const] at h
  refine h.trans_eq ?_
  simp; ring

/-- `I(0.35) < 0.239` (`paper/strip.tex`: 140). -/
theorem prof_035 : prof 0.35 < 0.239 := by
  have h := prof_le (q := 0.35) (by norm_num) (by norm_num)
  have hpi := Real.pi_gt_d4
  have : 2 * 0.35 / Real.pi < 0.2229 := by
    rw [div_lt_iff₀ Real.pi_pos]; norm_num at hpi ⊢; linarith
  norm_num at h this ⊢; linarith

/-- `I(0.45) > 0.285` (`paper/strip.tex`: 142). -/
theorem prof_045 : 0.285 < prof 0.45 := by
  have h := prof_ge (q := 0.45) (by norm_num) (by norm_num)
  have hpi := Real.pi_lt_d4
  have : 0.2864 < 2 * 0.45 / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; norm_num at hpi ⊢; linarith
  norm_num at h this ⊢; linarith

/-! ### Transversality -/

/-- The finite difference form of `I'(q) > 0` (`paper/strip.tex`: 145–152), with the explicit
lower bound `1/10` on `(0, 0.45]`. -/
theorem prof_sub_ge {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 0.45) :
    1 / 10 * (b - a) ≤ prof b - prof a := by
  have hpi := Real.pi_pos
  have ha1 : a ≤ 0.45 := hab.trans hb
  have hb0 : 0 < b := ha.trans_le hab
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  set c : ℝ := (b - a) / a with hc
  have hc0 : 0 ≤ c := div_nonneg hba ha.le
  have hca : c * a = b - a := div_mul_cancel₀ _ ha.ne'
  set S : ℝ := a ^ 4 + a ^ 9 / 0.99 with hS
  have hpt (y : ℝ) : (1 + c) * |G a y| - (0.381 * (b - a) + c * S) ≤ |G b y| := by
    have h1 := abs_tail_increment_le ha.le hab hb y
    have h2 := abs_G_sub_one_le ha.le ha1 y
    have h3 : |G b y - (1 + c) * G a y| ≤ 0.381 * (b - a) + c * S := by
      have e : G b y - (1 + c) * G a y =
          ((G b y - b * Real.cos (Real.pi * y)) - (G a y - a * Real.cos (Real.pi * y))) -
            c * (G a y - a * Real.cos (Real.pi * y)) := by
        linear_combination (Real.cos (Real.pi * y)) * (-hca)
      rw [e]
      refine (abs_sub _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_left h2 hc0
    have h4 := abs_sub_abs_le_abs_sub ((1 + c) * G a y) (G b y)
    rw [abs_sub_comm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + c)] at h4
    linarith
  have hG := (continuous_G ha.le (by linarith)).abs
  have hI : (1 + c) * prof a - (0.381 * (b - a) + c * S) ≤ prof b := by
    have h := integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      ((show Continuous fun y => (1 + c) * |G a y| - (0.381 * (b - a) + c * S) from
        (hG.const_mul (1 + c)).sub continuous_const).intervalIntegrable 0 1)
      (intervalIntegrable_abs_G hb0.le (by linarith) 0 1) hpt
    rw [intervalIntegral.integral_sub ((hG.const_mul _).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h
    simpa [prof] using h
  have hlow := prof_ge ha.le ha1
  have h3 : a ^ 3 ≤ 0.0912 := (pow_le_pow_left₀ ha.le ha1 3).trans (by norm_num)
  have h8 : a ^ 8 ≤ 0.0017 := (pow_le_pow_left₀ ha.le ha1 8).trans (by norm_num)
  have hpi' : 0.636 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ hpi]; have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  -- `I(a) - S(a) ≥ 0.5 a`
  have hkey : 0.5 * a ≤ prof a - S := by
    have e1 : a ^ 4 = a ^ 3 * a := by ring
    have e2 : a ^ 9 = a ^ 8 * a := by ring
    have e3 : 2 * a / Real.pi = 2 / Real.pi * a := by ring
    have i1 := mul_le_mul_of_nonneg_right h3 ha.le
    have i2 := mul_le_mul_of_nonneg_right h8 ha.le
    have i3 := mul_le_mul_of_nonneg_right hpi' ha.le
    rw [e3, e2] at hlow
    rw [hS, e1, e2]
    norm_num at *
    linarith
  have h5 := mul_le_mul_of_nonneg_left hkey hc0
  have e5 : c * (0.5 * a) = 0.5 * (b - a) := by linear_combination 0.5 * hca
  rw [e5] at h5
  norm_num at *
  linarith

/-- Lipschitz upper bound, used only for the intermediate value theorem. -/
theorem prof_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.45) :
    prof b - prof a ≤ 2 * (b - a) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hA := intervalIntegrable_abs_G ha (by linarith) 0 1
  have hB := intervalIntegrable_abs_G (ha.trans hab) (by linarith) 0 1
  unfold prof
  rw [← intervalIntegral.integral_sub hB hA]
  have h := integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1) (hB.sub hA)
    ((continuous_const (y := 2 * (b - a))).intervalIntegrable 0 1) fun y => by
      have h1 := abs_tail_increment_le ha hab hb y
      have h2 := abs_sub_abs_le_abs_sub (G b y) (G a y)
      have h3 : |(b - a) * Real.cos (Real.pi * y)| ≤ b - a := by
        rw [abs_mul, abs_of_nonneg hba]
        exact mul_le_of_le_one_right hba (Real.abs_cos_le_one _)
      have h4 : |G b y - G a y| ≤ 0.381 * (b - a) + (b - a) := by
        refine le_trans ?_ (add_le_add h1 h3)
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
      simp only
      norm_num at h4 ⊢
      linarith
  simpa using h

/-- The crossing lies in `0.35 < q < 0.45`. -/
theorem exists_crossing : ∃ q : ℝ, 0.35 < q ∧ q < 0.45 ∧ prof q = 1 / 4 := by
  have hcont : ContinuousOn prof (Set.Icc 0.35 0.45) := by
    refine (LipschitzOnWith.of_le_add_mul (K := 2) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq]
    norm_num at hx hy
    rcases le_total x y with h | h
    · have := prof_sub_ge (by linarith [hx.1] : 0 < x) h (by norm_num; linarith [hy.2])
      have h' := abs_nonneg (x - y)
      push_cast
      linarith
    · have := prof_sub_le (by linarith [hy.1] : 0 ≤ y) h (by norm_num; linarith [hx.2])
      rw [abs_of_nonneg (by linarith)]
      push_cast
      linarith
  have h1 := prof_035
  have h2 := prof_045
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (1 / 4 : ℝ) ∈ Set.Ioo (prof 0.35) (prof 0.45) from
      ⟨h1.trans (by norm_num), lt_trans (by norm_num) h2⟩)
  exact ⟨q, hq.1, hq.2, he⟩

/-- The unit-speed quarter time `H`: the crossing time of the endpoint profile. -/
def HStar : ℝ := -Real.log exists_crossing.choose / Real.pi ^ 2

theorem qOf_HStar : qOf HStar = exists_crossing.choose := by
  have h := exists_crossing.choose_spec
  have hpi := Real.pi_pos
  unfold qOf HStar
  rw [mul_div_cancel₀ _ (by positivity), neg_neg, Real.exp_log (lt_trans (by norm_num) h.1)]

theorem qOf_HStar_mem : 0.35 < qOf HStar ∧ qOf HStar < 0.45 := by
  rw [qOf_HStar]
  exact ⟨exists_crossing.choose_spec.1, exists_crossing.choose_spec.2.1⟩

theorem dStar_HStar : dStar HStar = 1 / 4 := by
  unfold dStar
  rw [qOf_HStar]
  exact exists_crossing.choose_spec.2.2

theorem HStar_pos : 0 < HStar := by
  have h := qOf_HStar_mem.2
  by_contra hneg
  have : 1 ≤ qOf HStar := by
    unfold qOf
    apply Real.one_le_exp
    have := mul_nonneg (sq_nonneg Real.pi) (neg_nonneg.mpr (not_lt.mp hneg))
    linarith
  norm_num at h
  linarith

/-- `HStar` is the quarter time of Chapter 3 on the unit interval; the benchmark clock of
Chapter 45 runs at speed `1/4`. -/
theorem interval_H_eq : Interval.H (1 / 4) = 4 * HStar := by
  have h := (Interval.H_integral_unique (ε := 1 / 4) (by norm_num) (by norm_num)).2.2
    (4 * HStar) (by linarith [HStar_pos])
  refine (h ?_).symm
  simp_rw [series_eq]
  exact dStar_HStar

/-- The transverse crossing: linear separation from `1/4` on both sides of `H`. -/
theorem exists_transverse : ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ < HStar ∧
    (∀ x, 0 ≤ x → x ≤ ρ → 1 / 4 + c * x ≤ dStar (HStar - x)) ∧
    (∀ x, 0 ≤ x → x ≤ ρ → dStar (HStar + x) ≤ 1 / 4 - c * x) := by
  have hpi := Real.pi_pos
  have hH := HStar_pos
  have hq := qOf_HStar_mem
  have hcont : Continuous fun x : ℝ => qOf (HStar - x) := by unfold qOf; fun_prop
  have hnear := (hcont.tendsto 0).eventually_lt_const
    (show qOf (HStar - 0) < 0.45 by rw [sub_zero]; exact hq.2)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  set ρ := min (r / 2) (HStar / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hstep : ∀ u v : ℝ, u ≤ v → qOf v * (Real.pi ^ 2 * (v - u)) ≤ qOf u - qOf v := by
    intro u v _
    have e : qOf u = qOf v * Real.exp (Real.pi ^ 2 * (v - u)) := by
      unfold qOf; rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.pi ^ 2 * (v - u))) (qOf_pos v).le
    linarith
  set c := 1 / 10 * (qOf (HStar + ρ) * Real.pi ^ 2) with hc
  have hcpos : 0 < c := by have := qOf_pos (HStar + ρ); positivity
  have hmain : ∀ u v : ℝ, u ≤ v → v ≤ HStar + ρ → qOf u ≤ 0.45 → c * (v - u) ≤ dStar u - dStar v := by
    intro u v huv hv hu
    have h1 := prof_sub_ge (qOf_pos v) (qOf_anti huv) hu
    have h2 := hstep u v huv
    have h3 := mul_le_mul_of_nonneg_right (qOf_anti hv)
      (mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr huv))
    unfold dStar
    calc c * (v - u) = 1 / 10 * (qOf (HStar + ρ) * (Real.pi ^ 2 * (v - u))) := by rw [hc]; ring
      _ ≤ 1 / 10 * (qOf u - qOf v) := by linarith
      _ ≤ _ := h1
  refine ⟨c, ρ, hcpos, hρ, (min_le_right _ _).trans_lt (by linarith), ?_, ?_⟩
  · intro x hx0 hx
    have hq' : qOf (HStar - x) < 0.45 := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (by linarith))
    have h := hmain (HStar - x) HStar (by linarith) (by linarith) hq'.le
    rw [dStar_HStar] at h
    linarith
  · intro x hx0 hx
    have h := hmain HStar (HStar + x) (by linarith) (by linarith) hq.2.le
    rw [dStar_HStar] at h
    linarith

end
end ReflectedFiber.Applications.StripThreshold
