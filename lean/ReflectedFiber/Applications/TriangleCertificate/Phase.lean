module

public import ReflectedFiber.Applications.TriangleCertificate.Compute
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding errors of the phases and of the coefficients

The error of a number at scale `2^64` is bounded by a multiple of the last unit: `Near n x z` for
complex and `RNear n a x` for real numbers. Each rounded product adds at most `3` units to the sum
of the errors of the factors.

The table of rotations is certified without the number `π`: the entry number `k` is an approximate
square root of the entry number `k + 1`, and the last entry is `i` (`rot_near`).
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-- The phase `exp (2 π i m / 2^17)`. Odd `m` are the midpoints of the grid with `2^16` cells. -/
def phase (m : ℤ) : ℂ := Complex.exp ((2 * Real.pi * (m / 2 ^ 17) : ℝ) * Complex.I)

theorem norm_phase (m : ℤ) : ‖phase m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_add (m n : ℤ) : phase (m + n) = phase m * phase n := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_neg (m : ℤ) : phase (-m) = (starRingEnd ℂ) (phase m) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem phase_mul (m : ℤ) (n : ℕ) : phase (n * m) = phase m ^ n := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih => rw [pow_succ, ← ih, ← phase_add]; congr 1; push_cast; ring

theorem phase_re (m : ℤ) : (phase m).re = Real.cos (2 * Real.pi * (m / 2 ^ 17)) :=
  Complex.exp_ofReal_mul_I_re _

theorem phase_im (m : ℤ) : (phase m).im = Real.sin (2 * Real.pi * (m / 2 ^ 17)) :=
  Complex.exp_ofReal_mul_I_im _

/-! ### Units in the last place -/

/-- The complex number represented by a point. -/
def Pt.val (x : Pt) : ℂ := ⟨x.re / 2 ^ 64, x.im / 2 ^ 64⟩

/-- `x` represents `z` up to `n` units. -/
def Near (n : ℕ) (x : Pt) (z : ℂ) : Prop := ‖x.val - z‖ ≤ (n : ℝ) / 2 ^ 64

/-- `a` represents `x` up to `n` units. -/
def RNear (n : ℕ) (a : ℤ) (x : ℝ) : Prop := |(a : ℝ) / 2 ^ 64 - x| ≤ (n : ℝ) / 2 ^ 64

theorem Near.mono {n m : ℕ} {x : Pt} {z : ℂ} (h : Near n x z) (hnm : n ≤ m) : Near m x z :=
  le_trans h (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                 gcongr)

theorem RNear.mono {n m : ℕ} {a : ℤ} {x : ℝ} (h : RNear n a x) (hnm : n ≤ m) : RNear m a x :=
  le_trans h (by have : (n : ℝ) ≤ m := by exact_mod_cast hnm
                 gcongr)

theorem rdiv_near (a : ℤ) : |(rdiv a : ℝ) - (a : ℝ) / 2 ^ 64| ≤ 1 := by
  have h1 : rdiv a = a / 18446744073709551616 := rfl
  have h2 : 18446744073709551616 * rdiv a ≤ a := by omega
  have h3 : a ≤ 18446744073709551616 * rdiv a + 18446744073709551616 := by omega
  have h4 : (18446744073709551616 * rdiv a : ℝ) ≤ a := by exact_mod_cast h2
  have h5 : (a : ℝ) ≤ 18446744073709551616 * rdiv a + 18446744073709551616 := by exact_mod_cast h3
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith

theorem Near.one : Near 0 Pt.one 1 := by
  have : Pt.one.val = 1 := by
    apply Complex.ext <;> simp [Pt.val, Pt.one]
    norm_num
  simp [Near, this]

theorem Near.conj {n : ℕ} {x : Pt} {z : ℂ} (h : Near n x z) :
    Near n x.conj ((starRingEnd ℂ) z) := by
  have : x.conj.val = (starRingEnd ℂ) x.val := by
    apply Complex.ext
    · simp [Pt.val, Pt.conj]
    · change ((-x.im : ℤ) : ℝ) / 2 ^ 64 = _
      simp [Pt.val, neg_div]
  rw [Near, this, ← map_sub, Complex.norm_conj]
  exact h

theorem Near.re {n : ℕ} {x : Pt} {z : ℂ} (h : Near n x z) : RNear n x.re z.re := by
  have := Complex.abs_re_le_norm (x.val - z)
  rw [Complex.sub_re] at this
  exact this.trans h

theorem Near.im {n : ℕ} {x : Pt} {z : ℂ} (h : Near n x z) : RNear n x.im z.im := by
  have := Complex.abs_im_le_norm (x.val - z)
  rw [Complex.sub_im] at this
  exact this.trans h

theorem mul_val (x y : Pt) : ‖(x.mul y).val - x.val * y.val‖ ≤ 2 / 2 ^ 64 := by
  have h1 := rdiv_near (x.re * y.re - x.im * y.im)
  have h2 := rdiv_near (x.re * y.im + x.im * y.re)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : ((x.mul y).val - x.val * y.val).re =
      ((rdiv (x.re * y.re - x.im * y.im) : ℝ) -
        ((x.re * y.re - x.im * y.im : ℤ) : ℝ) / 2 ^ 64) / 2 ^ 64 := by
    simp only [Complex.sub_re, Complex.mul_re, Pt.val]
    change ((rdiv (x.re * y.re - x.im * y.im) : ℤ) : ℝ) / 2 ^ 64 - _ = _
    push_cast
    ring
  have e2 : ((x.mul y).val - x.val * y.val).im =
      ((rdiv (x.re * y.im + x.im * y.re) : ℝ) -
        ((x.re * y.im + x.im * y.re : ℤ) : ℝ) / 2 ^ 64) / 2 ^ 64 := by
    simp only [Complex.sub_im, Complex.mul_im, Pt.val]
    change ((rdiv (x.re * y.im + x.im * y.re) : ℤ) : ℝ) / 2 ^ 64 - _ = _
    push_cast
    ring
  rw [e1, e2, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), ← add_div]
  gcongr
  linarith

theorem units_mul {n m : ℕ} (h : n * m ≤ 2 ^ 64) :
    (n : ℝ) / 2 ^ 64 * (m / 2 ^ 64) ≤ 1 / 2 ^ 64 := by
  have h' : (n : ℝ) * m ≤ 2 ^ 64 := by exact_mod_cast h
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem Near.mul {n m : ℕ} {x y : Pt} {z w : ℂ} (hx : Near n x z) (hy : Near m y w)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : n * m ≤ 2 ^ 64) : Near (n + m + 3) (x.mul y) (z * w) := by
  have h1 := mul_val x y
  have h2 : ‖x.val * y.val - z * w‖ ≤ 1 / 2 ^ 64 + n / 2 ^ 64 + m / 2 ^ 64 := by
    have : x.val * y.val - z * w = (x.val - z) * (y.val - w) + (x.val - z) * w + z * (y.val - w) :=
        by
      ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul]
      exact (mul_le_mul hx hy (norm_nonneg _) (by positivity)).trans (units_mul h)
    · rw [norm_mul, hw, mul_one]; exact hx
    · rw [norm_mul, hz, one_mul]; exact hy
  have h3 := norm_add_le ((x.mul y).val - x.val * y.val) (x.val * y.val - z * w)
  rw [sub_add_sub_cancel] at h3
  refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  push_cast
  ring

theorem RNear.rmul {n m : ℕ} {a b : ℤ} {x y : ℝ} (hx : RNear n a x) (hy : RNear m b y)
    (hx1 : |x| ≤ 1) (hy1 : |y| ≤ 1) (h : n * m ≤ 2 ^ 64) : RNear (n + m + 2) (rmul a b) (x * y) :=
        by
  have h1 := rdiv_near (a * b)
  have h2 : |(a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) - x * y| ≤
      1 / 2 ^ 64 + (n : ℝ) / 2 ^ 64 + (m : ℝ) / 2 ^ 64 := by
    have : (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) - x * y =
        ((a : ℝ) / 2 ^ 64 - x) * ((b : ℝ) / 2 ^ 64 - y) + ((a : ℝ) / 2 ^ 64 - x) * y +
          x * ((b : ℝ) / 2 ^ 64 - y) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans (units_mul h)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy1).trans hx
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx1).trans hy
  have h3 : ((TriangleCertificate.rmul a b : ℤ) : ℝ) / 2 ^ 64 - x * y =
      ((rdiv (a * b) : ℝ) - ((a * b : ℤ) : ℝ) / 2 ^ 64) / 2 ^ 64 +
        ((a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) - x * y) := by
    change ((rdiv (a * b) : ℤ) : ℝ) / 2 ^ 64 - x * y = _
    push_cast
    ring
  rw [RNear, h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
  have h4 : |(rdiv (a * b) : ℝ) - ((a * b : ℤ) : ℝ) / 2 ^ 64| / 2 ^ 64 ≤ 1 / 2 ^ 64 := by gcongr
  refine (add_le_add h4 h2).trans (le_of_eq ?_)
  push_cast
  ring

/-! ### Rotations -/

theorem phase_two_pow_fifteen : phase (2 ^ 15) = Complex.I := by
  apply Complex.ext
  · rw [phase_re, Complex.I_re, ← Real.cos_pi_div_two]
    congr 1
    push_cast
    ring
  · rw [phase_im, Complex.I_im, ← Real.sin_pi_div_two]
    congr 1
    push_cast
    ring

/-- The integer inequalities satisfied by the table: each entry is close to the square root of the
next one, in the sector `|arg| ≤ π / 4`. -/
theorem rot_table : ∀ k < 15,
    ((rot k).re * (rot k).re - (rot k).im * (rot k).im - 2 ^ 64 * (rot (k + 1)).re).natAbs +
      (2 * (rot k).re * (rot k).im - 2 ^ 64 * (rot (k + 1)).im).natAbs ≤ 3 * 2 ^ 64 ∧
    7 * 2 ^ 64 ≤ 10 * (rot k).re := by
  decide +kernel

theorem rot_near {k : ℕ} (hk : k ≤ 15) : Near 8 (rot k) (phase (2 ^ k)) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have : (rot 15).val = Complex.I := by
      apply Complex.ext
      · change ((0 : ℤ) : ℝ) / 2 ^ 64 = 0
        simp
      · change ((18446744073709551616 : ℤ) : ℝ) / 2 ^ 64 = 1
        norm_num
    rw [phase_two_pow_fifteen, Near, this, sub_self, norm_zero]
    positivity
  | of_succ k hk ih =>
    obtain ⟨h1, h2⟩ := rot_table k hk
    set a := (rot k).val with ha
    set b := phase (2 ^ k) with hb
    have hb2 : phase (2 ^ (k + 1)) = b * b := by
      rw [hb, ← phase_add]
      congr 1
      ring
    have h3 : ‖a * a - (rot (k + 1)).val‖ ≤ 3 / 2 ^ 64 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (a * a - (rot (k + 1)).val).re =
          (((rot k).re * (rot k).re - (rot k).im * (rot k).im - 2 ^ 64 * (rot (k +
              1)).re : ℤ) : ℝ) /
            2 ^ 128 := by
        simp only [ha, Complex.sub_re, Complex.mul_re, Pt.val]
        push_cast
        ring
      have e2 : (a * a - (rot (k + 1)).val).im =
          ((2 * (rot k).re * (rot k).im - 2 ^ 64 * (rot (k + 1)).im : ℤ) : ℝ) / 2 ^ 128 := by
        simp only [ha, Complex.sub_im, Complex.mul_im, Pt.val]
        push_cast
        ring
      rw [e1, e2, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128), ← add_div,
        ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      have h1' : ((((rot k).re * (rot k).re - (rot k).im * (rot k).im -
          2 ^ 64 * (rot (k + 1)).re).natAbs : ℤ) : ℝ) +
          (((2 * (rot k).re * (rot k).im - 2 ^ 64 * (rot (k + 1)).im).natAbs : ℤ) : ℝ) ≤
            3 * 2 ^ 64 := by exact_mod_cast h1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (3 * 2 ^ 64 : ℝ) * 2 ^ 64 := mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = _ := by ring
    have h4 : ‖(a - b) * (a + b)‖ ≤ 11 / 2 ^ 64 := by
      have : (a - b) * (a + b) = (a * a - (rot (k + 1)).val) +
          ((rot (k + 1)).val - phase (2 ^ (k + 1))) := by rw [hb2]; ring
      rw [this]
      refine (norm_add_le _ _).trans ((add_le_add h3 ih).trans (le_of_eq ?_))
      norm_num
    have h5 : (7 / 10 : ℝ) ≤ a.re := by
      have h2' : (7 * 2 ^ 64 : ℝ) ≤ 10 * (rot k).re := by exact_mod_cast h2
      change _ ≤ ((rot k).re : ℝ) / 2 ^ 64
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h6 : (7 / 10 : ℝ) ≤ b.re := by
      have h8 : (2 : ℝ) ^ k ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h7 : Real.cos (Real.pi / 4) ≤ b.re := by
        rw [hb, phase_re]
        have hpi := Real.pi_pos
        apply Real.cos_le_cos_of_nonneg_of_le_pi
        · positivity
        · linarith
        · push_cast
          calc 2 * Real.pi * (2 ^ k / 2 ^ 17) ≤ 2 * Real.pi * (2 ^ 14 / 2 ^ 17) := by gcongr
            _ = _ := by ring
      refine le_trans ?_ h7
      rw [Real.cos_pi_div_four, le_div_iff₀ (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have h7 : (14 / 10 : ℝ) ≤ ‖a + b‖ := by
      refine le_trans ?_ (Complex.re_le_norm (a + b))
      rw [Complex.add_re]
      linarith
    rw [norm_mul] at h4
    have h8 : ‖a - b‖ * (14 / 10) ≤ 11 / 2 ^ 64 :=
      (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)).trans h4
    change ‖a - b‖ ≤ _
    push_cast
    linarith

theorem norm_pow_phase {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n‖ = 1 := by simp [hz]

theorem pow_near {k : ℕ} (hk : k ≤ 15) {n : ℕ} (hn : n ≤ 100) :
    Near (11 * n) ((rot k).pow n) (phase (n * 2 ^ k)) := by
  rw [phase_mul]
  induction n with
  | zero => rw [pow_zero]; exact Near.one
  | succ n ih =>
    rw [pow_succ]
    exact ((ih (by omega)).mul (rot_near hk) (norm_pow_phase (norm_phase _) _) (norm_phase _)
      (by omega)).mono (by omega)

theorem child_right {k n : ℕ} (hk : k ≤ 15) (hn : n ≤ 1000) {x : Pt} {m : ℤ}
    (h : Near n x (phase m)) : Near (n + 11) (x.mul (rot k)) (phase (m + 2 ^ k)) := by
  rw [phase_add]
  exact h.mul (rot_near hk) (norm_phase _) (norm_phase _) (by omega)

theorem child_left {k n : ℕ} (hk : k ≤ 15) (hn : n ≤ 1000) {x : Pt} {m : ℤ}
    (h : Near n x (phase m)) : Near (n + 11) (x.mul (rot k).conj) (phase (m - 2 ^ k)) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]
  exact h.mul (rot_near hk).conj (norm_phase _) (by rw [Complex.norm_conj, norm_phase]) (by omega)

theorem length_phases (k : ℕ) (x : Pt) : (phases k x).length = 2 ^ k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [phases, List.length_append, ih]; ring

theorem phases_near {k : ℕ} (hk : k ≤ 15) {n : ℕ} (hn : n + 11 * k ≤ 1000) {x : Pt} {m : ℤ}
    (h : Near n x (phase m)) {a : ℕ} (ha : a < 2 ^ k) :
    Near (n + 11 * k) ((phases k x).getD a Pt.one) (phase (m + (2 * a + 1 - 2 ^ k))) := by
  induction k generalizing n x m a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    simpa [phases] using h
  | succ k ih =>
    rw [phases]
    by_cases hak : a < 2 ^ k
    · rw [List.getD_append _ _ _ _ (by rwa [length_phases])]
      refine (congrArg (Near _ _) (congrArg phase ?_)).mp
        ((ih (by omega) (by omega) (child_left (by omega) (by omega) h) hak).mono (by omega))
      ring
    · rw [List.getD_append_right _ _ _ _ (by rw [length_phases]; omega), length_phases]
      refine (congrArg (Near _ _) (congrArg phase ?_)).mp
        ((ih (by omega) (by omega) (child_right (by omega) (by omega) h)
          (a := a - 2 ^ k) (by rw [pow_succ] at ha; omega)).mono (by omega))
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring

/-! ### Features -/

/-- The nine features of a complex number. -/
def featR (z : ℂ) (i : ℕ) : ℝ := if i ≤ 4 then (z ^ i).re else (z ^ (i - 4)).im

theorem abs_featR {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) : |featR z i| ≤ 1 := by
  rw [featR]
  split
  · exact (Complex.abs_re_le_norm _).trans (norm_pow_phase hz _).le
  · exact (Complex.abs_im_le_norm _).trans (norm_pow_phase hz _).le

/-- The products of errors are far below the scale. -/
theorem mul_small {n m : ℕ} (hn : n ≤ 2 ^ 20) (hm : m ≤ 2 ^ 20) : n * m ≤ 2 ^ 64 :=
  (Nat.mul_le_mul hn hm).trans (by norm_num)

theorem power_near {n : ℕ} (hn : n ≤ 1000) {x : Pt} {z : ℂ} (hz : ‖z‖ = 1) (h : Near n x z) {i : ℕ}
    (hi : i ≤ 4) : Near (4 * n + 9) (power x i) (z ^ i) := by
  have h2 := h.mul h hz hz (mul_small (by omega) (by omega))
  have hz2 : ‖z * z‖ = 1 := by simp [hz]
  interval_cases i
  · rw [pow_zero]
    exact Near.one.mono (Nat.zero_le _)
  · rw [pow_one]
    exact h.mono (by omega)
  · rw [pow_two]
    exact h2.mono (by omega)
  · rw [pow_three']
    exact (h2.mul h hz2 hz (mul_small (by omega) (by omega))).mono (by omega)
  · have : z ^ 4 = z * z * (z * z) := by ring
    rw [this]
    exact (h2.mul h2 hz2 hz2 (mul_small (by omega) (by omega))).mono (by omega)

theorem feat_le (x : Pt) {i : ℕ} (hi : i ≤ 4) : feat x i = (power x i).re := by
  have : Nat.ble i 4 = true := Nat.ble_eq_true_of_le hi
  unfold feat
  rw [this]

theorem feat_gt (x : Pt) {i : ℕ} (hi : 4 < i) : feat x i = (power x (i - 4)).im := by
  have : Nat.ble i 4 = false := Bool.eq_false_iff.2 fun h => by
    have := Nat.le_of_ble_eq_true h
    omega
  unfold feat
  rw [this]

theorem feat_near {n : ℕ} (hn : n ≤ 1000) {x : Pt} {z : ℂ} (hz : ‖z‖ = 1) (h : Near n x z) {i : ℕ}
    (hi : i < 9) : RNear (4 * n + 9) (feat x i) (featR z i) := by
  by_cases h4 : i ≤ 4
  · rw [feat_le _ h4, featR, ite_eq_left h4]
    exact (power_near hn hz h h4).re
  · rw [feat_gt _ (by omega), featR, ite_eq_right h4]
    exact (power_near hn hz h (by omega)).im

end

end ReflectedFiber.TriangleCertificate
