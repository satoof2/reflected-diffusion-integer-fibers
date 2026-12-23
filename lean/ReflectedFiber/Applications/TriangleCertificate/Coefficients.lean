module

public import ReflectedFiber.Applications.TriangleCertificate.Phase
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# The multipliers and the bilinear form

* `qLower_near`, `qUpper_near`: enclosures of `exp (-2 π² t)` by Taylor sums of order `20`.
* `averageR`: a bilinear form in the features of two phases.
* `bilinear_near`: replacing all factors by numbers with error at most `2^(-52)` changes the form by
  at most `2^(-43)`.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-- The multiplier `exp (-2 π² t)`. -/
def multiplier (t : ℝ) : ℝ := Real.exp (-2 * Real.pi ^ 2 * t)

theorem multiplier_pos (t : ℝ) : 0 < multiplier t := Real.exp_pos _

/-- A Taylor enclosure of `exp (-x)` for `0 ≤ x ≤ 2`, through `exp (-x / 2) ^ 2`. -/
theorem exp_neg_enclosure {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    |Real.exp (-x / 2) - ∑ m ∈ range 20, (-x / 2) ^ m / m.factorial| ≤
      (x / 2) ^ 20 * (21 / (Nat.factorial 20 * 20)) := by
  have h := Real.exp_bound (x := -x / 2) (n := 20) (by rw [abs_le]; constructor <;> linarith)
    (by norm_num)
  have h3 : |-x / 2| = x / 2 := by rw [neg_div, abs_neg, abs_of_nonneg (by linarith)]
  rw [h3] at h
  exact_mod_cast h

/-- Verification of a multiplier. The number `π` enters through its first `20` decimals. -/
theorem multiplier_near {t : ℝ} {c : ℤ} (ht : 0 ≤ t) {lo hi a b : ℝ}
    (hlo : lo ≤ 2 * 3.14159265358979323846 ^ 2 * t) (hhi : 2 * 3.14159265358979323847 ^ 2 * t ≤ hi)
    (hlo0 : 0 ≤ lo) (hhi2 : hi ≤ 2) (ha0 : 0 ≤ a)
    (ha : a ≤ (∑ m ∈ range 20, (-hi / 2) ^ m / m.factorial) -
      (hi / 2) ^ 20 * (21 / (Nat.factorial 20 * 20)))
    (hb : (∑ m ∈ range 20, (-lo / 2) ^ m / m.factorial) +
      (lo / 2) ^ 20 * (21 / (Nat.factorial 20 * 20)) ≤ b)
    (hca : (c - 4) / 2 ^ 64 ≤ a ^ 2) (hcb : b ^ 2 ≤ (c + 4) / 2 ^ 64) :
    RNear 4 c (multiplier t) := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hx1 : lo ≤ 2 * Real.pi ^ 2 * t := hlo.trans (by gcongr)
  have hx2 : 2 * Real.pi ^ 2 * t ≤ hi := le_trans (by gcongr) hhi
  have hlohi : lo ≤ hi := hx1.trans hx2
  have h1 := abs_le.1 (exp_neg_enclosure (hlo0.trans hlohi) hhi2)
  have h2 := abs_le.1 (exp_neg_enclosure hlo0 (hlohi.trans hhi2))
  have h3 : multiplier t = Real.exp (-(2 * Real.pi ^ 2 * t) / 2) ^ 2 := by
    rw [multiplier, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : a ≤ Real.exp (-(2 * Real.pi ^ 2 * t) / 2) := by
    refine le_trans (by linarith) (Real.exp_le_exp.2 (by linarith : -hi / 2 ≤ _))
  have h5 : Real.exp (-(2 * Real.pi ^ 2 * t) / 2) ≤ b := by
    refine le_trans (Real.exp_le_exp.2 (by linarith : _ ≤ -lo / 2)) (by linarith)
  have h6 := pow_le_pow_left₀ ha0 h4 2
  have h7 := pow_le_pow_left₀ (Real.exp_pos _).le h5 2
  rw [RNear, h3, abs_le]
  have h8 := hca.trans h6
  have h9 := h7.trans hcb
  rw [sub_div] at h8
  rw [add_div] at h9
  push_cast
  constructor <;> linarith

/-- The lower end of the bracket. -/
def tLower : ℝ := 71266462 / 10 ^ 9

/-- The upper end of the bracket. -/
def tUpper : ℝ := 71266463 / 10 ^ 9

theorem qLower_near : RNear 4 qLower (multiplier tLower) := by
  apply multiplier_near (lo := 14067435740105350692247 / 10000000000000000000000)
    (hi := 14067435740105350692337 / 10000000000000000000000)
    (a := 989827487146492567257 / 2000000000000000000000)
    (b := 1237284358933115709079 / 2500000000000000000000) <;>
  norm_num [tLower, qLower, sum_range_succ, Nat.factorial]

theorem qUpper_near : RNear 4 qUpper (multiplier tUpper) := by
  apply multiplier_near (lo := 7033717968748719357017 / 5000000000000000000000)
    (hi := 3516858984374359678531 / 2500000000000000000000)
    (a := 4949137386886434460029 / 10000000000000000000000)
    (b := 247456869344321723003 / 500000000000000000000) <;>
  norm_num [tUpper, qUpper, sum_range_succ, Nat.factorial]

/-! ### Exact coefficients -/

/-- The multiplier of the frequencies with quadratic form `n`, zero if they are not retained. -/
def weightR (q : ℝ) (n : ℕ) : ℝ := if n = 0 ∨ 16 < n then 0 else q ^ n

/-- The matrix of the bilinear form in the features. -/
def entryR (q : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ 4 then
    if j ≤ 4 then
      if i * j = 0 then weightR q (i * i + j * j)
      else weightR q (i * i + j * j + i * j) + weightR q (i * i + j * j - i * j)
    else 0
  else if j ≤ 4 then 0
  else weightR q ((i - 4) * (i - 4) + (j - 4) * (j - 4) - (i - 4) * (j - 4)) -
    weightR q ((i - 4) * (i - 4) + (j - 4) * (j - 4) + (i - 4) * (j - 4))

/-- The factor by which averaging over `2^k` points reduces the frequency `h`. -/
def dampR (h k : ℕ) : ℝ := ∏ l ∈ range k, (phase (2 ^ l) ^ h).re

/-- The matrix for averages over blocks of side `2^k`. -/
def coefR (q : ℝ) (k i j : ℕ) : ℝ := entryR q i j * (dampR (freq i) k * dampR (freq j) k)

/-- The bilinear form. -/
def averageR (q : ℝ) (k : ℕ) (z w : ℂ) : ℝ :=
  ∑ i ∈ range 9, (∑ j ∈ range 9, coefR q k i j * featR z j) * featR w i

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.2 fun h' => absurd (Nat.le_of_ble_eq_true h') (by omega)

theorem freq_le {i : ℕ} (hi : i < 9) : freq i ≤ 4 := by
  by_cases h : i ≤ 4
  · simpa [freq, ble_true h] using h
  · simp only [freq, ble_false (not_le.1 h)]
    omega

theorem abs_phase_pow_re (m : ℤ) (h : ℕ) : |(phase m ^ h).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_pow_phase (norm_phase _) _).le

theorem mul_le_one_of_le_one_of_nonneg {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (h : 0 ≤ y) :
    x * y ≤ 1 :=
  (mul_le_of_le_one_left h hx).trans hy

theorem abs_dampR (h k : ℕ) : |dampR h k| ≤ 1 := by
  rw [dampR, abs_prod]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    exact mul_le_one_of_le_one_of_nonneg ih (abs_phase_pow_re _ _) (abs_nonneg _)

theorem damp_near {h k : ℕ} (hh : h ≤ 4) (hk : k ≤ 13) : RNear (43 * k) (damp h k) (dampR h k) := by
  induction k with
  | zero =>
    have : ((18446744073709551616 : ℤ) : ℝ) / 2 ^ 64 - 1 = 0 := by norm_num
    simp only [RNear, damp, dampR, range_zero, prod_empty]
    rw [this]
    simp
  | succ k ih =>
    rw [dampR, prod_range_succ]
    exact ((ih (by omega)).rmul (power_near (by norm_num) (norm_phase _)
      (rot_near (by omega : k ≤ 15)) hh).re (abs_dampR h k) (abs_phase_pow_re _ _)
      (by omega)).mono (by omega)

theorem qpow_near {c : ℤ} {q : ℝ} (hc : RNear 4 c q) (h0 : 0 ≤ q) (h1 : q ≤ 1) {n : ℕ} (hn : n ≤
    16) :
    RNear (6 * n) (qpow c n) (q ^ n) := by
  induction n with
  | zero =>
    have : ((18446744073709551616 : ℤ) : ℝ) / 2 ^ 64 - 1 = 0 := by norm_num
    simp only [RNear, qpow, pow_zero]
    rw [this]
    simp
  | succ n ih =>
    rw [pow_succ]
    refine ((ih (by omega)).rmul hc ?_ ?_ (by omega)).mono (by omega)
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ h0 h1
    · rwa [abs_of_nonneg h0]

theorem RNear.zero : RNear 0 0 0 := by simp [RNear]

theorem weight_near {c : ℤ} {q : ℝ} (hc : RNear 4 c q) (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    RNear 96 (weight c n) (weightR q n) := by
  rcases n with _ | m
  · simpa [weight, weightR] using RNear.zero.mono (Nat.zero_le _)
  · by_cases h : m + 1 ≤ 16
    · have e : weightR q (m + 1) = q ^ (m + 1) := by
        rw [weightR, ite_eq_right (by omega)]
      simp only [weight, ble_true h]
      rw [e]
      exact (qpow_near hc h0 h1 h).mono (by omega)
    · have e : weightR q (m + 1) = 0 := by
        rw [weightR, ite_eq_left (by omega)]
      simp only [weight, ble_false (not_le.1 h)]
      rw [e]
      exact RNear.zero.mono (Nat.zero_le _)

theorem weightR_nonneg {q : ℝ} (h0 : 0 ≤ q) (n : ℕ) : 0 ≤ weightR q n := by
  rw [weightR]
  split <;> positivity

theorem weightR_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 4) (n : ℕ) : weightR q n ≤ 1 / 4 := by
  rw [weightR]
  split_ifs with h
  · norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    calc q ^ m * q ≤ 1 * (1 / 4) := by
          gcongr
          exact pow_le_one₀ h0 (by linarith)
      _ = _ := one_mul _

theorem abs_entryR {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 4) (i j : ℕ) : |entryR q i j| ≤ 1 := by
  have a := weightR_nonneg h0
  have b := weightR_le h0 h1
  rw [entryR, abs_le]
  split_ifs
  · constructor <;> linarith [a (i * i + j * j), b (i * i + j * j)]
  · constructor <;> linarith [a (i * i + j * j + i * j), b (i * i + j * j + i * j),
      a (i * i + j * j - i * j), b (i * i + j * j - i * j)]
  · norm_num
  · norm_num
  · generalize (i - 4) * (i - 4) + (j - 4) * (j - 4) = u
    generalize (i - 4) * (j - 4) = v
    constructor <;> linarith [a (u + v), b (u + v), a (u - v), b (u - v)]

theorem RNear.add {n m : ℕ} {a b : ℤ} {x y : ℝ} (hx : RNear n a x) (hy : RNear m b y) :
    RNear (n + m) (Int.add a b) (x + y) := by
  have h : ((Int.add a b : ℤ) : ℝ) / 2 ^ 64 - (x + y) =
      ((a : ℝ) / 2 ^ 64 - x) + ((b : ℝ) / 2 ^ 64 - y) := by
    change ((a + b : ℤ) : ℝ) / 2 ^ 64 - (x + y) = _
    push_cast
    ring
  rw [RNear, h]
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans (le_of_eq ?_))
  push_cast
  ring

theorem RNear.neg {n : ℕ} {a : ℤ} {x : ℝ} (hx : RNear n a x) : RNear n (-a) (-x) := by
  have h : ((-a : ℤ) : ℝ) / 2 ^ 64 - -x = -((a : ℝ) / 2 ^ 64 - x) := by
    push_cast
    ring
  rw [RNear, h, abs_neg]
  exact hx

theorem RNear.sub {n m : ℕ} {a b : ℤ} {x y : ℝ} (hx : RNear n a x) (hy : RNear m b y) :
    RNear (n + m) (Int.sub a b) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem entry_near {c : ℤ} {q : ℝ} (hc : RNear 4 c q) (h0 : 0 ≤ q) (h1 : q ≤ 1) (i j : ℕ) :
    RNear 192 (entry c i j) (entryR q i j) := by
  have w := weight_near hc h0 h1
  by_cases hi : i ≤ 4 <;> by_cases hj : j ≤ 4
  · by_cases hij : i * j = 0
    · simp only [entry, entryR, ble_true hi, ble_true hj, hi, hj, hij, ite_true]
      exact (w _).mono (by norm_num)
    · have : Nat.beq (i * j) 0 = false := Bool.eq_false_iff.2 fun h => hij (Nat.eq_of_beq_eq_true h)
      simp only [entry, entryR, ble_true hi, ble_true hj, hi, hj, hij, this, ite_true, ite_false]
      exact (w _).add (w _)
  · simp only [entry, entryR, ble_true hi, ble_false (not_le.1 hj), hi, hj, ite_true, ite_false]
    exact RNear.zero.mono (Nat.zero_le _)
  · simp only [entry, entryR, ble_false (not_le.1 hi), ble_true hj, hi, hj, ite_true, ite_false]
    exact RNear.zero.mono (Nat.zero_le _)
  · simp only [entry, entryR, ble_false (not_le.1 hi), ble_false (not_le.1 hj), hi, hj, ite_false]
    exact (w _).sub (w _)

theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one_of_le_one_of_nonneg hx hy (abs_nonneg _)

theorem abs_coefR {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 4) (k i j : ℕ) : |coefR q k i j| ≤ 1 :=
  abs_mul_le_one (abs_entryR h0 h1 i j) (abs_mul_le_one (abs_dampR _ _) (abs_dampR _ _))

theorem coef_near {c : ℤ} {q : ℝ} (hc : RNear 4 c q) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 4) {k i j : ℕ}
    (hk : k ≤ 13) (hi : i < 9) (hj : j < 9) : RNear 4096 (coef c k i j) (coefR q k i j) := by
  have d : ∀ h ≤ 4, RNear 559 (damp h k) (dampR h k) := fun h hh =>
    (damp_near hh hk).mono (by omega)
  exact ((entry_near hc h0 (by linarith) i j).rmul
    ((d _ (freq_le hi)).rmul (d _ (freq_le hj)) (abs_dampR _ _) (abs_dampR _ _) (by norm_num))
    (abs_entryR h0 h1 i j) (abs_mul_le_one (abs_dampR _ _) (abs_dampR _ _)) (by norm_num)).mono
    (by norm_num)

/-! ### Integers -/

theorem rmul_zero_left (b : ℤ) : rmul 0 b = 0 := by
  have : Int.mul 0 b = 0 := zero_mul b
  rw [rmul, this]
  rfl

/-- `lin` is the matrix product. -/
theorem lin_eq (c : ℤ) (k : ℕ) (X : ℕ → ℤ) (i : ℕ) :
    lin c k X i = ∑ j ∈ range 9, coef c k i j * X j := by
  by_cases h : i ≤ 4
  · have h0 : ∀ j, 4 < j → coef c k i j = 0 := fun j hj => by
      have : entry c i j = 0 := by simp only [entry, ble_true h, ble_false hj]
      rw [coef, this, rmul_zero_left]
    simp only [lin, ble_true h, sum_range_succ, sum_range_zero, h0 5 (by norm_num),
      h0 6 (by norm_num), h0 7 (by norm_num), h0 8 (by norm_num)]
    change coef c k i 0 * X 0 + (coef c k i 1 * X 1 + (coef c k i 2 * X 2 + (coef c k i 3 * X 3 +
      (coef c k i 4 * X 4 + 0)))) = _
    ring
  · have h0 : ∀ j, j ≤ 4 → coef c k i j = 0 := fun j hj => by
      have : entry c i j = 0 := by simp only [entry, ble_false (not_le.1 h), ble_true hj]
      rw [coef, this, rmul_zero_left]
    simp only [lin, ble_false (not_le.1 h), sum_range_succ, sum_range_zero, h0 0 (by norm_num),
      h0 1 (by norm_num), h0 2 (by norm_num), h0 3 (by norm_num), h0 4 (by norm_num)]
    change coef c k i 5 * X 5 + (coef c k i 6 * X 6 + (coef c k i 7 * X 7 + (coef c k i 8 * X 8 +
      0))) = _
    ring

/-- The computed bilinear form. -/
def bilinear (c : ℤ) (k : ℕ) (X Y : ℕ → ℤ) : ℤ := ∑ i ∈ range 9, lin c k X i * Y i

theorem triple_near {a b d : ℤ} {x y z : ℝ} (ha : RNear 4096 a x) (hb : RNear 4096 b y)
    (hd : RNear 4096 d z) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |((a * b * d : ℤ) : ℝ) / 2 ^ 192 - x * y * z| ≤ 1 / 2 ^ 50 := by
  have e : ((a * b * d : ℤ) : ℝ) / 2 ^ 192 =
      (a : ℝ) / 2 ^ 64 * ((b : ℝ) / 2 ^ 64) * ((d : ℝ) / 2 ^ 64) := by
    push_cast
    ring
  have he : ((4096 : ℕ) : ℝ) / 2 ^ 64 = 1 / 2 ^ 52 := by norm_num
  unfold RNear at ha hb hd
  rw [he] at ha hb hd
  rw [e]
  set u := (a : ℝ) / 2 ^ 64
  set v := (b : ℝ) / 2 ^ 64
  set w := (d : ℝ) / 2 ^ 64
  have hv : |v| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_add_le (v - y) y
    rw [sub_add_cancel] at this
    linarith
  have hw : |w| ≤ 1 + 1 / 2 ^ 52 := by
    have := abs_add_le (w - z) z
    rw [sub_add_cancel] at this
    linarith
  have h : u * v * w - x * y * z = (u - x) * (v * w) + x * ((v - y) * w) + x * y * (w - z) :=
      by ring
  rw [h]
  have h1 : |(u - x) * (v * w)| ≤ 1 / 2 ^ 52 * ((1 + 1 / 2 ^ 52) * (1 + 1 / 2 ^ 52)) := by
    rw [abs_mul, abs_mul]
    gcongr
  have h2 : |x * ((v - y) * w)| ≤ 1 * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 52)) := by
    rw [abs_mul, abs_mul]
    gcongr
  have h3 : |x * y * (w - z)| ≤ 1 * 1 * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_mul]
    gcongr
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3).trans ?_)
  norm_num

theorem bilinear_near {c : ℤ} {q : ℝ} (hc : RNear 4 c q) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 4) {k : ℕ}
    (hk : k ≤ 13) {X Y : ℕ → ℤ} {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hX : ∀ i < 9, RNear 4096 (X i) (featR z i)) (hY : ∀ i < 9, RNear 4096 (Y i) (featR w i)) :
    |(bilinear c k X Y : ℝ) / 2 ^ 192 - averageR q k z w| ≤ 1 / 2 ^ 43 := by
  have e : (bilinear c k X Y : ℝ) / 2 ^ 192 - averageR q k z w =
      ∑ i ∈ range 9, ∑ j ∈ range 9, (((coef c k i j * X j * Y i : ℤ) : ℝ) / 2 ^ 192 -
        coefR q k i j * featR z j * featR w i) := by
    have : bilinear c k X Y = ∑ i ∈ range 9, ∑ j ∈ range 9, coef c k i j * X j * Y i :=
      sum_congr rfl fun i _ => by rw [lin_eq c k X i, sum_mul]
    rw [this, averageR]
    simp only [Int.cast_sum, sum_div, sum_mul, ← sum_sub_distrib]
  rw [e]
  calc _ ≤ ∑ i ∈ range 9, ∑ j ∈ range 9, (1 / 2 ^ 50 : ℝ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_))
        rw [mem_range] at hi hj
        exact triple_near (coef_near hc h0 h1 hk hi hj) (hX j hj) (hY i hi) (abs_coefR h0 h1 k i j)
          (abs_featR hz j) (abs_featR hw i)
    _ ≤ _ := by simp; norm_num

end

end ReflectedFiber.TriangleCertificate
