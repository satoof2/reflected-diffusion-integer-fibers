module

public import ReflectedFiber.Applications.TriangleCertificate.Coefficients
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.BigOperators

/-!
# The truncated sum and its averages over blocks

* `truncated`: the sum over the 30 retained frequencies (`mem_retained`, `card_retained`), one of
  each opposite pair (`half_plane`).
* `truncated_grid`: on the grid it is a bilinear form in the features.
* `sum_block`: the exact average over a block.
* `block_of_large`: the stopping rule. If the average exceeds the bound of the oscillation, the
  function has constant sign on the block.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

noncomputable section

/-- The quadratic form `h² + h l + l²`. -/
def form (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

/-- The half plane containing one of each pair of opposite nonzero frequencies. -/
def Positive (p : ℤ × ℤ) : Prop := 0 < p.2 ∨ p.2 = 0 ∧ 0 < p.1

instance : DecidablePred Positive := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The retained frequencies: `h² + h l + l² ≤ 16`, one of each opposite pair. -/
def retained : Finset (ℤ × ℤ) :=
  (Icc (-4) 4 ×ˢ Icc (-4) 4).filter fun p => Positive p ∧ form p ≤ 16

/-- The box in the definition is not a restriction. -/
theorem mem_retained {p : ℤ × ℤ} : p ∈ retained ↔ Positive p ∧ form p ≤ 16 := by
  rw [retained, mem_filter, mem_product, mem_Icc, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨-, h⟩
  rw [form] at h
  have h1 : p.1 ^ 2 < 5 ^ 2 := by nlinarith [sq_nonneg (p.1 + 2 * p.2)]
  have h2 : p.2 ^ 2 < 5 ^ 2 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have h3 := abs_lt.1 (abs_lt_of_sq_lt_sq h1 (by norm_num))
  have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h2 (by norm_num))
  omega

theorem half_plane {p : ℤ × ℤ} (hp : p ≠ 0) :
    Positive p ∧ ¬ Positive (-p) ∨ Positive (-p) ∧ ¬ Positive p := by
  have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Prod.ext h.1 h.2)
  simp only [Positive, Prod.fst_neg, Prod.snd_neg]
  omega

theorem card_retained : retained.card = 30 := by decide +kernel

/-- The truncated sum. -/
def truncated (t u v : ℝ) : ℝ :=
  ∑ p ∈ retained, Real.exp (-2 * Real.pi ^ 2 * t * form p) *
    Real.cos (2 * Real.pi * (p.1 * u + p.2 * v))

/-- The retained frequencies as a list. -/
def retainedList : List (ℤ × ℤ) :=
  [(1, 0), (2, 0), (3, 0), (4, 0),
   (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1),
   (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2),
   (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3),
   (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4)]

theorem retained_eq : retained = retainedList.toFinset := by decide +kernel

theorem sum_retained (f : ℤ × ℤ → ℝ) : ∑ p ∈ retained, f p = (retainedList.map f).sum := by
  rw [retained_eq, List.sum_toFinset _ (by decide)]

theorem form_nonneg (p : ℤ × ℤ) : 0 ≤ form p := by
  rw [form]
  nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem exp_form (t : ℝ) (p : ℤ × ℤ) :
    Real.exp (-2 * Real.pi ^ 2 * t * form p) = multiplier t ^ (form p).toNat := by
  rw [multiplier, ← Real.exp_nat_mul]
  congr 1
  have : (((form p).toNat : ℤ) : ℝ) = form p := by rw [Int.toNat_of_nonneg (form_nonneg p)]
  rw [Int.cast_natCast] at this
  rw [this]
  ring

/-- The value at the grid point with indices `m` and `n`. -/
def wave (q : ℝ) (m n : ℤ) : ℝ := averageR q 0 (phase m) (phase n)

theorem phase_pow_re (m : ℤ) (h : ℕ) :
    (phase m ^ h).re = Real.cos (h * (2 * Real.pi * (m / 2 ^ 17))) := by
  rw [← phase_mul, phase_re]
  congr 1
  push_cast
  ring

theorem phase_pow_im (m : ℤ) (h : ℕ) :
    (phase m ^ h).im = Real.sin (h * (2 * Real.pi * (m / 2 ^ 17))) := by
  rw [← phase_mul, phase_im]
  congr 1
  push_cast
  ring

theorem truncated_grid (t : ℝ) (m n : ℤ) :
    truncated t (m / 2 ^ 17) (n / 2 ^ 17) = wave (multiplier t) m n := by
  rw [truncated, sum_retained]
  simp only [exp_form]
  generalize multiplier t = q
  have hc : ∀ p : ℤ × ℤ, Real.cos (2 * Real.pi * (p.1 * (m / 2 ^ 17) + p.2 * (n / 2 ^ 17))) =
      Real.cos (p.1 * (2 * Real.pi * (m / 2 ^ 17))) * Real.cos (p.2 * (2 * Real.pi *
          (n / 2 ^ 17))) -
      Real.sin (p.1 * (2 * Real.pi * (m / 2 ^ 17))) *
        Real.sin (p.2 * (2 * Real.pi * (n / 2 ^ 17))) := fun p => by
    rw [← Real.cos_add]
    congr 1
    ring
  simp only [hc]
  simp only [wave, averageR, coefR, dampR, featR, phase_pow_re, phase_pow_im]
  generalize 2 * Real.pi * ((m : ℝ) / 2 ^ 17) = a
  generalize 2 * Real.pi * ((n : ℝ) / 2 ^ 17) = b
  simp [sum_range_succ, entryR, weightR, retainedList, form, neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-! ### Averages -/

/-- The points of a block of side `2^k` relative to its center. -/
def offset (k a : ℕ) : ℤ := 2 * a + 1 - 2 ^ k

theorem sum_range_two_pow_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℤ → M) :
    ∑ a ∈ range (2 ^ (k + 1)), f (offset (k + 1) a) =
      ∑ a ∈ range (2 ^ k), f (offset k a - 2 ^ k) + ∑ a ∈ range (2 ^ k), f (offset k a + 2 ^ k) :=
          by
  rw [pow_succ, mul_two, sum_range_add]
  refine congrArg₂ _ (sum_congr rfl fun a _ => ?_) (sum_congr rfl fun a _ => ?_) <;>
  · congr 1
    simp only [offset]
    push_cast
    ring

theorem sum_phase (h k : ℕ) (m : ℤ) :
    ∑ a ∈ range (2 ^ k), phase (m + offset k a) ^ h = (2 ^ k * dampR h k : ℝ) * phase m ^ h := by
  induction k generalizing m with
  | zero => simp [offset, dampR]
  | succ k ih =>
    rw [sum_range_two_pow_succ k fun x => phase (m + x) ^ h]
    have e1 : ∀ a, m + (offset k a - 2 ^ k) = (m - 2 ^ k) + offset k a := fun a => by ring
    have e2 : ∀ a, m + (offset k a + 2 ^ k) = (m + 2 ^ k) + offset k a := fun a => by ring
    simp only [e1, e2, ih]
    rw [sub_eq_add_neg, phase_add, phase_add, phase_neg, mul_pow, mul_pow, ← map_pow, dampR, dampR,
      prod_range_succ]
    have h2 := Complex.add_conj (phase (2 ^ k) ^ h)
    push_cast at h2 ⊢
    rw [pow_succ]
    linear_combination (2 ^ k * (∏ l ∈ range k, ((phase (2 ^ l) ^ h).re : ℂ)) * phase m ^ h) * h2

theorem sum_featR (k : ℕ) (m : ℤ) (i : ℕ) :
    ∑ a ∈ range (2 ^ k), featR (phase (m + offset k a)) i =
      2 ^ k * dampR (freq i) k * featR (phase m) i := by
  by_cases hi : i ≤ 4
  · have := congrArg Complex.re (sum_phase i k m)
    rw [Complex.re_sum, Complex.re_ofReal_mul] at this
    simpa only [featR, freq, ble_true hi, hi, ite_true] using this
  · have := congrArg Complex.im (sum_phase (i - 4) k m)
    rw [Complex.im_sum, Complex.im_ofReal_mul] at this
    simpa only [featR, freq, ble_false (not_le.1 hi), hi, ite_false] using this

/-- The sum of the values over a block. -/
theorem sum_block (q : ℝ) (k : ℕ) (m n : ℤ) :
    ∑ a ∈ range (2 ^ k), ∑ b ∈ range (2 ^ k), wave q (m + offset k a) (n + offset k b) =
      4 ^ k * averageR q k (phase m) (phase n) := by
  have h : ∀ x y, wave q x y =
      ∑ i ∈ range 9, ∑ j ∈ range 9, entryR q i j * (featR (phase x) j * featR (phase y) i) := by
    intro x y
    simp only [wave, averageR, coefR, dampR, range_zero, prod_empty, mul_one, sum_mul, mul_assoc]
  calc _ = ∑ i ∈ range 9, ∑ j ∈ range 9, entryR q i j *
        ((∑ a ∈ range (2 ^ k), featR (phase (m + offset k a)) j) *
          ∑ b ∈ range (2 ^ k), featR (phase (n + offset k b)) i) := by
        simp only [h]
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul_sum, mul_sum]
        exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
    _ = _ := by
        simp only [sum_featR, averageR, coefR, mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        rw [this]
        ring

/-! ### The stopping rule -/

theorem sum_frequencies : ∑ p ∈ retained, (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (1 / 4) ^ (form p).toNat ≤
    6 / 5 := by
  rw [sum_retained]
  simp [retainedList, form]
  norm_num

/-- The oscillation, with the constant `2 π (6 / 5)` of the paper. -/
theorem wave_sub {t : ℝ} (ht : multiplier t ≤ 1 / 4) {d : ℝ} {m n m' n' : ℤ}
    (hm : |(m : ℝ) - m'| ≤ d) (hn : |(n : ℝ) - n'| ≤ d) :
    |wave (multiplier t) m n - wave (multiplier t) m' n'| ≤ 2 * Real.pi * (6 / 5) * (d / 2 ^ 17) :=
        by
  have hd : 0 ≤ d := (abs_nonneg _).trans hm
  have hpi := Real.pi_pos
  rw [← truncated_grid, ← truncated_grid, truncated, truncated, ← sum_sub_distrib]
  have key : ∀ p ∈ retained, |Real.exp (-2 * Real.pi ^ 2 * t * form p) *
        Real.cos (2 * Real.pi * (p.1 * (m / 2 ^ 17) + p.2 * (n / 2 ^ 17))) -
      Real.exp (-2 * Real.pi ^ 2 * t * form p) *
        Real.cos (2 * Real.pi * (p.1 * (m' / 2 ^ 17) + p.2 * (n' / 2 ^ 17)))| ≤
      (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (1 / 4) ^ (form p).toNat * (2 * Real.pi * (d / 2 ^ 17)) := by
    intro p _
    rw [← mul_sub, abs_mul, exp_form, abs_of_pos (pow_pos (multiplier_pos t) _)]
    have h1 : multiplier t ^ (form p).toNat ≤ (1 / 4) ^ (form p).toNat :=
      pow_le_pow_left₀ (multiplier_pos t).le ht _
    have h2 := Real.abs_cos_sub_cos_le (2 * Real.pi * (p.1 * (m / 2 ^ 17) + p.2 * (n / 2 ^ 17)))
      (2 * Real.pi * (p.1 * (m' / 2 ^ 17) + p.2 * (n' / 2 ^ 17)))
    have h3 : |2 * Real.pi * (p.1 * (m / 2 ^ 17) + p.2 * (n / 2 ^ 17)) -
        2 * Real.pi * (p.1 * (m' / 2 ^ 17) + p.2 * (n' / 2 ^ 17))| ≤
        (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (2 * Real.pi * (d / 2 ^ 17)) := by
      have e : 2 * Real.pi * (p.1 * ((m : ℝ) / 2 ^ 17) + p.2 * (n / 2 ^ 17)) -
          2 * Real.pi * (p.1 * (m' / 2 ^ 17) + p.2 * (n' / 2 ^ 17)) =
          2 * Real.pi / 2 ^ 17 * (p.1 * ((m : ℝ) - m') + p.2 * ((n : ℝ) - n')) := by ring
      rw [e, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 2 * Real.pi / 2 ^ 17 * (|(p.1 : ℝ)| * d + |(p.2 : ℝ)| * d) := by
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
            rw [abs_mul, abs_mul]
            gcongr
        _ = _ := by ring
    calc _ ≤ (1 / 4) ^ (form p).toNat * ((|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (2 * Real.pi *
          (d / 2 ^ 17))) :=
          mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  rw [← sum_mul]
  calc _ ≤ 6 / 5 * (2 * Real.pi * (d / 2 ^ 17)) :=
        mul_le_mul_of_nonneg_right sum_frequencies (by positivity)
    _ = _ := by ring

/-- The sum of the absolute values over a block of side `2^k` with center `(m, n)`. -/
def blockSum (q : ℝ) (k : ℕ) (m n : ℤ) : ℝ :=
  ∑ a ∈ range (2 ^ k), ∑ b ∈ range (2 ^ k), |wave q (m + offset k a) (n + offset k b)|

/-- A block is the disjoint union of its four children. -/
theorem blockSum_succ (q : ℝ) (k : ℕ) (m n : ℤ) : blockSum q (k + 1) m n =
    blockSum q k (m - 2 ^ k) (n - 2 ^ k) + blockSum q k (m - 2 ^ k) (n + 2 ^ k) +
      (blockSum q k (m + 2 ^ k) (n - 2 ^ k) + blockSum q k (m + 2 ^ k) (n + 2 ^ k)) := by
  have e1 : ∀ x a, x + (offset k a - 2 ^ k) = (x - 2 ^ k) + offset k a := fun x a => by ring
  have e2 : ∀ x a, x + (offset k a + 2 ^ k) = (x + 2 ^ k) + offset k a := fun x a => by ring
  simp only [blockSum]
  rw [sum_range_two_pow_succ k fun x => ∑ b ∈ range (2 ^ (k + 1)),
    |wave q (m + x) (n + offset (k + 1) b)|]
  simp only [fun y => sum_range_two_pow_succ k fun x => |wave q y (n + x)|, sum_add_distrib, e1, e2]

/-- A function whose mean exceeds its oscillation has constant sign. -/
theorem sum_abs_of_large {ι : Type*} {s : Finset ι} {f : ι → ℝ} {A δ : ℝ}
    (hA : ∑ x ∈ s, f x = s.card * A) (hδ : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ δ) (h : δ < |A|) :
    ∑ x ∈ s, |f x| = s.card * |A| := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h1 : ∀ x ∈ s, |f x - A| ≤ δ := by
    intro x hx
    have : (s.card : ℝ) * (f x - A) = ∑ y ∈ s, (f x - f y) := by
      rw [sum_sub_distrib, hA, sum_const, nsmul_eq_mul]
      ring
    have h2 : (s.card : ℝ) * |f x - A| ≤ s.card * δ := by
      rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, this]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y hy => hδ x hx y hy).trans ?_)
      rw [sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h2 hc
  rcases le_total 0 A with hA0 | hA0
  · rw [abs_of_nonneg hA0] at h ⊢
    rw [← hA]
    refine sum_congr rfl fun x hx => abs_of_nonneg ?_
    linarith [(abs_le.1 (h1 x hx)).1]
  · rw [abs_of_nonpos hA0] at h ⊢
    rw [mul_neg, ← hA, ← sum_neg_distrib]
    refine sum_congr rfl fun x hx => abs_of_nonpos ?_
    linarith [(abs_le.1 (h1 x hx)).2]

theorem offset_sub {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) (m : ℤ) :
    |((m + offset k a : ℤ) : ℝ) - ((m + offset k b : ℤ) : ℝ)| ≤ 2 * 2 ^ k := by
  have h1 : (a : ℝ) < 2 ^ k := by exact_mod_cast ha
  have h2 : (b : ℝ) < 2 ^ k := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  simp only [offset]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The stopping rule: the threshold `(754 / 100) * 2^k / 2^16` for the exact average. -/
theorem block_of_large {t : ℝ} (ht : multiplier t ≤ 1 / 4) {k : ℕ} {m n : ℤ}
    (h : 754 / 100 * (2 ^ k / 2 ^ 16) < |averageR (multiplier t) k (phase m) (phase n)|) :
    blockSum (multiplier t) k m n = 4 ^ k * |averageR (multiplier t) k (phase m) (phase n)| := by
  have hcard : ((range (2 ^ k) ×ˢ range (2 ^ k)).card : ℝ) = 4 ^ k := by
    rw [card_product, card_range]
    push_cast
    rw [← mul_pow]
    norm_num
  have := sum_abs_of_large (s := range (2 ^ k) ×ˢ range (2 ^ k))
    (f := fun x => wave (multiplier t) (m + offset k x.1) (n + offset k x.2))
    (A := averageR (multiplier t) k (phase m) (phase n)) (δ := 754 / 100 * (2 ^ k / 2 ^ 16))
    (by rw [sum_product, hcard]; exact sum_block _ _ _ _) (fun x hx y hy => by
      rw [mem_product, mem_range, mem_range] at hx hy
      refine (wave_sub ht (offset_sub hx.1 hy.1 m) (offset_sub hx.2 hy.2 n)).trans ?_
      have hpi := Real.pi_lt_d6
      calc 2 * Real.pi * (6 / 5) * (2 * 2 ^ k / 2 ^ 17) =
            2 * Real.pi * (6 / 5) * (2 ^ k / 2 ^ 16) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith) h
  rw [sum_product, hcard] at this
  exact this

end

end ReflectedFiber.TriangleCertificate
