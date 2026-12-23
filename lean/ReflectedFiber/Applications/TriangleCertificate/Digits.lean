module

public import ReflectedFiber.Applications.TriangleCertificate.Compute
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of the operations on packed digits

* `middle_eq`: the middle digit of the product of two packed vectors is their scalar product.
* `digitDiv_eq`: `digitDiv` divides every digit by `2^64` and rounds down.
* `absSum_eq`: `absSum` is the sum of the absolute values of the digits.

All statements are identities between integers.
-/

@[expose] public section

open Finset

namespace ReflectedFiber.TriangleCertificate

/-- The number with digits `d 0, ..., d (n - 1)` in base `W`. -/
def digits (W n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ range n, d i * W ^ i

theorem digits_succ (W n : ℕ) (d : ℕ → ℕ) : digits W (n + 1) d = digits W n d + d n * W ^ n :=
  sum_range_succ _ _

theorem digits_congr {W n : ℕ} {d e : ℕ → ℕ} (h : ∀ i < n, d i = e i) :
    digits W n d = digits W n e :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem mul_digits (W n c : ℕ) (d : ℕ → ℕ) :
    c * digits W n d = digits W n fun i => c * d i := by
  simp only [digits, mul_sum, mul_assoc]

theorem digits_lt {W n : ℕ} {d : ℕ → ℕ} (hd : ∀ i < n, d i < W) : digits W n d < W ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 : (d n + 1) * W ^ n ≤ W * W ^ n := Nat.mul_le_mul_right _ (hd n (by omega))
    rw [digits_succ, pow_succ']
    linarith

/-- One digit. -/
theorem digits_get {W n m : ℕ} {d : ℕ → ℕ} (hd : ∀ i < n, d i < W) (hm : m < n) :
    digits W n d / W ^ m % W = d m := by
  have hW : 0 < W := (Nat.zero_le _).trans_lt (hd m hm)
  have key : ∃ r, digits W n d = digits W m d + W ^ m * (d m + W * r) := by
    clear hd
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · obtain ⟨r, hr⟩ := ih h
        refine ⟨r + d n * W ^ (n - m - 1), ?_⟩
        rw [digits_succ, hr]
        have : W ^ n = W ^ m * (W * W ^ (n - m - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [this]
        ring
      · exact ⟨0, by rw [digits_succ]; ring⟩
  obtain ⟨r, hr⟩ := key
  rw [hr, Nat.add_mul_div_left _ _ (pow_pos hW m),
    Nat.div_eq_of_lt (digits_lt fun i hi => hd i (hi.trans hm)), zero_add,
        Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hd m hm)]

theorem land_add {k a b c d : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (a + b * 2 ^ k) &&& (c + d * 2 ^ k) = (a &&& c) + (b &&& d) * 2 ^ k := by
  have h : ∀ x y : ℕ, x + y * 2 ^ k = 2 ^ k * y + x := fun x y => by ring
  apply Nat.eq_of_testBit_eq
  intro j
  rw [h, h, h, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_le_left.trans_lt ha)]
  split <;> rw [Nat.testBit_and]

/-- The bitwise conjunction acts on the digits. -/
theorem land_digits {w n : ℕ} {d e : ℕ → ℕ} (hd : ∀ i < n, d i < 2 ^ w) (he : ∀ i < n,
    e i < 2 ^ w) :
    digits (2 ^ w) n d &&& digits (2 ^ w) n e = digits (2 ^ w) n fun i => d i &&& e i := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have h1 := digits_lt fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have h2 := digits_lt fun i hi => he i (Nat.lt_succ_of_lt hi)
    rw [← pow_mul] at h1 h2
    rw [digits_succ, digits_succ, digits_succ, ← ih (fun i hi => hd i (by omega))
      fun i hi => he i (by omega), ← pow_mul, land_add h1 h2]

/-- The sum of the digits. -/
theorem digits_mod {W n : ℕ} {d : ℕ → ℕ} (hW : 1 ≤ W) (h : ∑ i ∈ range n, d i < W - 1) :
    digits W n d % (W - 1) = ∑ i ∈ range n, d i := by
  have h1 : W ≡ 1 [MOD W - 1] := ((Nat.modEq_iff_dvd' hW).2 dvd_rfl).symm
  have h2 : digits W n d ≡ ∑ i ∈ range n, d i [MOD W - 1] := by
    clear h
    induction n with
    | zero => simp [digits, Nat.ModEq]
    | succ n ih =>
      rw [digits_succ, sum_range_succ]
      have := (h1.pow n).mul_left (d n)
      rw [one_pow, mul_one] at this
      exact ih.add this
  unfold Nat.ModEq at h2
  rw [h2, Nat.mod_eq_of_lt h]

theorem ones_eq {W : ℕ} (hW : 2 ≤ W) (n : ℕ) : ones W n = digits W n fun _ => 1 := by
  simp only [digits, one_mul]
  exact (Nat.geomSum_eq hW n).symm

theorem mul_ones {W : ℕ} (hW : 2 ≤ W) (n c : ℕ) : Nat.mul c (ones W n) = digits W n fun _ => c := by
  rw [ones_eq hW]
  exact (mul_digits W n c _).trans (by simp)

/-- Adding a bias makes the digits nonnegative. -/
theorem toNat_bias {W : ℕ} (hW : 2 ≤ W) {n c : ℕ} {f : ℕ → ℤ} {V : ℤ}
    (hV : V = ∑ i ∈ range n, f i * (W : ℤ) ^ i) (hf : ∀ i < n, 0 ≤ f i + c) :
    Int.toNat (Int.add V (Int.ofNat (Nat.mul c (ones W n)))) =
      digits W n fun i => (f i + c).toNat := by
  have h : V + (digits W n fun _ => c : ℕ) = (digits W n fun i => (f i + c).toNat : ℕ) := by
    rw [hV, digits, digits, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    push_cast
    rw [Int.toNat_of_nonneg (hf i (mem_range.1 hi))]
    ring
  rw [mul_ones hW]
  exact (congrArg Int.toNat h).trans (Int.toNat_natCast _)

theorem two_le_pow {w : ℕ} (hw : 1 ≤ w) : 2 ≤ 2 ^ w := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw

theorem digitDiv_eq {w : ℕ} (hw : 132 ≤ w) {f : ℕ → ℤ} {V : ℤ}
    (hV : V = ∑ i ∈ range 32, f i * ((2 ^ w : ℕ) : ℤ) ^ i) (hf : ∀ i < 32, |f i| ≤ 2 ^ 130) :
    digitDiv (2 ^ w) V = ∑ i ∈ range 32, rdiv (f i) * ((2 ^ w : ℕ) : ℤ) ^ i := by
  have hW : 2 ≤ 2 ^ w := two_le_pow (by omega)
  have hw' : 2 ^ 132 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hb : ∀ i < 32, 0 ≤ f i + ((2 ^ 130 : ℕ) : ℤ) ∧ f i + ((2 ^ 130 : ℕ) : ℤ) ≤ 2 ^ 131 := by
    intro i hi
    have := abs_le.1 (hf i hi)
    push_cast
    constructor <;> linarith
  set d : ℕ → ℕ := fun i => (f i + ((2 ^ 130 : ℕ) : ℤ)).toNat with hd
  have hdlt : ∀ i < 32, d i < 2 ^ w := by
    intro i hi
    have := hb i hi
    have h3 : d i ≤ 2 ^ 131 := by simp only [hd]; omega
    omega
  have h1 := toNat_bias hW (c := 2 ^ 130) hV fun i hi => (hb i hi).1
  have h2 : digits (2 ^ w) 32 d &&& digits (2 ^ w) 32 (fun _ => 18446744073709551615) =
      digits (2 ^ w) 32 fun i => d i % 2 ^ 64 := by
    rw [land_digits hdlt fun i _ => by omega]
    exact digits_congr fun i _ => Nat.and_two_pow_sub_one_eq_mod (d i) 64
  have h3 : digits (2 ^ w) 32 d - (digits (2 ^ w) 32 fun i => d i % 2 ^ 64) =
      18446744073709551616 * digits (2 ^ w) 32 fun i => d i / 2 ^ 64 := by
    apply Nat.sub_eq_of_eq_add
    rw [mul_digits, digits, digits, digits, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    congr 1
    omega
  have h4 : digitDiv (2 ^ w) V = ((digits (2 ^ w) 32 fun i => d i / 2 ^ 64 : ℕ) : ℤ) -
      ((digits (2 ^ w) 32 fun _ => 2 ^ 66 : ℕ) : ℤ) := by
    have h5 : ∀ x y z : ℕ, x = 18446744073709551616 * y →
        Int.sub (Int.ofNat (Nat.div x 18446744073709551616)) (Int.ofNat z) = (y : ℤ) - z := by
      rintro _ y z rfl
      change ((18446744073709551616 * y / 18446744073709551616 : ℕ) : ℤ) - z = _
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
    unfold digitDiv
    rw [mul_ones hW _ 18446744073709551615]
    refine (h5 _ _ _ ?_).trans (by rw [mul_ones hW]; rfl)
    refine Eq.trans ?_ h3
    rw [← h2]
    exact congrArg (fun D => D - (D &&& digits (2 ^ w) 32 fun _ => 18446744073709551615)) h1
  rw [h4, digits, digits, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h6 := hb i (mem_range.1 hi)
  have h7 : rdiv (f i) = f i / 18446744073709551616 := rfl
  have h8 : ((d i / 2 ^ 64 : ℕ) : ℤ) - ((2 ^ 66 : ℕ) : ℤ) = rdiv (f i) := by
    rw [h7]
    simp only [hd]
    omega
  rw [← h8]
  push_cast
  ring

theorem baseX_eq : baseX = 2 ^ 208 := rfl

/-- `absSum` for any number of digits. -/
theorem absSum_aux {n D B : ℕ} (hn : n * 2 ^ 195 < 2 ^ 208 - 1) {f : ℕ → ℤ}
    (hf : ∀ i < n, |f i| < 2 ^ 194)
    (hD : D = digits (2 ^ 208) n fun i => (f i + ((2 ^ 194 : ℕ) : ℤ)).toNat)
    (hB : B = digits (2 ^ 208) n fun _ => 2 ^ 194) :
    2 * ((D &&& ((D &&& B) - (D &&& B) / 2 ^ 194)) % (2 ^ 208 - 1)) + n * 2 ^ 194 -
      D % (2 ^ 208 - 1) = ∑ i ∈ range n, (f i).natAbs := by
  have hb : ∀ i < n, 0 ≤ f i + ((2 ^ 194 : ℕ) : ℤ) ∧ f i + ((2 ^ 194 : ℕ) : ℤ) < 2 ^ 195 := by
    intro i hi
    have := abs_lt.1 (hf i hi)
    push_cast
    constructor <;> linarith
  set d : ℕ → ℕ := fun i => (f i + ((2 ^ 194 : ℕ) : ℤ)).toNat with hd
  have hdlt : ∀ i < n, d i < 2 ^ 195 := by
    intro i hi
    have := hb i hi
    simp only [hd]
    omega
  have hdlt' : ∀ i < n, d i < 2 ^ 208 := fun i hi => (hdlt i hi).trans (by norm_num)
  set b : ℕ → ℕ := fun i => if 2 ^ 194 ≤ d i then 1 else 0 with hbdef
  have hH : D &&& B = 2 ^ 194 * digits (2 ^ 208) n b := by
    rw [hD, hB, mul_digits, land_digits hdlt' fun _ _ => by norm_num]
    refine digits_congr fun i hi => ?_
    have h3 := hdlt i hi
    have h4 : (d i).testBit 194 = decide (2 ^ 194 ≤ d i) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      congr 1
      apply propext
      omega
    simp only [Nat.and_two_pow, h4, hbdef]
    by_cases h : 2 ^ 194 ≤ d i
    · rw [ite_eq_left h, decide_eq_true h]
      rfl
    · rw [ite_eq_right h, decide_eq_false h]
      rfl
  have hM : 2 ^ 194 * digits (2 ^ 208) n b - digits (2 ^ 208) n b =
      digits (2 ^ 208) n fun i => b i * (2 ^ 194 - 1) := by
    have : (digits (2 ^ 208) n fun i => b i * (2 ^ 194 - 1)) =
        (2 ^ 194 - 1) * digits (2 ^ 208) n b := by
      rw [mul_digits]
      exact digits_congr fun i _ => mul_comm _ _
    rw [this, Nat.sub_mul, one_mul]
  have hP : D &&& (digits (2 ^ 208) n fun i => b i * (2 ^ 194 - 1)) =
      digits (2 ^ 208) n fun i => (f i).toNat := by
    rw [hD, land_digits hdlt' fun i _ => by simp only [hbdef]; split <;> norm_num]
    refine digits_congr fun i hi => ?_
    have h3 := hdlt i hi
    have h4 := hb i hi
    have h5 := abs_lt.1 (hf i hi)
    have h6 : (d i : ℤ) = f i + ((2 ^ 194 : ℕ) : ℤ) := Int.toNat_of_nonneg h4.1
    simp only [hbdef]
    split
    · rw [one_mul, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · rw [zero_mul, Nat.and_zero]
      omega
  have hs1 : ∑ i ∈ range n, (f i).toNat ≤ ∑ _i ∈ range n, 2 ^ 195 :=
    sum_le_sum fun i hi => by
      have := abs_lt.1 (hf i (mem_range.1 hi))
      omega
  have hs2 : ∑ i ∈ range n, d i ≤ ∑ _i ∈ range n, 2 ^ 195 :=
    sum_le_sum fun i hi => (hdlt i (mem_range.1 hi)).le
  rw [sum_const, card_range, smul_eq_mul] at hs1 hs2
  have m1 := digits_mod (W := 2 ^ 208) (by norm_num) (hs1.trans_lt hn)
  have m2 := digits_mod (W := 2 ^ 208) (by norm_num) (hs2.trans_lt hn)
  rw [hH, Nat.mul_div_cancel_left _ (by norm_num), hM, hP, m1, hD, m2]
  apply Nat.sub_eq_of_eq_add
  have h9 : ∑ i ∈ range n, ((f i).natAbs + d i) =
      ∑ i ∈ range n, (2 * (f i).toNat + 2 ^ 194) :=
    sum_congr rfl fun i hi => by
      have h4 := hb i (mem_range.1 hi)
      have h6 : (d i : ℤ) = f i + ((2 ^ 194 : ℕ) : ℤ) := Int.toNat_of_nonneg h4.1
      omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at h9
  rw [h9]

-- Otherwise the unifier evaluates integers with `1024` digits.
attribute [local irreducible] ones

theorem bias_eq : bias = Nat.mul (2 ^ 194) (ones baseX 1024) :=
  (fun _ => rfl : ∀ m, Nat.mul (Nat.pow 2 194) (ones baseX m) = Nat.mul (2 ^ 194) (ones baseX m)) _

theorem absSum_eq {f : ℕ → ℤ} {V : ℤ} (hV : V = ∑ i ∈ range 1024, f i * (baseX : ℤ) ^ i)
    (hf : ∀ i < 1024, |f i| < 2 ^ 194) : absSum V = ∑ i ∈ range 1024, (f i).natAbs := by
  have hW : 2 ≤ baseX := by rw [baseX_eq]; exact two_le_pow (by norm_num)
  have h1 := toNat_bias hW (c := 2 ^ 194) hV fun i hi => by
    have := abs_lt.1 (hf i hi)
    push_cast
    linarith
  have h0 := bias_eq.trans (mul_ones hW 1024 (2 ^ 194))
  rw [← bias_eq] at h1
  unfold absSum
  generalize bias = B at h0 h1 ⊢
  generalize Int.toNat (Int.add V (Int.ofNat B)) = D at h1 ⊢
  exact absSum_aux (by norm_num) hf h1 h0

theorem pack_nine (W : ℤ) (a : ℕ → ℤ) (l : List ℕ) :
    pack W (l.map a) = (l.zipIdx.map fun p => a p.1 * W ^ p.2).sum := by
  have : ∀ n, W ^ n * pack W (l.map a) = ((l.zipIdx n).map fun p => a p.1 * W ^ p.2).sum := by
    induction l with
    | nil => intro n; simp [pack]
    | cons x l ih =>
      intro n
      have h := ih (n + 1)
      simp only [List.map_cons, List.zipIdx_cons, List.sum_cons, ← h]
      change W ^ n * (a x + W * pack W (l.map a)) = _
      ring
  simpa using this 0

/-- The scalar product is the middle digit. -/
theorem middle_eq {a b : ℕ → ℤ} (h : ∀ i < 9, ∀ j < 9, |a i * b j| ≤ 2 ^ 196) :
    (middle (pack (Int.ofNat baseX) ([0, 1, 2, 3, 4, 5, 6, 7, 8].map a))
      (pack (Int.ofNat baseX) ([8, 7, 6, 5, 4, 3, 2, 1, 0].map b)) : ℤ) =
      ∑ i ∈ range 9, a i * b i + 2 ^ 200 := by
  have hW : 2 ≤ baseX := by rw [baseX_eq]; exact two_le_pow (by norm_num)
  set n : ℕ → ℤ := fun k => ∑ i ∈ range 9, if i ≤ k ∧ k ≤ i + 8 then a i * b (8 + i - k) else 0
    with hn
  have hV : (pack (Int.ofNat baseX) ([0, 1, 2, 3, 4, 5, 6, 7, 8].map a)) *
      (pack (Int.ofNat baseX) ([8, 7, 6, 5, 4, 3, 2, 1, 0].map b)) =
      ∑ k ∈ range 17, n k * (baseX : ℤ) ^ k := by
    rw [pack_nine, pack_nine]
    change _ = ∑ k ∈ range 17, n k * (Int.ofNat baseX) ^ k
    generalize Int.ofNat baseX = W
    simp [hn, sum_range_succ]
    ring
  have hle : ∀ k, |n k| ≤ 9 * 2 ^ 196 := by
    intro k
    calc |n k| ≤ ∑ i ∈ range 9, |if i ≤ k ∧ k ≤ i + 8 then a i * b (8 + i - k) else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range 9, 2 ^ 196 := by
          refine sum_le_sum fun i hi => ?_
          split_ifs with hc
          · exact h i (mem_range.1 hi) _ (by omega)
          · norm_num
      _ = _ := by simp
  have hb : ∀ k, 0 ≤ n k + ((2 ^ 200 : ℕ) : ℤ) ∧ n k + ((2 ^ 200 : ℕ) : ℤ) < 2 ^ 201 := by
    intro k
    have := abs_le.1 (hle k)
    push_cast
    constructor <;> linarith
  have h1 := toNat_bias hW (c := 2 ^ 200) hV fun i _ => (hb i).1
  have h2 := digits_get (W := baseX) (n := 17) (m := 8) (d := fun i => (n i +
      ((2 ^ 200 : ℕ) : ℤ)).toNat)
    (fun i _ => by rw [baseX_eq]; have := hb i; omega) (by norm_num)
  have h3 : middle (pack (Int.ofNat baseX) ([0, 1, 2, 3, 4, 5, 6, 7, 8].map a))
      (pack (Int.ofNat baseX) ([8, 7, 6, 5, 4, 3, 2, 1, 0].map b)) =
        (n 8 + ((2 ^ 200 : ℕ) : ℤ)).toNat := by
    rw [← h2, ← h1]
    rfl
  rw [h3, Int.toNat_of_nonneg (hb 8).1]
  simp [hn, sum_range_succ]

end ReflectedFiber.TriangleCertificate
