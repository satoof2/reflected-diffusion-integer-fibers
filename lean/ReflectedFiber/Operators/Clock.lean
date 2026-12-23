module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring

/-! Scalar comparison on the entire half-lazy spectrum, including its upper endpoint. -/

@[expose] public section

open Filter Topology

namespace ReflectedFiber.Operators

private theorem clock_power_error {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (j : ℕ) :
    |(1 - u) ^ j - Real.exp (-(j : ℝ) * u)| ≤ u ^ 2 * j := by
  have hbase : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have hexp : 0 ≤ Real.exp (-u) := Real.exp_nonneg _
  have hexp' : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hstep : |1 - u - Real.exp (-u)| ≤ u ^ 2 := by
    rw [abs_sub_comm]
    simpa only [show Real.exp (-u) - (1 - u) = Real.exp (-u) - 1 - -u by ring, neg_sq]
      using Real.abs_exp_sub_one_sub_id_le
        (show |-u| ≤ 1 by rwa [abs_neg, abs_of_nonneg hu])
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  calc
    _ ≤ |1 - u - Real.exp (-u)| * j * max |1 - u| |Real.exp (-u)| ^ (j - 1) :=
      abs_pow_sub_pow_le _ _ _
    _ ≤ u ^ 2 * j * 1 := by
      gcongr
      exact pow_le_one₀ (by positivity) (by simpa [abs_of_nonneg hbase, abs_of_nonneg hexp] using hexp')
    _ = _ := mul_one _

/-- Uniform scalar convergence on any positive compact time interval. The parameter `q k`
is the square of the spatial scale. -/
theorem discrete_clock {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc 0 (q k),
      |(1 - x / q k) ^ ⌊t * q k⌋₊ - Real.exp (-t * x)| < ε := by
  obtain ⟨z, hz⟩ := eventually_atBot.mp
    (Real.tendsto_exp_atBot.eventually_lt_const (show 0 < ε / 2 by positivity))
  let B := (|z| + 1) / (a / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hzB : -(a / 2) * B ≤ z := by
    unfold B
    have heq : -(a / 2) * ((|z| + 1) / (a / 2)) = -(|z| + 1) := by
      field_simp [ha.ne']
    rw [heq]
    linarith [neg_abs_le z]
  filter_upwards [hq.eventually_ge_atTop (max 1 (2 / a)),
    hq.eventually_gt_atTop ((b * B ^ 2 + B) / ε)] with k hqk hlarge t ht x hx
  let Q := q k
  let j := ⌊t * Q⌋₊
  let u := x / Q
  have hQ : 0 < Q := zero_lt_one.trans_le ((le_max_left _ _).trans hqk)
  have h2 : 2 ≤ a * Q := by
    have := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hqk)
    simpa [mul_comm] using this
  have ht0 := ha.trans_le ht.1
  have hu : 0 ≤ u := div_nonneg hx.1 hQ.le
  have hu' : u ≤ 1 := (div_le_iff₀ hQ).2 (by simpa using hx.2)
  have hj : (j : ℝ) ≤ t * Q := Nat.floor_le (mul_nonneg ht0.le hQ.le)
  have hj' : t * Q < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hratio : a / 2 ≤ (j : ℝ) / Q := by
    apply (le_div_iff₀ hQ).2
    linarith [mul_le_mul_of_nonneg_right ht.1 hQ.le]
  have hround : 0 ≤ t - (j : ℝ) / Q :=
    sub_nonneg.mpr ((div_le_iff₀ hQ).2 hj)
  have hround' : t - (j : ℝ) / Q ≤ 1 / Q := by
    rw [sub_le_iff_le_add, ← add_div]
    exact (le_div_iff₀ hQ).2 (by simpa [add_comm] using hj'.le)
  have heq : -(j : ℝ) * u = -((j : ℝ) / Q) * x := by
    dsimp [u]
    ring
  by_cases hxB : x ≤ B
  · have huB : u ≤ B / Q := div_le_div_of_nonneg_right hxB hQ.le
    have hjB : (j : ℝ) ≤ b * Q := hj.trans (mul_le_mul_of_nonneg_right ht.2 hQ.le)
    have hp : u ^ 2 * j ≤ b * B ^ 2 / Q := calc
      _ ≤ (B / Q) ^ 2 * (b * Q) :=
        mul_le_mul (pow_le_pow_left₀ hu huB 2) hjB (Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp [hQ.ne']
    have hgap : 0 ≤ (t - (j : ℝ) / Q) * x := mul_nonneg hround hx.1
    have hexp : |Real.exp (-(j : ℝ) * u) - Real.exp (-t * x)| ≤ B / Q := by
      rw [heq, show -t * x = -((j : ℝ) / Q) * x + -((t - (j : ℝ) / Q) * x) by ring,
        Real.exp_add, ← mul_one_sub, abs_mul, Real.abs_exp,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hgap)))]
      have hh : 1 - Real.exp (-((t - (j : ℝ) / Q) * x)) ≤ (t - (j : ℝ) / Q) * x := by
        linarith [Real.add_one_le_exp (-((t - (j : ℝ) / Q) * x))]
      calc
        _ ≤ 1 * ((t - (j : ℝ) / Q) * x) := by
          have hh' : Real.exp (-((j : ℝ) / Q) * x) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (by positivity)) hx.1)
          exact mul_le_mul hh' hh (sub_nonneg.mpr
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hgap))) zero_le_one
        _ ≤ B / Q := by
          simpa [div_eq_mul_inv, mul_comm] using
            (mul_le_mul hround' hxB hx.1 (by positivity : 0 ≤ 1 / Q))
    calc
      _ ≤ |(1 - u) ^ j - Real.exp (-(j : ℝ) * u)| +
          |Real.exp (-(j : ℝ) * u) - Real.exp (-t * x)| := abs_sub_le _ _ _
      _ ≤ b * B ^ 2 / Q + B / Q := add_le_add ((clock_power_error hu hu' j).trans hp) hexp
      _ < ε := by
        rw [← add_div, div_lt_iff₀ hQ]
        exact (div_lt_iff₀ hε).1 hlarge |>.trans_eq (mul_comm _ _)
  · have htail : Real.exp (-(a / 2) * x) < ε / 2 :=
      hz _ ((mul_le_mul_of_nonpos_left (le_of_not_ge hxB) (by linarith)).trans hzB)
    have hpow : (1 - u) ^ j ≤ Real.exp (-(a / 2) * x) := calc
      _ ≤ Real.exp (-u) ^ j := pow_le_pow_left₀ (sub_nonneg.mpr hu')
        (by linarith [Real.add_one_le_exp (-u)]) _
      _ = Real.exp (-(j : ℝ) * u) := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]
      _ ≤ _ := by
        rw [heq]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hratio) hx.1)
    have hheat : Real.exp (-t * x) ≤ Real.exp (-(a / 2) * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg ((show a / 2 ≤ a by linarith).trans ht.1)) hx.1)
    exact (abs_sub _ _).trans_lt (by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hu') _), Real.abs_exp]
      linarith)

end ReflectedFiber.Operators
