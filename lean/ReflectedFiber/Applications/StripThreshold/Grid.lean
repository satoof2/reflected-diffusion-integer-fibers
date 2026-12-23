import ReflectedFiber.Applications.StripModes.Kernel
import ReflectedFiber.Applications.StripThreshold.Crossing

/-!
# Integrating a shifted grid (Chapter 54, Section 1)

`paper/strip.tex` lines 121–133.  The average of a Lipschitz function over the shifted midpoint
grids of the strip agrees with its integral on `[0, 1]` up to `O(N⁻¹ + η²)`: the linear term in the
shift cancels because `∑ b_a = 0`.  Differentiability at the zeros of the kernel is not used.
-/

namespace ReflectedFiber.Applications.StripThreshold

open MeasureTheory intervalIntegral
open ReflectedFiber.Applications.StripSpeed (Box speed)
open ReflectedFiber.Applications.StripResidual
open ReflectedFiber.Applications.StripModes

noncomputable section

/-! ### Lipschitz functions on shifted grids -/

section Lipschitz

variable {g : ℝ → ℝ} {M : ℝ} (hg : ∀ x y, |g x - g y| ≤ M * |x - y|)

include hg

theorem lip_nonneg : 0 ≤ M := by
  have h := (abs_nonneg _).trans (hg 1 0)
  simpa using h

theorem lip_continuous : Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M, lip_nonneg hg⟩) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact hg x y

theorem abs_integral_sub_const_le {a b c r : ℝ} (hr : ∀ y ∈ Set.uIoc a b, |y - c| ≤ r) :
    |(∫ y in a..b, g y) - (b - a) * g c| ≤ M * r * |b - a| := by
  have hc := lip_continuous hg
  have e : (∫ y in a..b, g y) - (b - a) * g c = ∫ y in a..b, (g y - g c) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
  rw [e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const fun y hy => ?_
  rw [Real.norm_eq_abs]
  exact (hg y c).trans (mul_le_mul_of_nonneg_left (hr y hy) (lip_nonneg hg))

/-- `∫_d^{1+d} g - ∫_0^1 g = d (g(1) - g(0)) + O(d²)` for either sign of `d`
(`paper/strip.tex`: 123–127). -/
theorem abs_shift_integral_le (d : ℝ) :
    |(∫ y in d..(1 + d), g y) - (∫ y in (0 : ℝ)..1, g y) - d * (g 1 - g 0)| ≤ 2 * M * d ^ 2 := by
  have hi := fun a b => (lip_continuous hg).intervalIntegrable (μ := volume) a b
  have e : (∫ y in d..(1 + d), g y) =
      (∫ y in (0 : ℝ)..1, g y) + (∫ y in (1 : ℝ)..(1 + d), g y) - ∫ y in (0 : ℝ)..d, g y := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _), eq_sub_iff_add_eq, add_comm,
      integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h1 := abs_integral_sub_const_le hg (a := 1) (b := 1 + d) (c := 1) (r := |d|) fun y hy => by
    have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hy)
    simpa using this
  have h0 := abs_integral_sub_const_le hg (a := 0) (b := d) (c := 0) (r := |d|) fun y hy => by
    have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hy)
    simpa using this
  rw [show 1 + d - 1 = d by ring, mul_assoc, abs_mul_abs_self] at h1
  rw [sub_zero, mul_assoc, abs_mul_abs_self] at h0
  rw [e, show (∫ y in (0 : ℝ)..1, g y) + (∫ y in (1 : ℝ)..(1 + d), g y) - (∫ y in (0 : ℝ)..d, g y) -
      (∫ y in (0 : ℝ)..1, g y) - d * (g 1 - g 0) =
      ((∫ y in (1 : ℝ)..(1 + d), g y) - d * g 1) - ((∫ y in (0 : ℝ)..d, g y) - d * g 0) by ring]
  refine (abs_sub _ _).trans ((add_le_add h1 h0).trans_eq ?_)
  ring

/-- The midpoint rule on `[d, 1 + d]` (`paper/strip.tex`: 122). -/
theorem abs_midpoint_le (n : ℕ) (d : ℝ) :
    |(N n)⁻¹ * ∑ j : Fin (n + 1), g (((j.val : ℝ) + 1 / 2) / N n + d) - ∫ y in d..(1 + d), g y| ≤
      M * (N n)⁻¹ := by
  have hN := N_pos n
  let a : ℕ → ℝ := fun j => d + j / N n
  have hsum : ∑ j ∈ Finset.range (n + 1), (∫ y in a j..a (j + 1), g y) = ∫ y in d..(1 + d), g y := by
    rw [sum_integral_adjacent_intervals fun k _ => (lip_continuous hg).intervalIntegrable _ _]
    congr 1
    · simp [a]
    · have : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
      simp only [a, this, div_self hN.ne']
      ring
  have hcell : ∀ j : ℕ, |(∫ y in a j..a (j + 1), g y) -
      (N n)⁻¹ * g (((j : ℝ) + 1 / 2) / N n + d)| ≤ M * (N n)⁻¹ * (N n)⁻¹ := by
    intro j
    have hlen : a (j + 1) - a j = (N n)⁻¹ := by simp only [a]; push_cast; field_simp; ring
    have hinv : 0 < (N n)⁻¹ := inv_pos.mpr hN
    have h := abs_integral_sub_const_le hg (a := a j) (b := a (j + 1))
      (c := ((j : ℝ) + 1 / 2) / N n + d) (r := (N n)⁻¹) fun y hy => by
        rw [Set.uIoc_of_le (by linarith)] at hy
        have e : ((j : ℝ) + 1 / 2) / N n + d = a j + (N n)⁻¹ / 2 := by simp only [a]; field_simp; ring
        rw [e, abs_le]
        constructor <;> linarith [hy.1, hy.2]
    rwa [hlen, abs_of_pos hinv] at h
  rw [Finset.sum_range] at hsum
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => (abs_sub_comm _ _).trans_le (hcell j.val)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n + 1 : ℕ) : ℝ) = N n := by unfold N; push_cast; ring
  rw [this]
  field_simp

/-- Average over the whole strip. The linear shift terms cancel since `∑ b_a = 0`
(`paper/strip.tex`: 121–127). -/
theorem abs_grid_average_le {m n : ℕ} (hmn : m ≤ n) :
    |(h m * N n)⁻¹ * ∑ w : Box m n, g (coord m n w.1.val w.2.val) - ∫ y in (0 : ℝ)..1, g y| ≤
      M * delta m n := by
  have hN := N_pos n
  have hh := h_pos m
  have hM := lip_nonneg hg
  set I := ∫ y in (0 : ℝ)..1, g y
  let row : Fin (m + 1) → ℝ := fun a =>
    (N n)⁻¹ * ∑ j : Fin (n + 1), g (((j.val : ℝ) + 1 / 2) / N n + b m a.val / N n)
  have hbd : ∀ a : Fin (m + 1), |b m a.val / N n| ≤ eta m n / 4 := by
    intro a
    rw [abs_div, abs_of_pos hN]
    unfold eta
    calc |b m a.val| / N n ≤ h m / 4 / N n := by gcongr; exact abs_b_le m a
      _ = h m / N n / 4 := by ring
  have hrow : ∀ a, |row a - I - b m a.val / N n * (g 1 - g 0)| ≤
      M * (N n)⁻¹ + 2 * M * (eta m n / 4) ^ 2 := by
    intro a
    have h1 := abs_midpoint_le hg n (b m a.val / N n)
    have h2 := abs_shift_integral_le hg (b m a.val / N n)
    have h3 : (b m a.val / N n) ^ 2 ≤ (eta m n / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd a) 2
    have e : row a - I - b m a.val / N n * (g 1 - g 0) =
        (row a - ∫ y in (b m a.val / N n)..(1 + b m a.val / N n), g y) +
        ((∫ y in (b m a.val / N n)..(1 + b m a.val / N n), g y) - I -
          b m a.val / N n * (g 1 - g 0)) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 (h2.trans (by gcongr)))
  have hcard : ∑ _a : Fin (m + 1), (1 : ℝ) = h m := by simp [h]
  have hsplit : (h m * N n)⁻¹ * ∑ w : Box m n, g (coord m n w.1.val w.2.val) - I =
      (h m)⁻¹ * ∑ a, (row a - I - b m a.val / N n * (g 1 - g 0)) := by
    have hz : ∑ a : Fin (m + 1), b m a.val / N n * (g 1 - g 0) = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, sum_b_eq_zero]; simp
    have hI : ∑ _a : Fin (m + 1), I = h m * I := by simp [h]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hz, hI, sub_zero, mul_sub,
      inv_mul_cancel_left₀ hh.ne', Fintype.sum_prod_type]
    simp only [row]
    rw [← Finset.mul_sum, mul_inv, mul_assoc]
    congr 3
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    unfold coord
    rw [add_div]
  have hη0 := (eta_pos m n).le
  have hη := eta_le_one hmn
  have hη2 : eta m n ^ 2 ≤ eta m n ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (eta_pos m n) hη (by norm_num)
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  calc (h m)⁻¹ * |∑ a, (row a - I - b m a.val / N n * (g 1 - g 0))|
      ≤ (h m)⁻¹ * ∑ _a : Fin (m + 1), (M * (N n)⁻¹ + 2 * M * (eta m n / 4) ^ 2) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hrow a)
    _ = M * (N n)⁻¹ + M * (eta m n ^ 2 / 8) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : ((m + 1 : ℕ) : ℝ) = h m := by unfold h; push_cast; ring
        rw [this, inv_mul_cancel_left₀ hh.ne']
        ring
    _ ≤ M * delta m n := by
        unfold delta
        rw [← mul_add]
        have : 0 ≤ eta m n ^ 2 := sq_nonneg _
        gcongr
        linarith

end Lipschitz

/-! ### The kernel is Lipschitz (`paper/strip.tex`: 122) -/

/-- A Lipschitz constant for `G(q, ·)`, valid for every `q ≤ q₀`. -/
def lipG (q₀ : ℝ) : ℝ := ∑' j : ℕ, q₀ ^ (j + 1) * (((j : ℝ) + 1) * Real.pi)

theorem summable_lipG {q₀ : ℝ} (h0 : 0 ≤ q₀) (h1 : q₀ < 1) :
    Summable fun j : ℕ => q₀ ^ (j + 1) * (((j : ℝ) + 1) * Real.pi) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := q₀) (by rwa [Real.norm_eq_abs, abs_of_nonneg h0]))
  refine (h.mul_right Real.pi).congr fun j => ?_
  push_cast; ring

theorem lipG_nonneg {q₀ : ℝ} (h0 : 0 ≤ q₀) : 0 ≤ lipG q₀ :=
  tsum_nonneg fun j => by have := Real.pi_pos; positivity

theorem abs_G_sub_le {q q₀ : ℝ} (h0 : 0 ≤ q) (hq : q ≤ q₀) (h1 : q₀ < 1) (x y : ℝ) :
    |G q x - G q y| ≤ lipG q₀ * |x - y| := by
  have hpi := Real.pi_pos
  have hq1 := hq.trans_lt h1
  unfold G lipG
  rw [← (summable_term h0 hq1 x).tsum_sub (summable_term h0 hq1 y), ← tsum_mul_right]
  refine tsum_of_norm_bounded (f := fun j : ℕ =>
      q ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * x) -
        q ^ ((j + 1) ^ 2) * Real.cos (((j : ℝ) + 1) * Real.pi * y))
    ((summable_lipG (h0.trans hq) h1).mul_right |x - y|).hasSum
    fun j => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h0 _),
    mul_assoc (q₀ ^ (j + 1))]
  refine mul_le_mul ((pow_sq_le h0 hq1.le j).trans (pow_le_pow_left₀ h0 hq _)) ?_ (abs_nonneg _)
    (pow_nonneg (h0.trans hq) _)
  refine (Real.abs_cos_sub_cos_le _ _).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]

/-- `F_t(x, y) = G(q, x - y) + G(q, x + y)` with `q = e^{-π² D t}`. -/
theorem heatKernel_eq (m : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    heatKernel m t x y = G (qOf (speed m * t)) (x - y) + G (qOf (speed m * t)) (x + y) := by
  have hu : 0 < speed m * t := mul_pos (StripSpeed.speed_pos m) ht
  unfold heatKernel G
  rw [← (summable_term (qOf_pos _).le (qOf_lt_one hu) _).tsum_add
    (summable_term (qOf_pos _).le (qOf_lt_one hu) _), ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have e : qOf (speed m * t) ^ ((j + 1) ^ 2) = Real.exp (-(nu m (j + 1) * t)) := by
    unfold qOf nu
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [e, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  push_cast
  ring

theorem abs_heatKernel_sub_le (m : ℕ) {t q₀ : ℝ} (ht : 0 < t) (hq : qOf (speed m * t) ≤ q₀)
    (h1 : q₀ < 1) (x x' y y' : ℝ) :
    |heatKernel m t x y - heatKernel m t x' y'| ≤ 2 * lipG q₀ * (|x - x'| + |y - y'|) := by
  rw [heatKernel_eq m ht, heatKernel_eq m ht]
  have h2 := abs_G_sub_le (qOf_pos _).le hq h1 (x - y) (x' - y')
  have h3 := abs_G_sub_le (qOf_pos _).le hq h1 (x + y) (x' + y')
  have hL := lipG_nonneg ((qOf_pos _).le.trans hq)
  have h4 : |x - y - (x' - y')| ≤ |x - x'| + |y - y'| := by
    rw [show x - y - (x' - y') = (x - x') - (y - y') by ring]; exact abs_sub _ _
  have h5 : |x + y - (x' + y')| ≤ |x - x'| + |y - y'| := by
    rw [show x + y - (x' + y') = (x - x') + (y - y') by ring]; exact abs_add_le _ _
  have h6 := mul_le_mul_of_nonneg_left h4 hL
  have h7 := mul_le_mul_of_nonneg_left h5 hL
  rw [show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) from fun _ _ _ _ => by ring]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ### The worst starting point -/

/-- The continuum distance from the coordinate `x`. -/
theorem distance_eq (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Interval.distance (4 * (speed m * t)) x = 1 / 2 * ∫ y in (0 : ℝ)..1, |heatKernel m t x y| := by
  unfold Interval.distance
  rw [intervalIntegral.integral_div]
  simp_rw [series_eq, heatKernel_eq m ht]
  ring

theorem distance_zero (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Interval.distance (4 * (speed m * t)) 0 = dStar (speed m * t) := by
  have hu : 0 < 4 * (speed m * t) := by have := StripSpeed.speed_pos m; positivity
  rw [(Interval.endpoint hu 0).2]
  simp_rw [series_eq]
  rfl

theorem abs_gridTV_sub_distance_le {m n : ℕ} (hmn : m ≤ n) {t q₀ : ℝ} (ht : 0 < t)
    (hq : qOf (speed m * t) ≤ q₀) (h1 : q₀ < 1) (x : ℝ) :
    |gridTV m n t x - Interval.distance (4 * (speed m * t)) x| ≤ lipG q₀ * delta m n := by
  have h := abs_grid_average_le (g := fun y => |heatKernel m t x y|) (M := 2 * lipG q₀)
    (fun y y' => (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa using abs_heatKernel_sub_le m ht hq h1 x x y y')) hmn
  rw [distance_eq m ht, gridTV, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

theorem abs_distance_sub_zero_le (m : ℕ) {t q₀ : ℝ} (ht : 0 < t)
    (hq : qOf (speed m * t) ≤ q₀) (h1 : q₀ < 1) (x : ℝ) :
    dStar (speed m * t) - Interval.distance (4 * (speed m * t)) x ≤ lipG q₀ * |x| := by
  have hc : ∀ x, Continuous fun y => |heatKernel m t x y| := fun x =>
    lip_continuous (M := 2 * lipG q₀) fun y y' => (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa using abs_heatKernel_sub_le m ht hq h1 x x y y')
  rw [← distance_zero m ht, distance_eq m ht, distance_eq m ht, ← mul_sub,
    ← intervalIntegral.integral_sub ((hc 0).intervalIntegrable _ _) ((hc x).intervalIntegrable _ _)]
  have h := integral_mono (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (((hc 0).sub (hc x)).intervalIntegrable 0 1)
    ((continuous_const (y := 2 * lipG q₀ * |x|)).intervalIntegrable 0 1) fun y => by
      have h2 := abs_heatKernel_sub_le m ht hq h1 0 x y y
      have h3 := abs_sub_abs_le_abs_sub (heatKernel m t 0 y) (heatKernel m t x y)
      simp only [zero_sub, abs_neg, sub_self, abs_zero, add_zero] at h2
      exact h3.trans h2
  rw [intervalIntegral.integral_const] at h
  simp only [sub_zero, one_smul, Pi.sub_apply] at h
  linarith

/-- A state within `1/N` of the endpoint: `j = 0` and a label nearest `m / 2`
(`paper/strip.tex`: 129). -/
theorem exists_near_endpoint (m n : ℕ) :
    ∃ z : Box m n, |coord m n z.1.val z.2.val| ≤ (N n)⁻¹ := by
  refine ⟨(⟨m / 2, by omega⟩, ⟨0, by omega⟩), ?_⟩
  have hN := N_pos n
  have h1 : (m : ℝ) - 1 ≤ 2 * ((m / 2 : ℕ) : ℝ) := by
    have : m ≤ 2 * (m / 2) + 1 := by omega
    have := Nat.cast_le (α := ℝ).mpr this
    push_cast at this ⊢
    linarith
  have h2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by
    exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  simp only [coord, b]
  rw [abs_div, abs_of_pos hN, div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_pos.mpr hN).le ?_
  rw [abs_le]
  constructor <;> push_cast <;> linarith

/-- The worst discrete distance is `d_*(Dt) + O(δ)` on every compact time interval, uniformly on
the paper range (`paper/strip.tex`: 129–133). -/
theorem exists_worst_profile_error {t₀ : ℝ} (ht₀ : 0 < t₀) (t₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      ∀ s : ℕ, t₀ ≤ (s : ℝ) / (N n) ^ 2 → (s : ℝ) / (N n) ^ 2 ≤ t₁ →
        |(⨆ z, rowTV m n s z) - dStar (speed m * ((s : ℝ) / (N n) ^ 2))| ≤ C * delta m n := by
  obtain ⟨C, hC, hworst⟩ := exists_worstTV_error ht₀ t₁
  set q₀ := qOf (t₀ / 12)
  have hq₀ : q₀ < 1 := qOf_lt_one (by positivity)
  have hL : 0 ≤ lipG q₀ := lipG_nonneg (qOf_pos _).le
  refine ⟨C + 2 * lipG q₀, by positivity, fun n hn m hm s hlo hhi => ?_⟩
  have hmn : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := hm.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 : ℝ) / 5 ≤ 1))
    rw [Real.rpow_one] at this
    exact_mod_cast this
  set t : ℝ := (s : ℝ) / (N n) ^ 2
  have ht : 0 < t := ht₀.trans_le hlo
  have hq : qOf (speed m * t) ≤ q₀ := qOf_anti <| by
    have h1 := speed_ge_one_twelfth m
    nlinarith
  have hw := hworst n hn m hm s hlo hhi
  have hgrid : |(⨆ z : Box m n, gridTV m n t (coord m n z.1.val z.2.val)) - dStar (speed m * t)| ≤
      2 * lipG q₀ * delta m n := by
    have hδ := delta_pos m n
    have hLδ : 0 ≤ lipG q₀ * delta m n := by positivity
    have hu : 0 < 4 * (speed m * t) := by have := StripSpeed.speed_pos m; positivity
    rw [abs_le]
    constructor
    · obtain ⟨z, hz⟩ := exists_near_endpoint m n
      have hb : BddAbove (Set.range fun z : Box m n =>
        gridTV m n t (coord m n z.1.val z.2.val)) := (Set.finite_range _).bddAbove
      have h1 := le_ciSup hb z
      have h2 := (abs_le.mp (abs_gridTV_sub_distance_le hmn ht hq hq₀ (coord m n z.1.val z.2.val))).1
      have h3 := abs_distance_sub_zero_le m ht hq hq₀ (coord m n z.1.val z.2.val)
      have h4 := mul_le_mul_of_nonneg_left (hz.trans (inv_N_le_delta m n)) hL
      linarith
    · have : (⨆ z : Box m n, gridTV m n t (coord m n z.1.val z.2.val)) ≤
          dStar (speed m * t) + lipG q₀ * delta m n := ciSup_le fun z => by
        have h2 := (abs_le.mp
          (abs_gridTV_sub_distance_le hmn ht hq hq₀ (coord m n z.1.val z.2.val))).2
        have h3 := (Interval.endpoint hu (coord m n z.1.val z.2.val)).1
        rw [distance_zero m ht] at h3
        linarith
      linarith
  have e := abs_sub_le (⨆ z, rowTV m n s z)
    (⨆ z : Box m n, gridTV m n t (coord m n z.1.val z.2.val)) (dStar (speed m * t))
  rw [add_mul]
  linarith

end
end ReflectedFiber.Applications.StripThreshold
