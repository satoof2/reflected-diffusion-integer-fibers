module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Geometry
public import ReflectedFiber.Walk

/-!
# Smoothing, moments and coupling from the two-sided Gaussian bounds

The input of this file is `Contract.GaussianBounds D` (`co:heat` in the paper), the two-sided heat
kernel bound in the reachable range `max 1 d(x, y) ≤ t`. **It is an explicit hypothesis `hG` of every
theorem that uses it and is not proved here.** The remaining analytic results of
`paper/kernels.tex`, "Tails of a single transition", "A coupling estimate at vanishing distance" and
the spatial half of "From coupling to two endpoints" are derived from it.

* `ball_doubling`: volume doubling at the radii `√t`. It follows from the lower Gaussian bound, so
  the geometric theorem of Geometry is not an input.
* `exp_moment`, `gaussian_tail`, `momentBounds`: the distance after `t` steps has Gaussian tails and
  moments of every order, uniformly in the fiber, the starting point and `t`.
* `densityBounds`: at times `t ≥ a L²` the density is bounded above and below.
* `close_starts`, `nearbyStarts`: two starts at distance `o(√t)` have nearly the same law.
* `density_regular`: equicontinuity of the density in the starting point.

## The comparison of two starts

The paper couples two copies on blocks of growing length. Here the same blocks are used for the
oscillation of `P^t f`. For `d(x, y) ≤ R` the laws after `R²` steps share a mass `η` on the ball of
radius `R`, with `η` depending on the constants only. The rest of the mass is within `ρ R` of `x` up
to an error `C / ρ`. Hence the oscillation at radius `R` is at most `1 - η` times the oscillation at
radius `2 ρ R` plus `C / ρ`. One chooses `ρ` first and then the number of blocks.
-/

@[expose] public section

open Filter Finset Matrix Topology
open ReflectedFiber.Contract (ball GaussianBounds)

namespace ReflectedFiber.Gaussian

variable {m n : ℕ} {D : MoveData m n}

/-! ### Powers of the transition matrix -/

/-- The matrix of `Contracts` is the one constructed in `Walk`. -/
theorem P_eq_transition {b : Fin m → ℤ} [Fintype (D.fiber b)] : D.P b = Walk.transition D b :=
  Walk.eq_transition (fun _ _ h => D.P_apply_of_ne h) D.sum_P

section Powers

variable {F : FiberFamily D} {k : ℕ}

theorem P_pow_nonneg (t : ℕ) (x y : F.State k) : 0 ≤ (F.P k ^ t) x y := by
  have h := Walk.transition_pow_mem_doublyStochastic (D := D) (b := F.rhs k) t
  rw [← P_eq_transition] at h
  exact nonneg_of_mem_doublyStochastic h

theorem sum_P_pow (t : ℕ) (x : F.State k) : ∑ y, (F.P k ^ t) x y = 1 := by
  have h := Walk.transition_pow_mem_doublyStochastic (D := D) (b := F.rhs k) t
  rw [← P_eq_transition] at h
  exact sum_row_of_mem_doublyStochastic h x

theorem P_pow_comm (t : ℕ) (x y : F.State k) : (F.P k ^ t) x y = (F.P k ^ t) y x := by
  have h := Walk.transition_pow_comm (D := D) (b := F.rhs k) t x y
  rwa [← P_eq_transition] at h

theorem half_pow_le (t : ℕ) (x : F.State k) : (1 / 2 : ℝ) ^ t ≤ (F.P k ^ t) x x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Walk.transition_half_lazy (D := D) (b := F.rhs k) x
    rw [← P_eq_transition] at h
    rw [_root_.pow_succ, _root_.pow_succ, Matrix.mul_apply]
    refine (mul_le_mul ih h (by norm_num) (P_pow_nonneg t x x)).trans ?_
    exact single_le_sum (f := fun z => (F.P k ^ t) x z * F.P k z x)
      (fun z _ => mul_nonneg (P_pow_nonneg t x z) (D.P_nonneg z x)) (mem_univ x)

/-- Points at distance larger than `t` are not reached in `t` steps. -/
theorem P_pow_eq_zero_of_lt_dist {t : ℕ} {x y : F.State k} (h : t < (F.graph k).dist x y) :
    (F.P k ^ t) x y = 0 := by
  induction t generalizing y with
  | zero =>
    rw [_root_.pow_zero, Matrix.one_apply_ne]
    rintro rfl
    simp at h
  | succ t ih =>
    rw [_root_.pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun z _ => ?_
    by_cases hz : t < (F.graph k).dist x z
    · rw [ih hz, zero_mul]
    have h1 := (F.connected k).dist_triangle (u := x) (v := z) (w := y)
    have hzy : z ≠ y := by
      rintro rfl
      omega
    have hadj : ¬ (F.graph k).Adj z y := fun ha => by
      rw [← SimpleGraph.dist_eq_one_iff_adj] at ha
      omega
    have h0 : F.P k z y = 0 := (D.P_apply_of_ne hzy).trans (ite_eq_right hadj)
    rw [h0, mul_zero]

/-- The action on bounded functions. -/
theorem abs_mulVec_le (t : ℕ) {f : F.State k → ℝ} {B : ℝ} (hf : ∀ v, |f v| ≤ B) (x : F.State k) :
    |((F.P k ^ t) *ᵥ f) x| ≤ B := by
  calc |∑ v, (F.P k ^ t) x v * f v| ≤ ∑ v, (F.P k ^ t) x v * B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (P_pow_nonneg t x v)]
        exact mul_le_mul_of_nonneg_left (hf v) (P_pow_nonneg t x v)
    _ = B := by rw [← sum_mul, sum_P_pow, one_mul]

/-! ### Balls -/

theorem mem_ball {x y : F.State k} {r : ℝ} :
    y ∈ ball D x r ↔ ((F.graph k).dist x y : ℝ) ≤ r := by simp [ball]

theorem one_le_card_ball (x : F.State k) {r : ℝ} (hr : 0 ≤ r) : (1 : ℝ) ≤ (ball D x r).card := by
  exact_mod_cast card_pos.2 ⟨x, mem_ball.2 (by simpa using hr)⟩

theorem card_ball_mono (x : F.State k) {r r' : ℝ} (h : r ≤ r') :
    ((ball D x r).card : ℝ) ≤ (ball D x r').card := by
  exact_mod_cast card_le_card fun y hy => mem_ball.2 ((mem_ball.1 hy).trans h)

/-- A lower bound for the transition probabilities on a ball bounds its cardinality. -/
theorem card_ball_mul_le (t : ℕ) (x : F.State k) {r δ : ℝ}
    (h : ∀ y ∈ ball D x r, δ ≤ (F.P k ^ t) x y) : (ball D x r).card * δ ≤ 1 := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_P_pow t x]
  exact (sum_le_sum h).trans (sum_le_univ_sum_of_nonneg fun y => P_pow_nonneg t x y)

end Powers

/-! ### Volume doubling from the lower bound -/

/-- The upper Gaussian bound holds for all `t ≥ 1`, reachable or not. -/
theorem upper_all (hG : GaussianBounds D) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (F : FiberFamily D) (k : ℕ) (x y : F.State k) (t : ℕ), 1 ≤ t →
      (ball D x √t).card * (F.P k ^ t) x y ≤
        C * Real.exp (-c * ((F.graph k).dist x y : ℝ) ^ 2 / t) := by
  obtain ⟨c, C, hc, hC, h⟩ := hG
  refine ⟨c, C, hc, hC, fun F k x y t ht => ?_⟩
  by_cases hd : (F.graph k).dist x y ≤ t
  · exact (h F k x y t (max_le ht hd)).2
  · rw [P_pow_eq_zero_of_lt_dist (not_le.1 hd), mul_zero]
    positivity

/-- Volume doubling at the radii `√t`, `t ≥ 1`. -/
theorem ball_doubling (hG : GaussianBounds D) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (F : FiberFamily D) (k : ℕ) (x : F.State k) (t : ℕ), 1 ≤ t →
      ((ball D x (2 * √t)).card : ℝ) ≤ K * (ball D x √t).card := by
  obtain ⟨c, C, hc, hC, h⟩ := hG
  set K₀ : ℝ := Real.exp (4 * C) / c with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  -- Radii at least two: sum the lower bound at time `t` over the larger ball.
  have large (F : FiberFamily D) (k : ℕ) (x : F.State k) (t : ℕ) (ht : 4 ≤ t) :
      ((ball D x (2 * √t)).card : ℝ) ≤ K₀ * (ball D x √t).card := by
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have hV := one_le_card_ball x (Real.sqrt_nonneg t)
    have hs : (√t) ^ 2 = t := Real.sq_sqrt ht0.le
    have hs2 : 2 ≤ √t := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
    have key := card_ball_mul_le t x (r := 2 * √t)
      (δ := c * Real.exp (-(4 * C)) / (ball D x √t).card) fun y hy => by
        have hy := mem_ball.1 hy
        have hyt : ((F.graph k).dist x y : ℝ) ≤ t := by nlinarith
        have h1 := (h F k x y t (max_le (by omega) (by exact_mod_cast hyt))).1
        rw [div_le_iff₀ (by linarith), mul_comm ((F.P k ^ t) x y)]
        refine le_trans ?_ h1
        gcongr
        rw [le_div_iff₀ ht0]
        have h2 : ((F.graph k).dist x y : ℝ) ^ 2 ≤ (2 * √t) ^ 2 := by gcongr
        nlinarith
    rw [mul_div_assoc', div_le_one (by linarith)] at key
    rw [hK₀, div_mul_eq_mul_div, le_div_iff₀ hc]
    have h3 : Real.exp (4 * C) * Real.exp (-(4 * C)) = 1 := by rw [← Real.exp_add]; simp
    calc ((ball D x (2 * √t)).card : ℝ) * c
        = Real.exp (4 * C) * ((ball D x (2 * √t)).card * (c * Real.exp (-(4 * C)))) := by
          linear_combination (-(((ball D x (2 * √t)).card : ℝ) * c)) * h3
      _ ≤ _ := by gcongr
  refine ⟨max K₀ (K₀ * (16 * C)) + 1, by linarith [le_max_left K₀ (K₀ * (16 * C))],
    fun F k x t ht => ?_⟩
  have hV := one_le_card_ball x (Real.sqrt_nonneg t)
  by_cases ht4 : 4 ≤ t
  · refine (large F k x t ht4).trans ?_
    gcongr
    linarith [le_max_left K₀ (K₀ * (16 * C))]
  · -- The ball of radius two has bounded size because `P^4(x, x) ≥ 1 / 16`.
    have h4 := (h F k x x 4 (by simp)).2
    have h5 := half_pow_le (F := F) 4 x
    have h6 : ((ball D x √(4 : ℕ)).card : ℝ) ≤ 16 * C := by
      have h7 : Real.exp (-c * ((F.graph k).dist x x : ℝ) ^ 2 / (4 : ℕ)) = 1 := by simp
      rw [h7, mul_one] at h4
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (ball D x √(4 : ℕ)).card)
      norm_num at this h4 ⊢
      linarith
    have h8 : 2 * √(t : ℝ) ≤ 2 * √(4 : ℕ) := by
      gcongr
      exact_mod_cast (by omega : t ≤ 4)
    calc ((ball D x (2 * √t)).card : ℝ) ≤ (ball D x (2 * √(4 : ℕ))).card := card_ball_mono x h8
      _ ≤ K₀ * (ball D x √(4 : ℕ)).card := large F k x 4 le_rfl
      _ ≤ K₀ * (16 * C) := by gcongr
      _ ≤ (max K₀ (K₀ * (16 * C)) + 1) * 1 := by linarith [le_max_right K₀ (K₀ * (16 * C))]
      _ ≤ _ := by gcongr

theorem ball_doubling_iter {K : ℝ} (hK : 1 ≤ K) {F : FiberFamily D} {k : ℕ} {x : F.State k}
    (h : ∀ t : ℕ, 1 ≤ t → ((ball D x (2 * √t)).card : ℝ) ≤ K * (ball D x √t).card)
    {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    ((ball D x (2 ^ j * √t)).card : ℝ) ≤ K ^ j * (ball D x √t).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (2 : ℝ) ^ j * √t = √((4 ^ j * t : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by
        rw [← _root_.pow_mul, mul_comm, _root_.pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
    have h1 := h (4 ^ j * t) (Nat.mul_pos (by positivity) ht)
    rw [← e] at h1
    rw [_root_.pow_succ, mul_comm ((2 : ℝ) ^ j), mul_assoc, _root_.pow_succ, mul_comm (K ^ j),
      mul_assoc]
    exact h1.trans (by gcongr)

/-! ### Tails and moments -/

/-- The Gaussian weight defeats volume growth: a sum over dyadic annuli. -/
theorem sum_exp_le {K a : ℝ} (hK : 1 ≤ K) (ha : 0 < a) : ∃ S : ℝ, 0 < S ∧
    ∀ (F : FiberFamily D) (k : ℕ) (x : F.State k),
      (∀ t : ℕ, 1 ≤ t → ((ball D x (2 * √t)).card : ℝ) ≤ K * (ball D x √t).card) →
      ∀ t : ℕ, 1 ≤ t → ∑ y, Real.exp (-a * ((F.graph k).dist x y : ℝ) ^ 2 / t) ≤
        S * (ball D x √t).card := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * K) (by norm_num : (1 : ℝ) < 4)
  set A : ℝ := N.factorial / (a / 4) ^ N with hA
  have hApos : 0 < A := by positivity
  -- One term of the series.
  have term (j : ℕ) : K ^ j * Real.exp (-(a / 4) * 4 ^ j) ≤ A * (1 / 2) ^ j := by
    have h1 := Real.pow_div_factorial_le_exp (x := a / 4 * 4 ^ j) (by positivity) N
    have h2 : Real.exp (-(a / 4) * 4 ^ j) ≤ N.factorial / (a / 4 * 4 ^ j) ^ N := by
      rw [neg_mul, Real.exp_neg, inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact h1
    have h3 : K ^ j * (N.factorial / (a / 4 * 4 ^ j) ^ N) = A * (K / 4 ^ N) ^ j := by
      have e : ((4 : ℝ) ^ j) ^ N = (4 ^ N) ^ j := by
        rw [← _root_.pow_mul, ← _root_.pow_mul, mul_comm]
      rw [hA, mul_pow, div_pow K, e]
      field_simp
    have h4 : K / 4 ^ N ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc _ ≤ K ^ j * (N.factorial / (a / 4 * 4 ^ j) ^ N) := by gcongr
      _ = A * (K / 4 ^ N) ^ j := h3
      _ ≤ _ := by gcongr
  refine ⟨Real.exp a * (A * 2), by positivity, fun F k x hx t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  -- Every point lies in a dyadic ball whose weight dominates the Gaussian.
  have cover (y : F.State k) : ∃ j : ℕ, ((F.graph k).dist x y : ℝ) ≤ 2 ^ j * √t ∧
      Real.exp (-a * ((F.graph k).dist x y : ℝ) ^ 2 / t) ≤
        Real.exp a * Real.exp (-(a / 4) * 4 ^ j) := by
    classical
    have hex : ∃ j : ℕ, ((F.graph k).dist x y : ℝ) ≤ 2 ^ j * √t := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (((F.graph k).dist x y : ℝ) / √t)
        (by norm_num : (1 : ℝ) < 2)
      exact ⟨j, ((div_lt_iff₀ hs).1 hj).le⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rw [← Real.exp_add, Real.exp_le_exp]
    suffices h : (4 : ℝ) ^ Nat.find hex / 4 ≤ ((F.graph k).dist x y : ℝ) ^ 2 / t + 1 by
      have := mul_le_mul_of_nonneg_left h ha.le
      have e : -a * ((F.graph k).dist x y : ℝ) ^ 2 / t =
        -(a * (((F.graph k).dist x y : ℝ) ^ 2 / t)) := by ring
      rw [e]
      linarith
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]
      have : 0 ≤ ((F.graph k).dist x y : ℝ) ^ 2 / t := by positivity
      norm_num
      linarith
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have h1 := not_le.1 (Nat.find_min hex (m := i) (by omega))
      have h2 : (2 ^ i * √(t : ℝ)) ^ 2 ≤ ((F.graph k).dist x y : ℝ) ^ 2 := by gcongr
      rw [mul_pow, Real.sq_sqrt ht0.le, ← _root_.pow_mul, mul_comm i, _root_.pow_mul] at h2
      norm_num at h2
      have h3 := (le_div_iff₀ ht0).2 h2
      rw [hi, _root_.pow_succ]
      linarith
  choose J hJ hJ' using cover
  obtain ⟨M, hM⟩ := (Set.finite_range J).bddAbove
  have hJM (y : F.State k) : J y ∈ range (M + 1) :=
    mem_range.2 (Nat.lt_succ_of_le (hM (Set.mem_range_self y)))
  calc ∑ y, Real.exp (-a * ((F.graph k).dist x y : ℝ) ^ 2 / t)
      ≤ ∑ y, ∑ j ∈ range (M + 1), if y ∈ ball D x (2 ^ j * √t) then
          Real.exp a * Real.exp (-(a / 4) * 4 ^ j) else 0 := by
        refine sum_le_sum fun y _ => (hJ' y).trans ?_
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => if y ∈ ball D x (2 ^ j * √t) then
          Real.exp a * Real.exp (-(a / 4) * 4 ^ j) else 0) (fun j _ => by positivity) (hJM y))
        exact (ite_eq_left (mem_ball.2 (hJ y))).symm
    _ = ∑ j ∈ range (M + 1), (ball D x (2 ^ j * √t)).card *
          (Real.exp a * Real.exp (-(a / 4) * 4 ^ j)) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (M + 1), Real.exp a * (A * (1 / 2) ^ j) * (ball D x √t).card := by
        refine sum_le_sum fun j _ => ?_
        calc _ ≤ K ^ j * (ball D x √t).card * (Real.exp a * Real.exp (-(a / 4) * 4 ^ j)) := by
              gcongr
              exact ball_doubling_iter hK hx ht j
          _ = Real.exp a * (K ^ j * Real.exp (-(a / 4) * 4 ^ j)) * (ball D x √t).card := by ring
          _ ≤ _ := by
            have := term j
            have hV := Nat.cast_nonneg (α := ℝ) (ball D x √t).card
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)) hV
    _ = Real.exp a * (A * ∑ j ∈ range (M + 1), (1 / 2 : ℝ) ^ j) * (ball D x √t).card := by
        rw [← sum_mul, ← mul_sum, ← mul_sum]
    _ ≤ _ := by gcongr; exact sum_geometric_two_le _

/-- The squared distance after `t` steps has an exponential moment at scale `t`. -/
theorem exp_moment (hG : GaussianBounds D) : ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∀ (F : FiberFamily D) (k : ℕ) (x : F.State k) (t : ℕ), 1 ≤ t →
      ∑ y, (F.P k ^ t) x y * Real.exp (a * ((F.graph k).dist x y : ℝ) ^ 2 / t) ≤ B := by
  obtain ⟨c, C, hc, hC, h⟩ := upper_all hG
  obtain ⟨K, hK, hd⟩ := ball_doubling hG
  obtain ⟨S, hS, hsum⟩ := sum_exp_le (D := D) hK (half_pos hc)
  refine ⟨c / 2, C * S, half_pos hc, by positivity, fun F k x t ht => ?_⟩
  have hV : (0 : ℝ) < (ball D x √t).card :=
    zero_lt_one.trans_le (one_le_card_ball x (Real.sqrt_nonneg t))
  refine le_of_mul_le_mul_left ?_ hV
  calc _ = ∑ y, (ball D x √t).card * (F.P k ^ t) x y *
          Real.exp (c / 2 * ((F.graph k).dist x y : ℝ) ^ 2 / t) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y, C * Real.exp (-(c / 2) * ((F.graph k).dist x y : ℝ) ^ 2 / t) := by
        refine sum_le_sum fun y _ => ?_
        refine (mul_le_mul_of_nonneg_right (h F k x y t ht) (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ C * (S * (ball D x √t).card) := by
        rw [← mul_sum]
        gcongr
        exact hsum F k x (hd F k x) t ht
    _ = _ := by ring

/-- `P_z (d(Z_t, z) > R √t) ≤ C exp (-c R²)`, for all `t ≥ 1` and `R ≥ 0`. -/
theorem gaussian_tail (hG : GaussianBounds D) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (F : FiberFamily D) (k : ℕ) (x : F.State k) (t : ℕ), 1 ≤ t → ∀ R : ℝ, 0 ≤ R →
      (∑ y with R * √t < (F.graph k).dist x y, (F.P k ^ t) x y) ≤ C * Real.exp (-c * R ^ 2) := by
  obtain ⟨a, B, ha, hB, h⟩ := exp_moment hG
  refine ⟨a, B, ha, hB, fun F k x t ht R hR => ?_⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), sum_mul]
  refine le_trans (sum_le_sum fun y hy => ?_) ((sum_le_univ_sum_of_nonneg fun y =>
    mul_nonneg (P_pow_nonneg t x y) (Real.exp_nonneg _)).trans (h F k x t ht))
  have hy := (mem_filter.1 hy).2
  gcongr
  · exact P_pow_nonneg t x y
  rw [mul_div_assoc]
  gcongr
  rw [le_div_iff₀ ht0, ← Real.sq_sqrt ht0.le, ← mul_pow]
  gcongr

/-- Moments of every order of the graph distance, uniformly in the starting point. -/
theorem momentBounds (hG : GaussianBounds D) : Contract.MomentBounds D := by
  obtain ⟨a, B, ha, hB, h⟩ := exp_moment hG
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, fun F k t x => by simp [sum_P_pow]⟩
  refine ⟨B * (r.factorial / a ^ r + 1), fun F k t x => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine (sum_eq_zero fun y _ => ?_).trans_le (by positivity)
    by_cases hxy : x = y
    · subst hxy; simp [hr.ne']
    · simp [Matrix.one_apply_ne hxy]
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht0
  -- `u^r ≤ 1 + u^{2r} ≤ (r! / a^r + 1) exp (a u²)`.
  have point (u : ℝ) (hu : 0 ≤ u) :
      u ^ r ≤ (r.factorial / a ^ r + 1) * Real.exp (a * u ^ 2) := by
    have h1 := Real.pow_div_factorial_le_exp (x := a * u ^ 2) (by positivity) r
    have h2 : (u ^ 2) ^ r ≤ r.factorial / a ^ r * Real.exp (a * u ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity), mul_pow] at h1
      linarith
    have h3 : (1 : ℝ) ≤ Real.exp (a * u ^ 2) := Real.one_le_exp (by positivity)
    have h4 : u ^ r ≤ 1 + (u ^ 2) ^ r := by
      rw [← _root_.pow_mul, mul_comm, _root_.pow_mul]
      nlinarith [sq_nonneg (u ^ r - 1)]
    linarith
  calc ∑ y, (F.P k ^ t) x y * ((F.graph k).dist x y : ℝ) ^ r
      = √t ^ r * ∑ y, (F.P k ^ t) x y * (((F.graph k).dist x y : ℝ) / √t) ^ r := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [div_pow]
        field_simp
    _ ≤ √t ^ r * ∑ y, (F.P k ^ t) x y * ((r.factorial / a ^ r + 1) *
          Real.exp (a * ((F.graph k).dist x y : ℝ) ^ 2 / t)) := by
        gcongr with y
        · exact P_pow_nonneg t x y
        · have := point (((F.graph k).dist x y : ℝ) / √t) (by positivity)
          rwa [div_pow _ _ 2, Real.sq_sqrt ht0.le, mul_div_assoc'] at this
    _ = √t ^ r * ((r.factorial / a ^ r + 1) *
          ∑ y, (F.P k ^ t) x y * Real.exp (a * ((F.graph k).dist x y : ℝ) ^ 2 / t)) := by
        rw [mul_sum (a := (r.factorial / a ^ r + 1 : ℝ))]
        congr 1
        exact sum_congr rfl fun y _ => by ring
    _ ≤ √t ^ r * ((r.factorial / a ^ r + 1) * B) := by gcongr; exact h F k x t ht
    _ = _ := by ring

/-! ### Two starts at a small distance -/

private theorem weighted_le {ι : Type*} [Fintype ι] {p μ e f : ι → ℝ} {a η τ : ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (hμp : ∀ v, μ v ≤ p v) (hp : ∑ v, p v = 1) (hη : ∑ v, μ v = η)
    (he : ∀ v, 0 ≤ e v) (hf : ∀ v, f v ≤ a + 2 * e v) (hτ : ∑ v, p v * e v ≤ τ) :
    ∑ v, p v * f v - ∑ v, μ v * f v ≤ (1 - η) * a + 2 * τ := by
  calc ∑ v, p v * f v - ∑ v, μ v * f v = ∑ v, (p v - μ v) * f v := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun v _ => by ring
    _ ≤ ∑ v, ((p v - μ v) * a + 2 * (p v * e v)) := by
        refine sum_le_sum fun v _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hf v) (sub_nonneg.2 (hμp v))
        have h2 := mul_nonneg (hμ v) (he v)
        linarith
    _ = (1 - η) * a + 2 * ∑ v, p v * e v := by
        rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hp, hη, mul_sum]
    _ ≤ _ := by linarith

/-- One block. The constants `η` and `C₁` do not depend on `ρ`. -/
theorem oscillation_block (hG : GaussianBounds D) : ∃ η C₁ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C₁ ∧
    ∀ ρ : ℕ, 2 ≤ ρ → ∀ (F : FiberFamily D) (k R : ℕ), 2 ≤ R → ∀ x y : F.State k,
      (F.graph k).dist x y ≤ R → ∀ (f : F.State k → ℝ) (θ : ℝ), (∀ v, |f v| ≤ 1) →
      (∀ v w, (F.graph k).dist v w ≤ 2 * ρ * R → f v - f w ≤ θ) →
      ((F.P k ^ R ^ 2) *ᵥ f) x - ((F.P k ^ R ^ 2) *ᵥ f) y ≤ (1 - η) * θ + C₁ / ρ := by
  obtain ⟨C₀, hmom⟩ := momentBounds hG 1
  obtain ⟨K, hK, hd⟩ := ball_doubling hG
  obtain ⟨c, C, hc, hC, h⟩ := hG
  set q : ℝ := c * Real.exp (-(4 * C)) with hq
  have hqpos : 0 < q := by positivity
  have hKpos : 0 < K := by linarith
  refine ⟨min (1 / 2) (q / K), 6 * |C₀| + 1, by positivity, min_le_left _ _, by positivity,
    fun ρ hρ F k R hR x y hxy f θ hf hθ => ?_⟩
  set η := min (1 / 2) (q / K) with hη
  have hηpos : 0 < η := by positivity
  have hηq : η * K ≤ q := (le_div_iff₀ hKpos).1 (min_le_right _ _)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hxy' : ((F.graph k).dist x y : ℝ) ≤ R := by exact_mod_cast hxy
  have hsq : √((R ^ 2 : ℕ) : ℝ) = R := by push_cast; exact Real.sqrt_sq hR0.le
  have tri (u v w : F.State k) : ((F.graph k).dist u w : ℝ) ≤
      (F.graph k).dist u v + (F.graph k).dist v w := by
    exact_mod_cast (F.connected k).dist_triangle
  have dcomm (u v : F.State k) : ((F.graph k).dist u v : ℝ) = (F.graph k).dist v u := by
    rw [SimpleGraph.dist_comm]
  set V : ℝ := ((ball D x (R : ℝ)).card : ℝ) with hV
  have hV1 : 1 ≤ V := one_le_card_ball x hR0.le
  have hV0 : 0 < V := by linarith
  -- The lower bound after `R²` steps at distance at most `2 R`.
  have low (u v : F.State k) (huv : ((F.graph k).dist u v : ℝ) ≤ 2 * R) :
      q ≤ (ball D u (R : ℝ)).card * (F.P k ^ R ^ 2) u v := by
    have h0 : ((F.graph k).dist u v : ℝ) ≤ ((R ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
    have h1 := (h F k u v (R ^ 2) (max_le (Nat.one_le_pow _ _ (by omega)) (by exact_mod_cast h0))).1
    rw [hsq] at h1
    refine le_trans ?_ h1
    rw [hq]
    gcongr
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((F.graph k).dist u v : ℝ) ^ 2 ≤ (2 * R) ^ 2 := by gcongr
    nlinarith
  -- The common mass.
  classical
  set μ : F.State k → ℝ := fun v => if v ∈ ball D x (R : ℝ) then η / V else 0 with hμ
  have hμ0 (v : F.State k) : 0 ≤ μ v := by simp only [hμ]; positivity
  have hμsum : ∑ v, μ v = η := by
    simp only [hμ, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hV]
    field_simp
  have hμx (v : F.State k) : μ v ≤ (F.P k ^ R ^ 2) x v := by
    simp only [hμ]
    split_ifs with hv
    · have h1 := low x v ((mem_ball.1 hv).trans (by linarith))
      rw [div_le_iff₀ hV0, mul_comm]
      nlinarith
    · exact P_pow_nonneg _ x v
  have hVy : ((ball D y (R : ℝ)).card : ℝ) ≤ K * V := by
    have h1 := hd F k x (R ^ 2) (Nat.one_le_pow _ _ (by omega))
    rw [hsq] at h1
    refine le_trans ?_ h1
    exact Nat.cast_le.2 (card_le_card fun v hv => mem_ball.2 (by
      linarith [tri x y v, mem_ball.1 hv]))
  have hμy (v : F.State k) : μ v ≤ (F.P k ^ R ^ 2) y v := by
    simp only [hμ]
    split_ifs with hv
    · have h1 := low y v (by linarith [tri y x v, dcomm y x, mem_ball.1 hv])
      have h2 := mul_le_mul_of_nonneg_right hVy (P_pow_nonneg (F := F) (R ^ 2) y v)
      rw [div_le_iff₀ hV0]
      have h3 : K * η ≤ K * ((F.P k ^ R ^ 2) y v * V) := by linarith
      exact le_of_mul_le_mul_left h3 hKpos
    · exact P_pow_nonneg _ y v
  -- The part of the laws outside the ball of radius `ρ R`.
  set Q := ball D x ((ρ : ℝ) * R) with hQ
  set e : F.State k → ℝ := fun v => if v ∈ Q then 0 else 1 with he
  have he0 (v : F.State k) : 0 ≤ e v := by simp only [he]; split_ifs <;> norm_num
  have hρR : 0 < (ρ : ℝ) * R := by positivity
  have mom (u : F.State k) : ∑ v, (F.P k ^ R ^ 2) u v * ((F.graph k).dist u v : ℝ) ≤ |C₀| * R := by
    have h1 := hmom F k (R ^ 2) u
    simp only [_root_.pow_one, hsq] at h1
    exact h1.trans (by gcongr; exact le_abs_self _)
  have tail (u : F.State k) (A : ℝ)
      (hA : ∀ v, e v ≤ A * (F.graph k).dist u v / (ρ * R)) (hA0 : 0 ≤ A) :
      ∑ v, (F.P k ^ R ^ 2) u v * e v ≤ A * |C₀| / ρ := by
    calc _ ≤ ∑ v, A / (ρ * R) * ((F.P k ^ R ^ 2) u v * ((F.graph k).dist u v : ℝ)) := by
          refine sum_le_sum fun v _ => ?_
          refine (mul_le_mul_of_nonneg_left (hA v) (P_pow_nonneg _ u v)).trans_eq ?_
          ring
      _ ≤ A / (ρ * R) * (|C₀| * R) := by
          rw [← mul_sum]
          gcongr
          exact mom u
      _ = _ := by field_simp
  have hτx := tail x 1 (fun v => by
    simp only [he]
    split_ifs with hv
    · positivity
    · rw [one_mul, le_div_iff₀ hρR, one_mul]
      exact (not_le.1 fun h' => hv (mem_ball.2 h')).le) zero_le_one
  have hτy := tail y 2 (fun v => by
    simp only [he]
    split_ifs with hv
    · positivity
    · rw [le_div_iff₀ hρR, one_mul]
      have h1 := not_le.1 fun h' => hv (mem_ball.2 h')
      have h2 := tri x y v
      nlinarith) zero_le_two
  -- The extreme values of `f` on that ball.
  have hxQ : x ∈ Q := mem_ball.2 (by simpa using hρR.le)
  obtain ⟨v₁, hv₁, hmax⟩ := Q.exists_max_image f ⟨x, hxQ⟩
  obtain ⟨v₂, hv₂, hmin⟩ := Q.exists_min_image f ⟨x, hxQ⟩
  have hosc : f v₁ - f v₂ ≤ θ := hθ v₁ v₂ (by
    have h1 := tri v₁ x v₂
    rw [dcomm v₁ x] at h1
    have h2 := mem_ball.1 hv₁
    have h3 := mem_ball.1 hv₂
    have : ((F.graph k).dist v₁ v₂ : ℝ) ≤ ((2 * ρ * R : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this)
  have hf1 (v : F.State k) := abs_le.1 (hf v)
  have up := weighted_le (f := f) (a := f v₁) hμ0 hμx (sum_P_pow _ x) hμsum he0 (fun v => by
    simp only [he]
    split_ifs with hv
    · linarith [hmax v hv]
    · linarith [(hf1 v).2, (hf1 v₁).1]) hτx
  have dn := weighted_le (f := fun v => -f v) (a := -f v₂) hμ0 hμy (sum_P_pow _ y) hμsum he0
    (fun v => by
      simp only [he]
      split_ifs with hv
      · linarith [hmin v hv]
      · linarith [(hf1 v).1, (hf1 v₂).2]) hτy
  simp only [mul_neg, sum_neg_distrib] at dn
  have h1 : (1 - η) * (f v₁ - f v₂) ≤ (1 - η) * θ :=
    mul_le_mul_of_nonneg_left hosc (by linarith [min_le_left (1 / 2) (q / K)])
  have h2 : 2 * (1 * |C₀| / ρ) + 2 * (2 * |C₀| / ρ) ≤ (6 * |C₀| + 1) / (ρ : ℝ) := by
    rw [← sub_nonneg]
    have : (6 * |C₀| + 1) / (ρ : ℝ) - (2 * (1 * |C₀| / ρ) + 2 * (2 * |C₀| / ρ)) = 1 / ρ := by ring
    rw [this]
    positivity
  change ∑ v, (F.P k ^ R ^ 2) x v * f v - ∑ v, (F.P k ^ R ^ 2) y v * f v ≤ _
  linarith

/-- `N` blocks of increasing length. The number `T` depends on `ρ` and `N` only. -/
theorem oscillation_blocks (hG : GaussianBounds D) : ∃ η C₁ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < C₁ ∧
    ∀ ρ : ℕ, 2 ≤ ρ → ∀ N : ℕ, ∃ T : ℕ, ∀ (F : FiberFamily D) (k R : ℕ), 2 ≤ R →
      ∀ x y : F.State k, (F.graph k).dist x y ≤ R → ∀ f : F.State k → ℝ, (∀ v, |f v| ≤ 1) →
      ((F.P k ^ (T * R ^ 2)) *ᵥ f) x - ((F.P k ^ (T * R ^ 2)) *ᵥ f) y ≤
        2 * (1 - η) ^ N + C₁ / ρ / η := by
  obtain ⟨η, C₁, hη, hη', hC₁, h⟩ := oscillation_block hG
  refine ⟨η, C₁, hη, hη', hC₁, fun ρ hρ N => ?_⟩
  induction N with
  | zero =>
    refine ⟨0, fun F k R _ x y _ f hf => ?_⟩
    have h1 := abs_le.1 (hf x)
    have h2 := abs_le.1 (hf y)
    have h3 : 0 ≤ C₁ / ρ / η := by positivity
    simp only [zero_mul, _root_.pow_zero, one_mulVec]
    linarith
  | succ N ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨1 + T * (2 * ρ) ^ 2, fun F k R hR x y hxy f hf => ?_⟩
    have e : (1 + T * (2 * ρ) ^ 2) * R ^ 2 = R ^ 2 + T * (2 * ρ * R) ^ 2 := by ring
    have hR' : 2 ≤ 2 * ρ * R := by nlinarith
    have h1 := h ρ hρ F k R hR x y hxy ((F.P k ^ (T * (2 * ρ * R) ^ 2)) *ᵥ f) _
      (abs_mulVec_le _ hf) fun v w hvw => hT F k (2 * ρ * R) hR' v w hvw f hf
    rw [mulVec_mulVec, ← pow_add, ← e] at h1
    refine h1.trans_eq ?_
    have e2 : (1 - η) * (C₁ / ρ / η) + C₁ / ρ = C₁ / ρ / η := by field_simp; ring
    rw [mul_add, add_assoc, e2]
    ring

/-- Two starts whose distance is a small multiple of `√t` have nearly the same law at time `t`,
uniformly over all fibers, all pairs of starts and all times. -/
theorem close_starts (hG : GaussianBounds D) : ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : FiberFamily D) (k t : ℕ) (x y : F.State k),
      max 1 ((F.graph k).dist x y : ℝ) ≤ δ * √t →
        ∑ v, |(F.P k ^ t) x v - (F.P k ^ t) y v| ≤ ε := by
  obtain ⟨η, C₁, hη, hη', hC₁, h⟩ := oscillation_blocks hG
  intro ε hε
  obtain ⟨ρ₀, hρ₀⟩ := exists_nat_gt (C₁ / η / (ε / 2))
  set ρ := max 2 ρ₀ with hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : C₁ / ρ / η ≤ ε / 2 := by
    have h1 : C₁ / η / (ε / 2) ≤ ρ := hρ₀.le.trans (by exact_mod_cast le_max_right 2 ρ₀)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_right_comm, div_le_iff₀ hρ0]
    linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (show 1 - η < 1 by linarith)
  obtain ⟨T, hT⟩ := h ρ (le_max_left _ _) N
  refine ⟨1 / (2 * (T + 1)), by positivity, fun F k t x y hxy => ?_⟩
  set R := 2 * max 1 ((F.graph k).dist x y) with hR
  have hR2 : 2 ≤ R := by omega
  have hRt : T * R ^ 2 ≤ t := by
    have h1 : (R : ℝ) * (T + 1) ≤ √t := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hxy
      rw [hR]
      push_cast
      linarith
    have h2 : ((R : ℝ) * (T + 1)) ^ 2 ≤ t := by
      calc _ ≤ √(t : ℝ) ^ 2 := by gcongr
        _ = t := Real.sq_sqrt (Nat.cast_nonneg t)
    have h3 : (T : ℝ) * R ^ 2 ≤ t := by
      refine le_trans ?_ h2
      have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      rw [mul_pow, mul_comm]
      gcongr
      nlinarith
    exact_mod_cast h3
  -- Test against the sign of the difference.
  set f : F.State k → ℝ := fun v => if 0 ≤ (F.P k ^ t) x v - (F.P k ^ t) y v then 1 else -1 with hf
  have hf1 (v : F.State k) : |f v| ≤ 1 := by simp only [hf]; split_ifs <;> simp
  have h1 := hT F k R hR2 x y (by omega) ((F.P k ^ (t - T * R ^ 2)) *ᵥ f) (abs_mulVec_le _ hf1)
  rw [mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' hRt] at h1
  have h2 : ∑ v, |(F.P k ^ t) x v - (F.P k ^ t) y v| =
      ((F.P k ^ t) *ᵥ f) x - ((F.P k ^ t) *ᵥ f) y := by
    simp only [mulVec, dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hf]
    split_ifs with hv
    · rw [abs_of_nonneg hv]; ring
    · rw [abs_of_neg (not_le.1 hv)]; ring
  rw [h2]
  linarith

section Limit

variable {F : FiberFamily D}

/-- Gaussian of `Contracts`: laws started at distance `o(L)` merge before any positive macroscopic
time. No scaling limit is needed. -/
theorem nearbyStarts (hG : GaussianBounds D) : Contract.NearbyStarts (F := F) := by
  intro z w hzw a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := close_starts hG (ε / 2) (half_pos hε)
  have hκ : 0 < δ * √(a / 2) := by positivity
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  filter_upwards [hzw.eventually_lt_const hκ, hL.eventually_ge_atTop (1 / (δ * √(a / 2))),
    hL.eventually_ge_atTop (2 / a), hL.eventually_ge_atTop 1] with k h1 h2 h3 h4
  have hLk := F.scale_cast_pos k
  -- `√⌊a L²⌋ ≥ √(a / 2) L`.
  have ht : √(a / 2) * F.scale k ≤ √(F.clock k a) := by
    rw [← Real.sqrt_sq hLk.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h5 := Nat.lt_floor_add_one (a * (F.scale k : ℝ) ^ 2)
    rw [div_le_iff₀ ha] at h3
    change _ ≤ ((⌊a * (F.scale k : ℝ) ^ 2⌋₊ : ℕ) : ℝ)
    nlinarith
  have h6 : δ * √(a / 2) * F.scale k ≤ δ * √(F.clock k a) := by
    rw [mul_assoc]
    gcongr
  have h7 := h F k (F.clock k a) (z k) (w k) (max_le
    (((div_le_iff₀' hκ).1 h2).trans h6) (((div_lt_iff₀ hLk).1 h1).le.trans h6))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
  linarith

/-- The diameter is `O(L)`. -/
theorem eventually_dist_le (S : ScalingLimit F) : ∃ H : ℝ, 0 < H ∧
    ∀ᶠ k in atTop, ∀ z w : F.State k, ((F.graph k).dist z w : ℝ) ≤ H * F.scale k := by
  obtain ⟨_, H, _, hH, h⟩ := Geometry.family_dist_scaled D
  obtain ⟨B, hB⟩ := S.isCompact.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 S.zero_mem_K)
  refine ⟨H * (2 * (B + 1)), by positivity, ?_⟩
  filter_upwards [S.eventually_dist_scaled_X_lt one_pos] with k hk z w
  have hn (z : F.State k) : ‖S.scaled k z‖ ≤ B + 1 := by
    have h1 := hB _ (S.X_mem_K k z)
    have h2 := (hk z).le
    rw [dist_eq_norm] at h2
    calc ‖S.scaled k z‖ = ‖S.X k z + (S.scaled k z - S.X k z)‖ := by rw [add_sub_cancel]
      _ ≤ B + 1 := (norm_add_le _ _).trans (add_le_add h1 h2)
  refine (h F S k z w).2.trans ?_
  have h3 : dist (S.scaled k z) (S.scaled k w) ≤ 2 * (B + 1) := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (S.scaled k z) (S.scaled k w), hn z, hn w]
  have := F.scale_cast_pos k
  calc H * (F.scale k * dist (S.scaled k z) (S.scaled k w)) ≤ H * (F.scale k * (2 * (B + 1))) := by
        gcongr
    _ = _ := by ring

/-- At all times `t ≥ a L²` the density is bounded above and below. -/
theorem density_two_sided (S : ScalingLimit F) (hG : GaussianBounds D) {a : ℝ} (ha : 0 < a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k in atTop, ∀ (t : ℕ) (z w : F.State k), a * (F.scale k : ℝ) ^ 2 ≤ t →
      c ≤ F.density k t z w ∧ F.density k t z w ≤ C := by
  obtain ⟨H, hH, hdiam⟩ := eventually_dist_le S
  obtain ⟨K, hK, hd⟩ := ball_doubling hG
  obtain ⟨c, C, hc, hC, h⟩ := hG
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (H / √a) (by norm_num : (1 : ℝ) < 2)
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  refine ⟨c * Real.exp (-C * H ^ 2 / a), K ^ j * C, by positivity, by positivity, ?_⟩
  filter_upwards [hdiam, hL.eventually_ge_atTop (H / a), hL.eventually_ge_atTop 1]
    with k hk h1 h2 t z w ht
  have hLk := F.scale_cast_pos k
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have ht1 : 1 ≤ t := Nat.succ_le_of_lt (by exact_mod_cast ht0)
  -- Every state is reachable in `t` steps.
  have hreach : (F.graph k).dist z w ≤ t := by
    have h3 : ((F.graph k).dist z w : ℝ) ≤ t := by
      rw [div_le_iff₀ ha] at h1
      refine (hk z w).trans (le_trans ?_ ht)
      nlinarith
    exact_mod_cast h3
  obtain ⟨lo, up⟩ := h F k z w t (max_le ht1 hreach)
  have hV : ((ball D z √t).card : ℝ) ≤ F.card k := by
    exact_mod_cast card_le_univ _
  -- The ball of radius `2^j √t` is the whole fiber.
  have hM : (F.card k : ℝ) ≤ K ^ j * (ball D z √t).card := by
    refine le_trans ?_ (ball_doubling_iter hK (hd F k z) ht1 j)
    have : ball D z (2 ^ j * √t) = univ := eq_univ_of_forall fun y => mem_ball.2 (by
      refine (hk z y).trans ?_
      have h3 : √a * F.scale k ≤ √t := by
        rw [← Real.sqrt_sq hLk.le, ← Real.sqrt_mul ha.le]
        exact Real.sqrt_le_sqrt ht
      rw [div_lt_iff₀ hsa] at hj
      calc H * F.scale k ≤ 2 ^ j * √a * F.scale k := by gcongr
        _ = 2 ^ j * (√a * F.scale k) := by ring
        _ ≤ _ := by gcongr)
    rw [this]
    rfl
  have hp := P_pow_nonneg (F := F) t z w
  constructor
  · calc c * Real.exp (-C * H ^ 2 / a)
        ≤ c * Real.exp (-C * ((F.graph k).dist z w : ℝ) ^ 2 / t) := by
          gcongr c * Real.exp ?_
          rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ ht0 ha]
          have h4 : ((F.graph k).dist z w : ℝ) ^ 2 ≤ (H * F.scale k) ^ 2 := by
            gcongr
            exact hk z w
          calc C * ((F.graph k).dist z w : ℝ) ^ 2 * a ≤ C * (H * F.scale k) ^ 2 * a := by gcongr
            _ = C * H ^ 2 * (a * (F.scale k : ℝ) ^ 2) := by ring
            _ ≤ _ := by gcongr
      _ ≤ _ := lo
      _ ≤ _ := mul_le_mul_of_nonneg_right hV hp
  · calc F.density k t z w ≤ K ^ j * (ball D z √t).card * (F.P k ^ t) z w :=
          mul_le_mul_of_nonneg_right hM hp
      _ = K ^ j * ((ball D z √t).card * (F.P k ^ t) z w) := by ring
      _ ≤ K ^ j * (C * 1) := by
          refine mul_le_mul_of_nonneg_left (up.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          rw [Real.exp_le_one_iff, neg_mul, neg_div]
          exact neg_nonpos.2 (by positivity)
      _ = _ := by ring

/-- Gaussian of `Contracts`. -/
theorem densityBounds (S : ScalingLimit F) (hG : GaussianBounds D) :
    Contract.DensityBounds (F := F) := by
  intro a b ha _
  obtain ⟨c, C, hc, _, h⟩ := density_two_sided S hG ha
  exact ⟨c, C, hc, h.mono fun k hk t z w ht => ⟨(hk t z w ht).2, fun _ => (hk t z w ht).1⟩⟩

theorem density_comm (k t : ℕ) (z w : F.State k) : F.density k t z w = F.density k t w z := by
  rw [FiberFamily.density, FiberFamily.density, P_pow_comm]

/-- Equicontinuity of the density in the starting point at times `t ≥ a L²`. By `density_comm` the
same holds in the second variable. -/
theorem density_regular (S : ScalingLimit F) (hG : GaussianBounds D) {a : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ (t : ℕ) (z z' y : F.State k), a * (F.scale k : ℝ) ^ 2 ≤ t →
      ((F.graph k).dist z z' : ℝ) ≤ δ * F.scale k →
        |F.density k t z y - F.density k t z' y| ≤ ε := by
  obtain ⟨_, C, _, hC, hbd⟩ := density_two_sided S hG (show 0 < a / 4 by positivity)
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := close_starts hG (ε / C) (by positivity)
  have hκ : 0 < δ * √(a / 4) := by positivity
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  refine ⟨δ * √(a / 4), hκ, ?_⟩
  filter_upwards [hbd, hL.eventually_ge_atTop (1 / (δ * √(a / 4))), hL.eventually_ge_atTop (4 / a),
    hL.eventually_ge_atTop 1] with k hk h2 h3 h4 t z z' y ht hzz
  have hLk := F.scale_cast_pos k
  -- Split `t = l + l'` into two halves of length at least `a L² / 4`.
  obtain ⟨l, l', rfl, hl, hl'⟩ : ∃ l l' : ℕ, t = l + l' ∧ a / 4 * (F.scale k : ℝ) ^ 2 ≤ l ∧
      a / 4 * (F.scale k : ℝ) ^ 2 ≤ l' := by
    refine ⟨t / 2, t - t / 2, by omega, ?_, ?_⟩
    all_goals
      rw [div_le_iff₀ ha] at h3
      have h5 : 4 ≤ a * (F.scale k : ℝ) ^ 2 := by nlinarith
    · have h6 : (t : ℝ) ≤ 2 * (t / 2 : ℕ) + 1 := by exact_mod_cast (by omega : t ≤ 2 * (t / 2) + 1)
      linarith
    · have h6 : (t : ℝ) ≤ 2 * (t - t / 2 : ℕ) := by exact_mod_cast (by omega : t ≤ 2 * (t - t / 2))
      linarith
  have hsl : √(a / 4) * F.scale k ≤ √l := by
    rw [← Real.sqrt_sq hLk.le, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hl
  have h6 : δ * √(a / 4) * F.scale k ≤ δ * √l := by
    rw [mul_assoc]
    gcongr
  have h7 := h F k l z z' (max_le (((div_le_iff₀' hκ).1 h2).trans h6) (hzz.trans h6))
  have e : F.density k (l + l') z y - F.density k (l + l') z' y =
      ∑ v, ((F.P k ^ l) z v - (F.P k ^ l) z' v) * F.density k l' v y := by
    simp only [FiberFamily.density, pow_add, Matrix.mul_apply, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e]
  calc _ ≤ ∑ v, |(F.P k ^ l) z v - (F.P k ^ l) z' v| * C := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        obtain ⟨h8, h9⟩ := hk l' v y hl'
        have h10 : 0 ≤ F.density k l' v y :=
          mul_nonneg (Nat.cast_nonneg _) (P_pow_nonneg l' v y)
        rw [abs_mul, abs_of_nonneg h10]
        gcongr
    _ ≤ ε / C * C := by rw [← sum_mul]; gcongr
    _ = ε := by field_simp

end Limit

end ReflectedFiber.Gaussian
