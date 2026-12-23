module

public import ReflectedFiber.Contracts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Compactness of bounded-energy functions

This file proves the chapter "Compactness of bounded-energy functions" (`paper/forms.tex`): functions
on the fibers with bounded `L²(μ_L)` norms and bounded accelerated energies have a subsequence that
converges strongly to a function in `L²(ν)`.

* `finite_average`: approximation by finitely many averages, with error `A δ² E_L(f)` and `A`
  independent of `δ`.
* `compact_subsequence`: the statement `Contract.EnergyCompact`.
* `no_concentration`: no squared mass concentrates on sets of vanishing proportion.
* `restriction_inner`, `weak_strong_pairing`, `Strong.tendsto_inner`, `Weak.strong`, `Weak.ae_eq`,
  `Weak.integral_sq_le`: the calculus of weak and strong convergence.
* `Weak.strong_of_energy`: with bounded energies weak convergence is strong, for the whole sequence.

The results of Geometry and Columns enter as the explicit arguments `Contract.UniformGeometry D`,
`Contract.MeasureLimit S` and `Contract.MetricLimit S`. Neither convexity of `K` nor nonemptiness of
its interior is used: that `ν` is a probability measure follows from `MeasureLimit`.

Norms are used in squared form, `nsq F k f = ⟨f, f⟩_L`, as in the definition of strong convergence.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Compact

/-! ### The spaces `L²(μ_L)` -/

section Discrete

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) {k : ℕ}

/-- The squared norm of `L²(μ_L)`. -/
noncomputable abbrev nsq (k : ℕ) (f : F.State k → ℝ) : ℝ := F.inner k f f

theorem inv_card_pos : 0 < (F.card k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (F.card_pos k))

theorem inner_comm (f g : F.State k → ℝ) : F.inner k f g = F.inner k g f := by
  simp only [FiberFamily.inner, mul_comm]

theorem inner_sub_right (f g h : F.State k → ℝ) :
    F.inner k f (fun z => g z - h z) = F.inner k f g - F.inner k f h := by
  simp only [FiberFamily.inner, mul_sub, Finset.sum_sub_distrib]

theorem nsq_sub (f g : F.State k → ℝ) :
    nsq F k (fun z => f z - g z) = nsq F k f - 2 * F.inner k g f + nsq F k g := by
  simp only [nsq, FiberFamily.inner, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem nsq_nonneg (f : F.State k → ℝ) : 0 ≤ nsq F k f :=
  mul_nonneg (inv_card_pos F).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem inner_sq_le (f g : F.State k → ℝ) :
    F.inner k f g ^ 2 ≤ nsq F k f * nsq F k g := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (F.card k : ℝ)⁻¹)
  simp only [nsq, FiberFamily.inner, ← sq]
  linarith

theorem nsq_mono {f g : F.State k → ℝ} (h : ∀ z, f z ^ 2 ≤ g z ^ 2) : nsq F k f ≤ nsq F k g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => by simpa only [sq] using h z)
    (inv_card_pos F).le

theorem nsq_sub_comm (f g : F.State k → ℝ) :
    nsq F k (fun z => f z - g z) = nsq F k (fun z => g z - f z) := by
  simp only [nsq, FiberFamily.inner]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The triangle inequality in squared form. -/
theorem nsq_sub_le (f g h : F.State k → ℝ) :
    nsq F k (fun z => f z - h z) ≤
      2 * nsq F k (fun z => f z - g z) + 2 * nsq F k (fun z => g z - h z) := by
  have : ∑ z, (f z - h z) * (f z - h z) ≤
      2 * ∑ z, (f z - g z) * (f z - g z) + 2 * ∑ z, (g z - h z) * (g z - h z) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (f z - g z - (g z - h z))]
  have := mul_le_mul_of_nonneg_left this (inv_card_pos F (k := k)).le
  simp only [nsq, FiberFamily.inner]
  linarith

theorem nsq_le_of_abs_le {f : F.State k → ℝ} {c : ℝ} (h : ∀ z, |f z| ≤ c) :
    nsq F k f ≤ c ^ 2 := by
  have h1 : ∑ z, f z * f z ≤ F.card k * c ^ 2 := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, FiberFamily.card])
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h z) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_card_pos F (k := k)).le
  have h3 : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  rwa [inv_mul_cancel_left₀ h3] at h2

/-- The accelerated energy as a sum over ordered pairs. -/
theorem energy_eq (f : F.State k → ℝ) : F.energy k f =
    (F.scale k : ℝ) ^ 2 * ((F.card k : ℝ)⁻¹ *
      (1 / 2 * ∑ y, ∑ w, F.P k y w * (f y - f w) ^ 2)) := by
  have h1 : ∑ y, ∑ w, F.P k y w * f y ^ 2 = ∑ y, f y ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, D.sum_P, one_mul]
  have h2 : ∑ y, ∑ w, F.P k y w * f w ^ 2 = ∑ y, f y ^ 2 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ =>
      congrArg (· * f y ^ 2) (D.P_comm w y)
  have h3 : ∑ y, ∑ w, F.P k y w * (f y - f w) ^ 2 =
      2 * ∑ y, f y * (f y - (F.P k).mulVec f y) := by
    calc _ = ∑ y, ∑ w, F.P k y w * f y ^ 2 + ∑ y, ∑ w, F.P k y w * f w ^ 2 -
          2 * ∑ y, ∑ w, f y * (F.P k y w * f w) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by
          rw [h1, h2]
          simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sq]
          rw [← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun y _ => by ring
  rw [h3]
  simp only [FiberFamily.energy, FiberFamily.inner, Pi.sub_apply]
  ring

theorem energy_nonneg (f : F.State k → ℝ) : 0 ≤ F.energy k f := by
  rw [energy_eq]
  have := inv_card_pos F (k := k)
  have h : 0 ≤ ∑ y, ∑ w, F.P k y w * (f y - f w) ^ 2 :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (D.P_nonneg y w) (sq_nonneg _)
  positivity

end Discrete

/-! ### Nets and tents -/

section Net

variable {V : Type*}

/-- A compact set has a finite `δ`-separated net. -/
theorem exists_net [PseudoMetricSpace V] {K : Set V} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset V, (∀ x ∈ t, x ∈ K) ∧ (∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ dist x y) ∧
      ∀ x ∈ K, ∃ y ∈ t, dist x y < 3 / 2 * δ := by
  classical
  obtain ⟨T, hTK, hT, hc⟩ := hK.finite_cover_balls (half_pos hδ)
  lift T to Finset V using hT
  let p : Finset V → Prop := fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ dist x y
  obtain ⟨t, ht, hmax⟩ := (T.powerset.filter p).exists_max_image Finset.card
    ⟨∅, by simp [p]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at ht hmax
  refine ⟨t, fun x hx => hTK (ht.1 hx), ht.2, fun x hx => ?_⟩
  obtain ⟨c, hcT, hxc⟩ := mem_iUnion₂.1 (hc hx)
  rw [Metric.mem_ball] at hxc
  suffices ∃ y ∈ t, dist c y < δ by
    obtain ⟨y, hy, h⟩ := this
    exact ⟨y, hy, by linarith [dist_triangle x c y]⟩
  by_contra! hcon
  have hct : c ∉ t := fun h => by linarith [hcon c h, dist_self c]
  have := hmax (insert c t) ⟨Finset.insert_subset hcT ht.1, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact absurd rfl hxy
    · exact hcon y hy'
    · rw [dist_comm]; exact hcon x hx'
    · exact ht.2 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hct] at this
  omega

/-- Packing: the number of points of a `δ`-separated set within `A δ` of a point is bounded
independently of `δ`. -/
theorem exists_overlap [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A : ℝ) :
    ∃ N : ℕ, ∀ δ : ℝ, 0 < δ → ∀ u : Finset V, (∀ x ∈ u, ∀ y ∈ u, x ≠ y → δ ≤ dist x y) →
      ∀ x, (∀ y ∈ u, dist x y ≤ A * δ) → u.card ≤ N := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨T, -, hT, hc⟩ :=
    (isCompact_closedBall (0 : V) A).finite_cover_balls (half_pos one_pos)
  lift T to Finset V using hT
  refine ⟨T.card, fun δ hδ u hu x hx => ?_⟩
  have h : ∀ y ∈ u, ∃ c ∈ T, dist (δ⁻¹ • (y - x)) c < 1 / 2 := fun y hy => by
    have : δ⁻¹ • (y - x) ∈ Metric.closedBall (0 : V) A := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le,
        ← dist_eq_norm, dist_comm, inv_mul_le_iff₀ hδ, mul_comm]
      exact hx y hy
    simpa using hc this
  choose! c hcT hcd using h
  refine Finset.card_le_card_of_injOn c hcT fun y hy y' hy' e => ?_
  by_contra hne
  have h1 : dist (δ⁻¹ • (y - x)) (δ⁻¹ • (y' - x)) < 1 := by
    have h1 := hcd y hy
    have h2 := hcd y' hy'
    rw [show c y' = c y from e.symm, dist_comm] at h2
    linarith [dist_triangle (δ⁻¹ • (y - x)) (c y) (δ⁻¹ • (y' - x))]
  rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_lt_iff₀ hδ,
    mul_one] at h1
  exact absurd (hu y hy y' hy' hne) (not_le.2 h1)

variable [PseudoMetricSpace V]

/-- The normalized tent of radius `2 δ` at `y`. The lower bound in the denominator is inactive on
the body and makes the tent continuous everywhere. -/
noncomputable def tent (t : Finset V) (δ : ℝ) (y x : V) : ℝ :=
  max 0 (2 * δ - dist x y) / max (δ / 2) (∑ y' ∈ t, max 0 (2 * δ - dist x y'))

variable {t : Finset V} {δ : ℝ}

theorem continuous_tent (hδ : 0 < δ) (y : V) : Continuous (tent t δ y) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact ((half_pos hδ).trans_le (le_max_left _ _)).ne'

theorem tent_nonneg (hδ : 0 < δ) (y x : V) : 0 ≤ tent t δ y x :=
  div_nonneg (le_max_left _ _) ((half_pos hδ).le.trans (le_max_left _ _))

theorem tent_le_one (hδ : 0 < δ) {y : V} (hy : y ∈ t) (x : V) : tent t δ y x ≤ 1 := by
  refine div_le_one_of_le₀ (le_max_of_le_right ?_) ((half_pos hδ).le.trans (le_max_left _ _))
  exact Finset.single_le_sum (f := fun y' => max 0 (2 * δ - dist x y'))
    (fun _ _ => le_max_left _ _) hy

theorem dist_lt_of_tent_ne_zero {y x : V} (h : tent t δ y x ≠ 0) : dist x y < 2 * δ := by
  by_contra! hc
  exact h (by rw [tent, max_eq_left (by linarith), zero_div])

theorem sum_tent (hδ : 0 < δ) {x : V} (h : ∃ y ∈ t, dist x y < 3 / 2 * δ) :
    ∑ y ∈ t, tent t δ y x = 1 := by
  obtain ⟨y, hy, hxy⟩ := h
  have h1 : δ / 2 ≤ ∑ y' ∈ t, max 0 (2 * δ - dist x y') := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun y' => max 0 (2 * δ - dist x y'))
      (fun _ _ => le_max_left _ _) hy)
    exact le_max_of_le_right (by linarith)
  simp only [tent, ← Finset.sum_div, max_eq_right h1]
  exact div_self (by linarith)

end Net

/-! ### Approximation by finitely many averages -/

section Average

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- For large `L` every point of the body is close to a projected state. -/
theorem eventually_exists_pos_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ S.body, ∃ z : F.State k, dist (S.pos k z) x < ε := by
  filter_upwards [S.eventually_dist_scaled_X_lt (half_pos hε),
    S.tendsto_hausdorffDist.eventually_lt_const (half_pos hε)] with k h1 h2 x hx
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' (show (x : E n) ∈ S.K from hx) h2
      (S.hausdorffEDist_ne_top k)
  refine ⟨z, ?_⟩
  change dist (S.X k z) x < ε
  linarith [dist_triangle_left (S.X k z) (x : E n) (S.scaled k z), h1 z]

open Contract

theorem mem_ball {k : ℕ} {x y : F.State k} {r : ℝ} :
    y ∈ ball D x r ↔ ((F.graph k).dist x y : ℝ) ≤ r := by
  classical simp [ball]

/-- Doubling up to the diameter. -/
theorem card_le_of_doubling {k : ℕ} {CV : ℝ} (hCV : 0 < CV)
    (h : ∀ (x : F.State k) (r : ℝ), 0 < r →
      ((ball D x (2 * r)).card : ℝ) ≤ CV * (ball D x r).card)
    (x : F.State k) (j : ℕ) : ∀ r : ℝ, 0 < r →
      (∀ y, ((F.graph k).dist x y : ℝ) ≤ 2 ^ j * r) → (F.card k : ℝ) ≤ CV ^ j * (ball D x r).card := by
  induction j with
  | zero =>
    intro r _ hy
    have : ball D x r = Finset.univ :=
      Finset.eq_univ_of_forall fun y => mem_ball.2 (by simpa using hy y)
    rw [this, Finset.card_univ, pow_zero, one_mul, FiberFamily.card]
  | succ j ih =>
    intro r hr hy
    refine (ih (2 * r) (by positivity) fun y => (hy y).trans_eq (by ring)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x r hr) (by positivity)

theorem avg_sq_le {k : ℕ} (B : Finset (F.State k)) (f : F.State k → ℝ) :
    avg B f ^ 2 ≤ (B.card : ℝ)⁻¹ * ∑ z, f z ^ 2 := by
  have h1 : (∑ y ∈ B, f y) ^ 2 ≤ B.card * ∑ y ∈ B, f y ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ y ∈ B, f y ^ 2 ≤ ∑ z, f z ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rcases Finset.eq_empty_or_nonempty B with rfl | hB
  · simp [avg]
  have hc : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  rw [avg, mul_pow]
  calc _ ≤ ((B.card : ℝ)⁻¹) ^ 2 * (B.card * ∑ z, f z ^ 2) := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by field_simp

/-- **Approximation by finitely many averages.** The net, the tents and the bound `B` for the
coefficients depend on `δ`; the constant `A` does not. The estimate holds for all functions on the
fiber at once. -/
theorem finite_average (hG : UniformGeometry D) (hM : MetricLimit S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ (t : Finset S.V) (B : ℝ), ∀ᶠ k in atTop,
      ∀ f : F.State k → ℝ, ∃ b : S.V → ℝ, (∀ y ∈ t, b y ^ 2 ≤ B * nsq F k f) ∧
        nsq F k (fun z => ∑ y ∈ t, b y * tent t δ y (S.pos k z) - f z) ≤
          A * δ ^ 2 * F.energy k f := by
  obtain ⟨H, CV, CP, -, hCV, hCP, hgeo⟩ := hG
  obtain ⟨c, C, hc, hmet⟩ := hM
  set R : ℝ := 3 * |C| + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨N, hN⟩ := exists_overlap (V := S.V) ((2 * R + 1) / c + 1)
  refine ⟨N * CP * R ^ 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨t, htK, hsep, hcov⟩ := exists_net S.isCompact_body hδ
  obtain ⟨d, hd⟩ := S.isCompact_body.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((|C| * (2 * d) + 1) / (R * δ)) one_lt_two
  rw [div_lt_iff₀ (by positivity)] at hj
  refine ⟨t, CV ^ j, ?_⟩
  filter_upwards [hmet δ hδ, hmet 1 one_pos, eventually_exists_pos_near S hδ] with k h1 h2 h3 f
  have hL : (0 : ℝ) < F.scale k := F.scale_cast_pos k
  have hup : ∀ z w : F.State k, ((F.graph k).dist z w : ℝ) / F.scale k ≤
      |C| * dist (S.pos k z) (S.pos k w) + δ := fun z w => (h1 z w).2.trans (by
    gcongr; exact le_abs_self C)
  choose! zc hzc using h3
  set r : ℝ := R * δ * F.scale k with hr
  have hr0 : 0 < r := by positivity
  set Q : S.V → Finset (F.State k) := fun y => ball D (zc y) r with hQ
  set Q2 : S.V → Finset (F.State k) := fun y => ball D (zc y) (2 * r) with hQ2
  -- the support of a tent lies in the ball
  have hsupp : ∀ y ∈ t, ∀ z, tent t δ y (S.pos k z) ≠ 0 → z ∈ Q y := fun y hy z hz => by
    have e1 := dist_lt_of_tent_ne_zero hz
    have e2 := hzc y (htK y hy)
    have e3 : dist (S.pos k (zc y)) (S.pos k z) ≤ 3 * δ := by
      linarith [dist_triangle_right (S.pos k (zc y)) (S.pos k z) y]
    have e4 := (hup (zc y) z).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left e3 (abs_nonneg C)) δ)
    rw [div_le_iff₀ hL] at e4
    exact mem_ball.2 (e4.trans_eq (by rw [hr, hR]; ring))
  -- the doubled balls have bounded overlap
  have hover : ∀ z, ((t.filter fun y => z ∈ Q2 y).card : ℝ) ≤ N := fun z => by
    refine Nat.cast_le.2 (hN δ hδ _ (fun x hx y hy => hsep x (Finset.mem_filter.1 hx).1 y
      (Finset.mem_filter.1 hy).1) (S.pos k z) fun y hy => ?_)
    obtain ⟨hy, hz⟩ := Finset.mem_filter.1 hy
    have e1 := (h1 (zc y) z).1
    have e2 : ((F.graph k).dist (zc y) z : ℝ) / F.scale k ≤ 2 * R * δ := by
      rw [div_le_iff₀ hL]; exact (mem_ball.1 hz).trans_eq (by rw [hr]; ring)
    have e3 : dist (S.pos k (zc y)) (S.pos k z) ≤ (2 * R + 1) / c * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    have e4 := hzc y (htK y hy)
    linarith [dist_triangle_left (S.pos k z) y (S.pos k (zc y))]
  refine ⟨fun y => avg (Q y) f, fun y hy => ?_, ?_⟩
  · -- the coefficients
    have hne : 0 < ((Q y).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2
      ⟨zc y, mem_ball.2 (by simpa using hr0.le)⟩)
    have hM : (F.card k : ℝ) ≤ CV ^ j * (Q y).card := by
      refine card_le_of_doubling hCV (fun x r hr => ((hgeo F k).2 x r hr).1) (zc y) j r hr0
        fun w => ?_
      have e1 := (h2 (zc y) w).2
      have e2 : dist (S.pos k (zc y)) (S.pos k w) ≤ 2 * d := by
        rw [two_mul, dist_eq_norm]
        exact (norm_sub_le _ _).trans
          (add_le_add (hd _ (S.pos_mem_body k _)) (hd _ (S.pos_mem_body k _)))
      have e3 : ((F.graph k).dist (zc y) w : ℝ) / F.scale k ≤ 2 ^ j * (R * δ) := by
        refine e1.trans (le_trans ?_ hj.le)
        gcongr
        exact le_abs_self C
      rw [div_le_iff₀ hL] at e3
      exact e3.trans_eq (by rw [hr]; ring)
    refine (avg_sq_le _ f).trans ?_
    have hc0 : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
    have hs : 0 ≤ ∑ z, f z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : ((Q y).card : ℝ)⁻¹ ≤ CV ^ j * (F.card k : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc0, inv_mul_le_iff₀ hne, mul_comm]
      exact hM
    simp only [nsq, FiberFamily.inner, ← sq]
    exact (mul_le_mul_of_nonneg_right e hs).trans_eq (mul_assoc _ _ _)
  · -- the error
    have hpt : ∀ z, (∑ y ∈ t, avg (Q y) f * tent t δ y (S.pos k z) - f z) ^ 2 ≤
        ∑ y ∈ t, if z ∈ Q y then (f z - avg (Q y) f) ^ 2 else 0 := fun z => by
      have hsum := sum_tent hδ (hcov _ (S.pos_mem_body k z))
      have e1 : ∑ y ∈ t, avg (Q y) f * tent t δ y (S.pos k z) - f z =
          ∑ y ∈ t, tent t δ y (S.pos k z) * (avg (Q y) f - f z) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        simp only [mul_comm]
      rw [e1]
      refine (Real.pow_arith_mean_le_arith_mean_pow_of_even t _ _
        (fun y _ => tent_nonneg hδ y _) hsum even_two).trans ?_
      refine Finset.sum_le_sum fun y hy => ?_
      split_ifs with hz
      · rw [← neg_sub, neg_sq]
        exact mul_le_of_le_one_left (sq_nonneg _) (tent_le_one hδ hy _)
      · rw [not_imp_comm.1 (hsupp y hy z) hz, zero_mul]
    set e : F.State k → F.State k → ℝ := fun p w => F.P k p w * (f p - f w) ^ 2 with he
    have he0 : ∀ p w, 0 ≤ e p w := fun p w => mul_nonneg (D.P_nonneg p w) (sq_nonneg _)
    have hsumb : ∑ y ∈ t, ∑ p ∈ Q2 y, ∑ w ∈ Q2 y, e p w ≤ N * ∑ p, ∑ w, e p w := by
      calc _ ≤ ∑ y ∈ t, ∑ p, if p ∈ Q2 y then ∑ w, e p w else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun w _ _ => he0 p w
        _ = ∑ p, (t.filter fun y => p ∈ Q2 y).card * ∑ w, e p w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hover p)
              (Finset.sum_nonneg fun w _ => he0 p w)
    have htot : ∑ z, (∑ y ∈ t, avg (Q y) f * tent t δ y (S.pos k z) - f z) ^ 2 ≤
        CP * r ^ 2 * (1 / 2 * (N * ∑ p, ∑ w, e p w)) := by
      calc _ ≤ ∑ z, ∑ y ∈ t, if z ∈ Q y then (f z - avg (Q y) f) ^ 2 else 0 :=
            Finset.sum_le_sum fun z _ => hpt z
        _ = ∑ y ∈ t, ∑ z ∈ Q y, (f z - avg (Q y) f) ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ ∑ y ∈ t, CP * r ^ 2 * (1 / 2 * ∑ p ∈ Q2 y, ∑ w ∈ Q2 y, e p w) :=
            Finset.sum_le_sum fun y _ => ((hgeo F k).2 (zc y) r hr0).2 f
        _ ≤ _ := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            gcongr
    rw [energy_eq]
    simp only [nsq, FiberFamily.inner, ← sq]
    refine (mul_le_mul_of_nonneg_left htot (inv_card_pos F).le).trans_eq ?_
    rw [hr]
    ring

end Average

/-! ### The space `L²(ν)` -/

section Limit

variable {V : Type*} [MeasurableSpace V] {μ : Measure V}

theorem inner_toLp {u v : V → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact mul_comm _ _

theorem norm_toLp_sq {u : V → ℝ} (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [sq]

theorem integral_mul_sq_le {u v : V → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * ∫ x, v x ^ 2 ∂μ := by
  rw [← inner_toLp hu hv, ← norm_toLp_sq hu, ← norm_toLp_sq hv, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem integral_sub_sq {u v : V → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ∫ x, (u x - v x) ^ 2 ∂μ =
      ∫ x, u x ^ 2 ∂μ - 2 * ∫ x, v x * u x ∂μ + ∫ x, v x ^ 2 ∂μ := by
  have h := norm_toLp_sq (hu.sub hv)
  rw [MemLp.toLp_sub hu hv, norm_sub_sq_real, norm_toLp_sq, norm_toLp_sq, inner_toLp] at h
  simp only [Pi.sub_apply] at h
  rw [← h]
  simp only [mul_comm]

/-- Completeness of `L²(ν)` in the form needed for the diagonal argument. -/
theorem exists_limit {g : ℕ → V → ℝ} (hg : ∀ l, MemLp (g l) 2 μ) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ l m N, N ≤ l → N ≤ m → ∫ x, (g l x - g m x) ^ 2 ∂μ ≤ e N) :
    ∃ u, MemLp u 2 μ ∧ Tendsto (fun l => ∫ x, (g l x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hc : CauchySeq fun l => (hg l).toLp (g l) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => √(e N)) (fun l m N hl hm => ?_)
      (by simpa using he.sqrt)
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_toLp_sq]
    exact h l m N hl hm
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, Lp.memLp u, ?_⟩
  have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 hu).pow 2)
  rw [zero_pow two_ne_zero] at h2
  refine h2.congr fun l => ?_
  have e1 : (hg l).toLp (g l) - u = ((hg l).sub (Lp.memLp u)).toLp _ := by
    rw [MemLp.toLp_sub (hg l) (Lp.memLp u), Lp.toLp_coeFn]
  rw [e1, norm_toLp_sq]
  rfl

end Limit

/-! ### Convergence of functions on varying spaces -/

section Convergence

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}

open Contract

/-- The restriction `R_L g = g ∘ X_L`. -/
noncomputable abbrev restrict (S : ScalingLimit F) (g : S.V → ℝ) (k : ℕ) : F.State k → ℝ :=
  fun z => g (S.pos k z)

theorem isProbabilityMeasure (hμ : MeasureLimit S) : IsProbabilityMeasure (Body.vol S.body) := by
  have h := hμ (fun _ => 1) continuous_const
  have h1 : ∀ k, (F.card k : ℝ)⁻¹ * ∑ _z : F.State k, (1 : ℝ) = 1 := fun k => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (F.card_pos k).ne')
  simp only [h1, integral_const, smul_eq_mul, mul_one] at h
  have h2 := tendsto_nhds_unique tendsto_const_nhds h
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h2.symm⟩

theorem memLp_of_continuous (hμ : MeasureLimit S) {g : S.V → ℝ} (hg : Continuous g) :
    MemLp g 2 (Body.vol S.body) := by
  have := isProbabilityMeasure hμ
  obtain ⟨B, hB⟩ := S.isCompact_body.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable B
    ((Body.ae_mem_vol S.isCompact_body).mono hB)

theorem exists_continuous_near (hμ : MeasureLimit S) {u : S.V → ℝ}
    (hu : MemLp u 2 (Body.vol S.body)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : S.V → ℝ, Continuous g ∧ ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body < ε := by
  have := isProbabilityMeasure hμ
  have hu' : MemLp u (ENNReal.ofReal 2) (Body.vol S.body) := by simpa using hu
  obtain ⟨g, hg, -⟩ := hu'.exists_boundedContinuous_integral_rpow_sub_le two_pos (half_pos hε)
  refine ⟨g, g.continuous, lt_of_le_of_lt (le_of_eq_of_le ?_ hg) (half_lt_self hε)⟩
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  ring

/-- Inner products of restrictions of continuous functions converge. -/
theorem restriction_inner (hμ : MeasureLimit S) {g h : S.V → ℝ} (hg : Continuous g)
    (hh : Continuous h) :
    Tendsto (fun k => F.inner k (restrict S g k) (restrict S h k)) atTop
      (𝓝 (∫ x, g x * h x ∂Body.vol S.body)) :=
  hμ _ (hg.mul hh)

theorem tendsto_nsq_restrict (hμ : MeasureLimit S) {g : S.V → ℝ} (hg : Continuous g) :
    Tendsto (fun k => nsq F k (restrict S g k)) atTop (𝓝 (∫ x, g x ^ 2 ∂Body.vol S.body)) := by
  simpa only [sq] using restriction_inner hμ hg hg

/-- An eventual bound on a real sequence is a bound after enlarging the constant. -/
theorem exists_bound_of_eventually {a : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ k in atTop, a k ≤ B) :
    ∃ B', ∀ k, a k ≤ B' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC⟩ := ((Finset.range N).image a).exists_le
  refine ⟨max B C, fun k => ?_⟩
  rcases lt_or_ge k N with hk | hk
  · exact (hC _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hk))).trans (le_max_right _ _)
  · exact (hN k hk).trans (le_max_left _ _)

theorem Strong.exists_bound (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Strong f u) : ∃ B, ∀ k, nsq F k (f k) ≤ B := by
  obtain ⟨g, hg, -, h⟩ := hf.2 1 one_pos
  refine exists_bound_of_eventually (B := 2 * 1 + 2 * (∫ x, g x ^ 2 ∂Body.vol S.body + 1)) ?_
  filter_upwards [h, (tendsto_nsq_restrict hμ hg).eventually_lt_const (lt_add_one _)] with k h1 h2
  have h3 := nsq_sub_le F (f k) (restrict S g k) (fun _ => 0)
  simp only [sub_zero] at h3
  rw [nsq_sub_comm] at h3
  linarith

/-- **Weak times strong.** The pairings of a weakly and a strongly convergent sequence converge. -/
theorem weak_strong_pairing (hμ : MeasureLimit S) {f g : ∀ k, F.State k → ℝ} {u v : S.V → ℝ}
    (hf : S.Weak f u) (hg : S.Strong g v) :
    Tendsto (fun k => F.inner k (f k) (g k)) atTop (𝓝 (∫ x, u x * v x ∂Body.vol S.body)) := by
  have := isProbabilityMeasure hμ
  obtain ⟨hu, ⟨B, hB⟩, hw⟩ := hf
  rw [Metric.tendsto_atTop']
  suffices ∀ ε > 0, ∀ᶠ k in atTop,
      |F.inner k (f k) (g k) - ∫ x, u x * v x ∂Body.vol S.body| < ε by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (this ε hε)
    exact ⟨N, fun k hk => hN k hk.le⟩
  intro ε hε
  have hB0 : 0 ≤ B := (nsq_nonneg F (f 0)).trans (hB 0)
  set U := ∫ x, u x ^ 2 ∂Body.vol S.body
  have hU0 : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hBU : 0 < B + U + 1 := by positivity
  set δ := (ε / 3) ^ 2 / (B + U + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : (B + U + 1) * δ = (ε / 3) ^ 2 := mul_div_cancel₀ _ hBU.ne'
  obtain ⟨G, hG, h1, h2⟩ := hg.2 δ hδ0
  have h3 := (Metric.tendsto_nhds.1 (hw G hG)) (ε / 3) (by positivity)
  have hGL := memLp_of_continuous hμ hG
  have a1 : |∫ x, u x * (G x - v x) ∂Body.vol S.body| < ε / 3 := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    refine (integral_mul_sq_le hu (hGL.sub hg.1)).trans_lt ?_
    have : U * ∫ x, (G x - v x) ^ 2 ∂Body.vol S.body ≤ U * δ :=
      mul_le_mul_of_nonneg_left h1.le hU0
    simp only [Pi.sub_apply]
    nlinarith
  have a2 : ∫ x, u x * (G x - v x) ∂Body.vol S.body =
      ∫ x, u x * G x ∂Body.vol S.body - ∫ x, u x * v x ∂Body.vol S.body := by
    simp only [mul_sub]
    exact integral_sub (hu.integrable_mul hGL) (hu.integrable_mul hg.1)
  filter_upwards [h2, h3] with k h2 h3
  have b1 : |F.inner k (f k) (fun z => restrict S G k z - g k z)| < ε / 3 := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    refine (inner_sq_le F _ _).trans_lt ?_
    have := mul_le_mul (hB k) h2.le (nsq_nonneg F _) hB0
    simp only [nsq] at this ⊢
    nlinarith
  rw [inner_sub_right] at b1
  rw [a2] at a1
  rw [Real.dist_eq] at h3
  rw [abs_lt] at *
  constructor <;> linarith

/-- Strong convergence implies weak convergence. -/
theorem Strong.weak (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Strong f u) : S.Weak f u := by
  have := isProbabilityMeasure hμ
  refine ⟨hf.1, Strong.exists_bound hμ hf, fun g hg => ?_⟩
  have hgL := memLp_of_continuous hμ hg
  have hw : S.Weak (restrict S g) g := ⟨hgL,
    exists_bound_of_eventually ((tendsto_nsq_restrict hμ hg).eventually_le_const (lt_add_one _)),
    fun h hh => restriction_inner hμ hg hh⟩
  have h := weak_strong_pairing hμ hw hf
  simp only [mul_comm (g _)] at h
  exact h.congr fun k => inner_comm F _ _

/-- Strong convergence implies convergence of the inner products. -/
theorem Strong.tendsto_inner (hμ : MeasureLimit S) {f g : ∀ k, F.State k → ℝ} {u v : S.V → ℝ}
    (hf : S.Strong f u) (hg : S.Strong g v) :
    Tendsto (fun k => F.inner k (f k) (g k)) atTop (𝓝 (∫ x, u x * v x ∂Body.vol S.body)) :=
  weak_strong_pairing hμ (Strong.weak hμ hf) hg

theorem Strong.tendsto_nsq (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Strong f u) :
    Tendsto (fun k => nsq F k (f k)) atTop (𝓝 (∫ x, u x ^ 2 ∂Body.vol S.body)) := by
  simpa only [sq] using Strong.tendsto_inner hμ hf hf

/-- Weak convergence and convergence of the norms imply strong convergence. -/
theorem Weak.strong (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Weak f u)
    (hn : Tendsto (fun k => nsq F k (f k)) atTop (𝓝 (∫ x, u x ^ 2 ∂Body.vol S.body))) :
    S.Strong f u := by
  refine ⟨hf.1, fun δ hδ => ?_⟩
  obtain ⟨g, hg, h⟩ := exists_continuous_near hμ hf.1 hδ
  refine ⟨g, hg, h, ?_⟩
  rw [integral_sub_sq (memLp_of_continuous hμ hg) hf.1] at h
  have ht := ((tendsto_nsq_restrict hμ hg).sub ((hf.2.2 g hg).const_mul 2)).add hn
  filter_upwards [ht.eventually_lt_const h] with k hk
  exact (nsq_sub F (restrict S g k) (f k)).trans_lt hk

/-- Weak limits are unique up to null sets. -/
theorem Weak.ae_eq (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u v : S.V → ℝ}
    (hu : S.Weak f u) (hv : S.Weak f v) : u =ᵐ[Body.vol S.body] v := by
  have := isProbabilityMeasure hμ
  have hw := hu.1.sub hv.1
  have key : ∀ g : S.V → ℝ, Continuous g →
      ∫ x, (u - v) x * g x ∂Body.vol S.body = 0 := fun g hg => by
    have hgL := memLp_of_continuous hμ hg
    have e := tendsto_nhds_unique (hu.2.2 g hg) (hv.2.2 g hg)
    simp only [Pi.sub_apply, sub_mul]
    rw [← sub_eq_zero.2 e]
    exact integral_sub (hu.1.integrable_mul hgL) (hv.1.integrable_mul hgL)
  have h0 : ∫ x, (u - v) x ^ 2 ∂Body.vol S.body ≤ 0 := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨g, hg, h⟩ := exists_continuous_near hμ hw hε
    have hgL := memLp_of_continuous hμ hg
    rw [integral_sub_sq hgL hw, key g hg] at h
    have : 0 ≤ ∫ x, g x ^ 2 ∂Body.vol S.body := integral_nonneg fun _ => sq_nonneg _
    linarith
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hw.integrable_sq).1
    (h0.antisymm (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [h1] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-- The norm is lower semicontinuous along weak convergence. -/
theorem Weak.integral_sq_le (hμ : MeasureLimit S) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Weak f u) {J : ℝ} (hJ : ∃ᶠ k in atTop, nsq F k (f k) ≤ J) :
    ∫ x, u x ^ 2 ∂Body.vol S.body ≤ J := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_continuous_near hμ hf.1 hε
  rw [integral_sub_sq (memLp_of_continuous hμ hg) hf.1] at h
  -- `2 ⟨f, g⟩ - ‖g‖² ≤ ‖f‖²`
  have ht := ((hf.2.2 g hg).const_mul 2).sub (tendsto_nsq_restrict hμ hg)
  have : 2 * ∫ x, u x * g x ∂Body.vol S.body - ∫ x, g x ^ 2 ∂Body.vol S.body ≤ J := by
    refine le_of_tendsto_of_frequently ht (hJ.mono fun k hk => ?_)
    have h1 := nsq_nonneg F (fun z => restrict S g k z - f k z)
    rw [nsq_sub] at h1
    linarith
  linarith

/-! ### Subsequences -/

theorem measureLimit_subseq (hμ : MeasureLimit S) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MeasureLimit (S.subseq φ hφ) := fun g hg => (hμ g hg).comp hφ.tendsto_atTop

theorem metricLimit_subseq (hM : MetricLimit S) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MetricLimit (S.subseq φ hφ) := by
  obtain ⟨c, C, hc, h⟩ := hM
  exact ⟨c, C, hc, fun δ hδ => hφ.tendsto_atTop.eventually (h δ hδ)⟩

theorem Weak.subseq {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Weak f u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (S.subseq φ hφ).Weak (fun k => f (φ k)) u :=
  ⟨hf.1, hf.2.1.imp fun _ h k => h (φ k), fun g hg => (hf.2.2 g hg).comp hφ.tendsto_atTop⟩

theorem Strong.subseq {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Strong f u) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (S.subseq φ hφ).Strong (fun k => f (φ k)) u :=
  ⟨hf.1, fun δ hδ => (hf.2 δ hδ).imp fun _ h => ⟨h.1, h.2.1, hφ.tendsto_atTop.eventually h.2.2⟩⟩

theorem Strong.congr {f : ∀ k, F.State k → ℝ} {u v : S.V → ℝ} (hf : S.Strong f u)
    (h : u =ᵐ[Body.vol S.body] v) : S.Strong f v :=
  ⟨hf.1.ae_eq h, fun δ hδ => (hf.2 δ hδ).imp fun g hg => ⟨hg.1, by
    rw [← integral_congr_ae (h.mono fun x hx => show (g x - u x) ^ 2 = (g x - v x) ^ 2 by rw [hx])]
    exact hg.2.1, hg.2.2⟩⟩

/-! ### The compactness theorem -/

/-- **Compactness.** A sequence with bounded norms and energies has a strongly convergent
subsequence. The arguments are the results of Geometry and Columns. -/
theorem compact_subsequence (hG : UniformGeometry D) (hμ : MeasureLimit S) (hM : MetricLimit S) :
    EnergyCompact S := by
  rintro f ⟨B, hB⟩
  have hN : ∀ k, nsq F k (f k) ≤ B := fun k => by linarith [hB k, energy_nonneg F (f k)]
  have hE : ∀ k, F.energy k (f k) ≤ B := fun k => by linarith [hB k, nsq_nonneg F (f k)]
  have hB0 : 0 ≤ B := (nsq_nonneg F (f 0)).trans (hN 0)
  obtain ⟨A, hA, hav⟩ := finite_average S hG hM
  set δ : ℕ → ℝ := fun l => (1 / 2) ^ l with hδ
  have hδ0 : ∀ l, 0 < δ l := fun l => by positivity
  choose t T ht using fun l => hav (δ l) (hδ0 l)
  -- coefficients for all `k`, with the estimates for large `k`
  have hb : ∀ l k, ∃ b : S.V → ℝ, (∀ f : F.State k → ℝ, ∃ b : S.V → ℝ,
      (∀ y ∈ t l, b y ^ 2 ≤ T l * nsq F k f) ∧
        nsq F k (fun z => ∑ y ∈ t l, b y * tent (t l) (δ l) y (S.pos k z) - f z) ≤
          A * δ l ^ 2 * F.energy k f) →
      (∀ y ∈ t l, b y ^ 2 ≤ T l * nsq F k (f k)) ∧
        nsq F k (fun z => ∑ y ∈ t l, b y * tent (t l) (δ l) y (S.pos k z) - f k z) ≤
          A * δ l ^ 2 * F.energy k (f k) := fun l k => by
    by_cases h : ∀ f : F.State k → ℝ, ∃ b : S.V → ℝ, (∀ y ∈ t l, b y ^ 2 ≤ T l * nsq F k f) ∧
        nsq F k (fun z => ∑ y ∈ t l, b y * tent (t l) (δ l) y (S.pos k z) - f z) ≤
          A * δ l ^ 2 * F.energy k f
    · exact (h (f k)).imp fun b hb _ => hb
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hb
  set R : ℕ → ℝ := fun l => |T l| * B + 1 with hR
  have hR0 : ∀ l, 0 ≤ R l := fun l => by positivity
  let x : ℕ → (Σ l, t l) → ℝ := fun k p => max (-R p.1) (min (R p.1) (b p.1 k p.2))
  have hx : ∀ k, x k ∈ Set.univ.pi fun p : Σ l, t l => Icc (-R p.1) (R p.1) := fun k p _ =>
    ⟨le_max_left _ _, max_le (by linarith [hR0 p.1]) (min_le_left _ _)⟩
  obtain ⟨β, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun p : Σ l, t l => isCompact_Icc).tendsto_subseq hx
  rw [tendsto_pi_nhds] at hlim
  set g : ℕ → S.V → ℝ := fun l v => ∑ y : t l, β ⟨l, y⟩ * tent (t l) (δ l) y v with hg
  have hgc : ∀ l, Continuous (g l) := fun l =>
    continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_tent (hδ0 l) _)
  have hgL := fun l => memLp_of_continuous hμ (hgc l)
  -- the finite approximations are uniformly good along the subsequence
  set C : ℝ := 2 * (A * B) + 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hnear : ∀ l, ∀ᶠ k in atTop,
      nsq F (φ k) (fun z => restrict S (g l) (φ k) z - f (φ k) z) ≤ C * (1 / 4) ^ l := fun l => by
    have hdiff : Tendsto (fun k => (∑ y : t l, |β ⟨l, y⟩ - x (φ k) ⟨l, y⟩|) ^ 2) atTop (𝓝 0) := by
      have : Tendsto (fun k => ∑ y : t l, |β ⟨l, y⟩ - x (φ k) ⟨l, y⟩|) atTop
          (𝓝 (∑ _y : t l, 0)) :=
        tendsto_finsetSum _ fun y _ => by
          simpa using ((hlim ⟨l, y⟩).const_sub (β ⟨l, y⟩)).abs
      simpa using this.pow 2
    filter_upwards [hφ.tendsto_atTop.eventually (ht l),
      hdiff.eventually_le_const (show (0 : ℝ) < (1 / 4) ^ l by positivity)] with k h1 h2
    obtain ⟨h3, h4⟩ := hb l (φ k) h1
    have hxb : ∀ y : t l, x (φ k) ⟨l, y⟩ = b l (φ k) y := fun y => by
      have h5 : b l (φ k) y ^ 2 ≤ |T l| * B := (h3 y y.2).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self _) (nsq_nonneg F _)).trans
          (mul_le_mul_of_nonneg_left (hN _) (abs_nonneg _)))
      have h6 : |b l (φ k) y| ≤ R l := by
        rw [← sq_abs] at h5
        nlinarith [sq_nonneg (|b l (φ k) y| - 1), abs_nonneg (b l (φ k) y)]
      obtain ⟨h7, h8⟩ := abs_le.1 h6
      change max (-R l) (min (R l) (b l (φ k) y)) = _
      rw [min_eq_right h8, max_eq_right h7]
    have h5 : nsq F (φ k) (fun z => restrict S (g l) (φ k) z -
        ∑ y ∈ t l, b l (φ k) y * tent (t l) (δ l) y (S.pos (φ k) z)) ≤ (1 / 4) ^ l := by
      refine (nsq_le_of_abs_le F fun z => ?_).trans h2
      rw [← Finset.sum_coe_sort (t l), ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [← sub_mul, abs_mul, hxb y, abs_of_nonneg (tent_nonneg (hδ0 l) _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (tent_le_one (hδ0 l) y.2 _)
    have h6 : A * δ l ^ 2 * F.energy (φ k) (f (φ k)) ≤ A * B * (1 / 4) ^ l := by
      have e : δ l ^ 2 = (1 / 4) ^ l := by
        rw [hδ, ← pow_mul, mul_comm l, pow_mul]; norm_num
      rw [e, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE _) hA) (by positivity)
    have h7 := nsq_sub_le F (restrict S (g l) (φ k))
      (fun z => ∑ y ∈ t l, b l (φ k) y * tent (t l) (δ l) y (S.pos (φ k) z)) (f (φ k))
    rw [hC]
    linarith
  -- hence the approximations form a Cauchy sequence
  have hq : Tendsto (fun l : ℕ => C * (1 / 4 : ℝ) ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul C
  have hanti : ∀ {N l : ℕ}, N ≤ l → C * (1 / 4 : ℝ) ^ l ≤ C * (1 / 4) ^ N := fun h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hC0
  have hcauchy : ∀ l m N, N ≤ l → N ≤ m →
      ∫ v, (g l v - g m v) ^ 2 ∂Body.vol S.body ≤ 4 * (C * (1 / 4) ^ N) := fun l m N hl hm => by
    refine le_of_tendsto ((tendsto_nsq_restrict hμ ((hgc l).sub (hgc m))).comp hφ.tendsto_atTop) ?_
    filter_upwards [hnear l, hnear m] with k h1 h2
    have h3 := nsq_sub_le F (restrict S (g l) (φ k)) (f (φ k)) (restrict S (g m) (φ k))
    rw [nsq_sub_comm F (f (φ k))] at h3
    refine h3.trans ?_
    linarith [hanti hl, hanti hm]
  obtain ⟨u, hu, hgu⟩ := exists_limit hgL (by simpa using hq.const_mul 4) hcauchy
  refine ⟨φ, hφ, u, hu, fun ε hε => ?_⟩
  obtain ⟨l, h1, h2⟩ := ((hgu.eventually_lt_const hε).and (hq.eventually_lt_const hε)).exists
  exact ⟨g l, hgc l, h1, (hnear l).mono fun k hk => hk.trans_lt h2⟩

/-- A weakly convergent sequence with bounded energies converges strongly, without passing to a
subsequence. -/
theorem Weak.strong_of_energy (hG : UniformGeometry D) (hμ : MeasureLimit S) (hM : MetricLimit S)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Weak f u)
    (hE : ∃ B, ∀ k, F.energy k (f k) ≤ B) : S.Strong f u := by
  refine Weak.strong hμ hf (tendsto_of_subseq_tendsto fun ns hns => ?_)
  obtain ⟨ψ, -, hψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨B, hB⟩ := hE
  obtain ⟨B', hB'⟩ := hf.2.1
  obtain ⟨φ, hφ, v, hv⟩ := compact_subsequence hG (measureLimit_subseq hμ hψ)
    (metricLimit_subseq hM hψ) (fun k => f (ns (ψ k)))
    ⟨B' + B, fun k => add_le_add (hB' _) (hB _)⟩
  have hμ' := measureLimit_subseq (measureLimit_subseq hμ hψ) hφ
  have hw := Weak.subseq (Weak.subseq hf hψ) hφ
  exact ⟨ψ ∘ φ, Strong.tendsto_nsq hμ'
    (Strong.congr hv (Weak.ae_eq hμ' (Strong.weak hμ' hv) hw))⟩

/-! ### No concentration of mass -/

/-- The squared mass `μ_L(1_E f²)` on a set of states. -/
noncomputable def massOn (F : FiberFamily D) (k : ℕ) (E : Finset (F.State k)) (f : F.State k → ℝ) :
    ℝ := (F.card k : ℝ)⁻¹ * ∑ z ∈ E, f z ^ 2

theorem massOn_nonneg {k : ℕ} (E : Finset (F.State k)) (f : F.State k → ℝ) : 0 ≤ massOn F k E f :=
  mul_nonneg (inv_card_pos F).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Strong.no_concentration {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Strong f u)
    {E : ∀ k, Finset (F.State k)}
    (hE : Tendsto (fun k => ((E k).card : ℝ) / F.card k) atTop (𝓝 0)) :
    Tendsto (fun k => massOn F k (E k) (f k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, -, h⟩ := hf.2 (ε / 4) (by positivity)
  obtain ⟨B, hB⟩ := S.isCompact_body.exists_bound_of_continuousOn hg.continuousOn
  have hE' : Tendsto (fun k => 2 * (B ^ 2 * (((E k).card : ℝ) / F.card k))) atTop (𝓝 0) := by
    simpa using (hE.const_mul (B ^ 2)).const_mul 2
  filter_upwards [h, hE'.eventually_lt_const (half_pos hε)] with k h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (massOn_nonneg _ _)]
  have h3 : ∑ z ∈ E k, f k z ^ 2 ≤
      2 * ∑ z, (g (S.pos k z) - f k z) * (g (S.pos k z) - f k z) + 2 * ((E k).card * B ^ 2) := by
    calc _ ≤ ∑ z ∈ E k, (2 * ((g (S.pos k z) - f k z) * (g (S.pos k z) - f k z)) + 2 * B ^ 2) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h4 : g (S.pos k z) ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hB _ (S.pos_mem_body k z)) 2
          nlinarith [sq_nonneg (g (S.pos k z) - f k z + g (S.pos k z))]
      _ = 2 * ∑ z ∈ E k, (g (S.pos k z) - f k z) * (g (S.pos k z) - f k z) +
          2 * ((E k).card * B ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (E k))
            fun z _ _ => mul_self_nonneg (g (S.pos k z) - f k z)
          linarith
  have h5 := mul_le_mul_of_nonneg_left h3 (inv_card_pos F (k := k)).le
  simp only [FiberFamily.inner] at h1
  have e : (F.card k : ℝ)⁻¹ * (2 * ((E k).card * B ^ 2)) =
      2 * (B ^ 2 * (((E k).card : ℝ) / F.card k)) := by ring
  rw [mul_add, e] at h5
  exact h5.trans_lt (by linarith)

/-- **No concentration.** Bounded norms and energies exclude concentration of squared mass on sets
of vanishing proportion, such as the incomplete columns near the boundary. -/
theorem no_concentration (hG : UniformGeometry D) (hμ : MeasureLimit S) (hM : MetricLimit S)
    {f : ∀ k, F.State k → ℝ} (hf : ∃ B, ∀ k, nsq F k (f k) + F.energy k (f k) ≤ B)
    {E : ∀ k, Finset (F.State k)}
    (hE : Tendsto (fun k => ((E k).card : ℝ) / F.card k) atTop (𝓝 0)) :
    Tendsto (fun k => massOn F k (E k) (f k)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, -, hψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, u, hu⟩ := compact_subsequence hG (measureLimit_subseq hμ hψ)
    (metricLimit_subseq hM hψ) (fun k => f (ns (ψ k))) (hf.imp fun _ h k => h _)
  exact ⟨ψ ∘ φ, Strong.no_concentration hu (E := fun k => E (ns (ψ (φ k))))
    (hE.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop))⟩

end Convergence

end ReflectedFiber.Compact
