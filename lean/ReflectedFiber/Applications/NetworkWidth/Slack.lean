import ReflectedFiber.Applications.NetworkWidth.Transport
import FiberMix.Slack
import Mathlib.Analysis.Matrix.Normed

/-!
# Inequality descriptions and the slack map

`paper/families.tex` L277–294 and `paper/benchmarks.tex` L292–308. `IneqState C h` is the set
`S_h = {x ∈ ℕ^I : C x ≤ h}` and `slackEquiv C h` the lift `x ↦ (x, h - C x)`. `ineqP B h` is the
half-lazy walk on `S_h` itself: a proposal is rejected if it violates `x ≥ 0` or `C x ≤ h`.
-/

noncomputable section

namespace ReflectedFiber.NetworkWidth

open FiberMix Finset

/-! ### Change of the width -/

/-- The estimates in a width `D` give those in any width `W` comparable to it. -/
theorem Order.rescale {m n : ℕ} {D : MoveData m n} {S : SingleFiber D} {h : 1 < S.card} {w W : ℕ}
    {c C d₀ α K : ℝ} (H : Order S h w c C d₀) (hc : 0 < c) (hC : 0 < C) (hα : 0 < α)
    (hW : 0 < W) (hlo : α * W ≤ w) (hhi : (w : ℝ) ≤ K * W) :
    Order S h W (c * min (α ^ 2) (K ^ 2)⁻¹) (C * max (K ^ 2) (α ^ 2)⁻¹) (d₀ / α) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hw : (0 : ℝ) < w := (by positivity : (0 : ℝ) < α * W).trans_le hlo
  have h1 : α ^ 2 * (W : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlo 2
  have h2 : (w : ℝ) ^ 2 ≤ K ^ 2 * (W : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw.le hhi 2
  have h3 : (K ^ 2)⁻¹ * ((W : ℝ) ^ 2)⁻¹ ≤ ((w : ℝ) ^ 2)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) h2
  have h4 : ((w : ℝ) ^ 2)⁻¹ ≤ (α ^ 2)⁻¹ * ((W : ℝ) ^ 2)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) h1
  have key {t X Y : ℝ} (hY : 0 ≤ Y) (hb : Between c C t X)
      (hl : min (α ^ 2) (K ^ 2)⁻¹ * Y ≤ X) (hu : X ≤ max (K ^ 2) (α ^ 2)⁻¹ * Y) :
      Between (c * min (α ^ 2) (K ^ 2)⁻¹) (C * max (K ^ 2) (α ^ 2)⁻¹) t Y := by
    constructor
    · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hl hc.le).trans hb.1
    · rw [mul_assoc]; exact hb.2.trans (mul_le_mul_of_nonneg_left hu hC.le)
  have h5 : min (α ^ 2) (K ^ 2)⁻¹ * (W : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1
  have h6 : (w : ℝ) ^ 2 ≤ max (K ^ 2) (α ^ 2)⁻¹ * (W : ℝ) ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨key (by positivity) H.1
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h3)
      (h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))),
    key (by positivity) H.2.1 h5 h6, fun hd ε hε hq => ?_⟩
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  refine key (by positivity) (H.2.2 (((div_le_iff₀' hα).1 hd).trans hlo) ε hε hq) ?_ ?_
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 hlog
  · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 hlog

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-! ### The slack map -/

/-- The lift preserves the maximum norm up to the image under `C`. -/
theorem slack_norm (C : Matrix J I ℤ) (h : J → ℤ) (x y : IneqState C h) :
    δ (slackEquiv C h x) (slackEquiv C h y) =
      max (maxAbs (x.1 - y.1)) (maxAbs (C.mulVec (x.1 - y.1))) :=
  δ_slackEquiv C h x y

section OperatorNorm

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

omit [DecidableEq J] in
/-- The largest absolute row sum is the operator norm `‖C‖_{∞ → ∞}`. -/
theorem maxRowAbsSum_eq_norm (C : Matrix J I ℤ) :
    (maxRowAbsSum C : ℝ) = ‖C.map (Int.cast : ℤ → ℝ)‖ := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_natCast, maxRowAbsSum]
  congr 1
  rw [Finset.apply_sup_eq_sup_comp (Nat.cast : ℕ → NNReal) (fun a b => Nat.cast_max a b)
    Nat.cast_zero]
  refine sup_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [NNReal.natCast_natAbs, Matrix.map_apply]
  exact NNReal.eq (by simp [Int.norm_eq_abs])

end OperatorNorm

/-- The lift carries the uniform law to the uniform law. -/
theorem slack_uniform (C : Matrix J I ℤ) (h : J → ℤ) [Finite (IneqState C h)]
    [Finite (State (slackMatrix C) h)] [Nonempty (IneqState C h)]
    [Nonempty (State (slackMatrix C) h)] (x : IneqState C h) :
    FiberMix.uniform (slackEquiv C h x) = FiberMix.uniform x :=
  uniform_equiv (slackEquiv C h) x _

/-- For a list `G` of moves of the original variables, the lifted graph is the graph of the moves
`G` on `S_h`. Its connectivity can be checked there. -/
theorem slack_adj [DecidableEq I] (C : Matrix J I ℤ) (h : J → ℤ) (G : Finset (I → ℤ))
    (hne : G.Nonempty) (hzero : ∀ g ∈ G, g ≠ 0) (hneg : ∀ g ∈ G, -g ∉ G) (x y : IneqState C h) :
    (graph (slackMatrix C) (liftMoves C G hne hzero hneg) h).Adj (slackEquiv C h x)
      (slackEquiv C h y) ↔ y.1 - x.1 ∈ G ∨ x.1 - y.1 ∈ G := by
  have hd (x y : IneqState C h) :
      (slackEquiv C h y).1 - (slackEquiv C h x).1 = liftDir C (y.1 - x.1) := by
    funext k
    cases k with
    | inl i => rfl
    | inr j =>
      change (h j - C.mulVec y.1 j) - (h j - C.mulVec x.1 j) = -C.mulVec (y.1 - x.1) j
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
  have hm (g : I → ℤ) : liftDir C g ∈ (liftMoves C G hne hzero hneg).val ↔ g ∈ G := by
    change liftDir C g ∈ G.image (liftDir C) ↔ _
    exact (liftDir_injective C).mem_finset_image
  rw [graph_adj, Adj, mem_signed, neg_sub, hd, hd, hm, hm]

/-- A connected nontrivial set `S_h` as a slice of `[C I]`. -/
def slackSlice {C : Matrix J I ℤ} {B : Moves (slackMatrix C)} {h : J → ℤ} [Finite (IneqState C h)]
    [Nontrivial (IneqState C h)] (hconn : (graph (slackMatrix C) B h).Connected) :
    Slice (slackMatrix C) B :=
  ⟨h, (finite_ineqState_iff C h).1 inferInstance, (nontrivial_ineqState_iff C h).1 inferInstance,
    hconn⟩

/-- Thresholds of the walk on `S_h` are mixing times of the lifted fiber. -/
theorem hit_slack {C : Matrix J I ℤ} {B : Moves (slackMatrix C)} {h : J → ℤ}
    [Finite (IneqState C h)] [Nontrivial (IneqState C h)]
    (hconn : (graph (slackMatrix C) B h).Connected) {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    Hit (ineqP B h) ε t ↔
      (single (slackSlice hconn)).mixTime (single (slackSlice hconn)).P ε = t := by
  have : Finite (State (slackMatrix C) h) := (slackSlice hconn).finite
  have : Nonempty (State (slackMatrix C) h) := (slackSlice hconn).nontrivial.to_nonempty
  rw [← hit_single (slackSlice hconn) hε]
  exact ((slackModelEquiv_P B h).hit_iff ε t).symm

/-- **Widths and mixing times of `S_h`** for a fixed matrix `C` and a fixed list `B`. The width
comparison holds for every `h`. The constants depend on `C` and `B` only. -/
theorem inequality (C : Matrix J I ℤ) (B : Moves (slackMatrix C)) :
    ∃ c C₁ d₀ : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < d₀ ∧
      ∀ (h : J → ℤ) [Finite (IneqState C h)] [Nontrivial (IneqState C h)]
        (hconn : (graph (slackMatrix C) B h).Connected),
        ineqWidth C h ≤ (single (slackSlice hconn)).width ∧
        (single (slackSlice hconn)).width ≤ max 1 (maxRowAbsSum C) * ineqWidth C h ∧
        Order (single (slackSlice hconn)) (one_lt_card_single _) (ineqWidth C h) c C₁ d₀ := by
  obtain ⟨c, C₀, d₀, hc, hC, hd, H⟩ := uniform (slackMatrix C) B
  have hK : (0 : ℝ) < (max 1 (maxRowAbsSum C) : ℕ) :=
    Nat.cast_pos.2 (one_pos.trans_le (le_max_left _ _))
  refine ⟨c * min (1 ^ 2) (((max 1 (maxRowAbsSum C) : ℕ) : ℝ) ^ 2)⁻¹,
    C₀ * max (((max 1 (maxRowAbsSum C) : ℕ) : ℝ) ^ 2) (1 ^ 2)⁻¹, d₀ / 1, by positivity,
    by positivity, by positivity, fun h _ _ hconn => ?_⟩
  · have : Finite (State (slackMatrix C) h) := (slackSlice hconn).finite
    have hw := widthSlack C h
    have hD : (single (slackSlice hconn)).width = D (slackMatrix C) h := width_single _
    have hpos : 0 < ineqWidth C h := by
      have h1 := (SingleFiber.width_pos_iff _).2 (one_lt_card_single (slackSlice hconn))
      rw [hD] at h1
      exact Nat.pos_of_mul_pos_left (h1.trans_le hw.2)
    refine ⟨hD ▸ hw.1, hD ▸ hw.2, (H (slackSlice hconn)).rescale hc hC one_pos hpos ?_ ?_⟩
    · rw [one_mul]
      exact Nat.cast_le.2 hw.1
    · rw [← Nat.cast_mul]
      exact Nat.cast_le.2 hw.2

/-! ### Knapsacks with fixed weights -/

variable [DecidableEq I] [Nonempty I]

/-- The states of a knapsack whose capacity is at least the smallest weight. -/
def knapsackSlice (a : I → ℕ) (ha : ∀ i, 0 < a i) {H : ℕ} (hH : minWeight a ≤ H) :
    Slice (slackMatrix (knapsackMatrix a)) (knapsackMoves a) :=
  haveI := knapsack_finite ha H
  haveI := (knapsack_nontrivial_iff ha H).2 hH
  slackSlice (knapsack_connected a H)

/-- **Knapsack.** The width is `⌊H / min a⌋`, the unit moves connect, and the walk takes order `H²`
proposals once `H ≥ min a`. -/
theorem knapsack (a : I → ℕ) (ha : ∀ i, 0 < a i) :
    (∀ H : ℕ, haveI := knapsack_finite ha H
      ineqWidth (knapsackMatrix a) (knapsackRHS H) = H / minWeight a) ∧
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧ ∀ (H : ℕ) (hH : minWeight a ≤ H),
      Order (single (knapsackSlice a ha hH)) (one_lt_card_single _) H c C d₀ := by
  refine ⟨fun H => haveI := knapsack_finite ha H; knapsack_width ha H, ?_⟩
  obtain ⟨c, C, d₀, hc, hC, hd, h⟩ := inequality (knapsackMatrix a) (knapsackMoves a)
  have hm : (0 : ℝ) < minWeight a := Nat.cast_pos.2 (minWeight_pos ha)
  refine ⟨c * min ((2 * (minWeight a : ℝ))⁻¹ ^ 2) (((minWeight a : ℝ)⁻¹) ^ 2)⁻¹,
    C * max (((minWeight a : ℝ)⁻¹) ^ 2) ((2 * (minWeight a : ℝ))⁻¹ ^ 2)⁻¹,
    d₀ / (2 * (minWeight a : ℝ))⁻¹, by positivity, by positivity, by positivity, fun H hH => ?_⟩
  · have := knapsack_finite ha H
    have := (knapsack_nontrivial_iff ha H).2 hH
    have h1 := (h (knapsackRHS H) (knapsack_connected a H)).2.2
    have h2 := knapsack_width_bounds_H ha hH
    rw [← knapsack_width ha H] at h2
    exact h1.rescale hc hC (α := (2 * (minWeight a : ℝ))⁻¹) (K := (minWeight a : ℝ)⁻¹)
      (by positivity) ((minWeight_pos ha).trans_le hH) h2.1 h2.2

/-- Below the smallest weight the only state is `0`, so the mixing time is zero. The order `H²` in
the text therefore needs `H ≥ min a`. -/
theorem knapsack_small {a : I → ℕ} (ha : ∀ i, 0 < a i) {H : ℕ} (hH : H < minWeight a) :
    haveI := knapsack_finite ha H
    Subsingleton (KnapsackState a H) ∧
      ∀ ε : ℝ, 0 < ε → Hit (ineqP (knapsackMoves a) (knapsackRHS H)) ε 0 :=
  ⟨knapsack_subsingleton_of_lt ha hH, fun ε hε => knapsack_hit_zero_of_lt ha hH ε hε⟩

theorem minWeight_unit : minWeight unitWeight1 = 1 := by
  obtain ⟨i, hi⟩ := exists_eq_minWeight unitWeight1
  exact hi.symm

/-- On `0 ≤ x ≤ 2 ^ j` the unit walk takes order `4 ^ j` attempts. -/
theorem interval_binary :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
      let S := single (knapsackSlice unitWeight1 (fun _ => Nat.one_pos)
        (minWeight_unit.trans_le (Nat.one_le_two_pow (n := j))))
      Between c C (S.mixTime S.P (1 / 4) : ℝ) (4 ^ j) := by
  obtain ⟨-, c, C, d₀, hc, hC, -, h⟩ := knapsack unitWeight1 fun _ => Nat.one_pos
  refine ⟨c, C, hc, hC, fun j => ?_⟩
  have h1 := (h (2 ^ j) (minWeight_unit.trans_le Nat.one_le_two_pow)).2.1
  have h2 : ((2 ^ j : ℕ) : ℝ) ^ 2 = 4 ^ j := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rwa [h2] at h1

end ReflectedFiber.NetworkWidth
