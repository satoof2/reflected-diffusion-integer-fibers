import ReflectedFiber.Applications.OrderCorollaries.Grid
import FiberMix.Consequences
import FiberMix.NoCutoff

/-!
# Two move lists, the number of states, and cutoff

Chapter 9 of the paper (`paper/scale.tex`, "Consequences for fixed moves") and its proofs in
Chapter 27 (`paper/analysis.tex`, "Changing the move list" to "Excluding cutoff").

* `basis`, `basis_fixed`: Corollary co:basis for both kernels.
* `size` (in `OrderCorollaries.Size`): Corollary co:size.
* `sharp` (in `OrderCorollaries.Grid`): one matrix and move list for all exponents.
* `slow_mode`, `noCutoff`: no total variation cutoff when the width tends to infinity.
* `absGap_le`, `not_rapid`, `not_expander`: the statements on expansion and rapid mixing.

The estimates come from UniformOrder and RawWeights and from FiberMix (commit `570a7f57`). No analytic
statement is a hypothesis. Statements which the paper quotes from other work are not proved here.
-/

noncomputable section

namespace ReflectedFiber.OrderCorollaries

open Filter Topology
open ReflectedFiber.Gaussian (fmMoves)
open FiberMix (Between)

variable {m n : ℕ}

/-! ### Changing the move list -/

section Basis

variable {D₁ D₂ : MoveData m n}

/-- The mixing times at accuracy `ε` for two move lists are comparable, for both kernels. -/
def Comparable (S₁ : SingleFiber D₁) (S₂ : SingleFiber D₂) (c C ε : ℝ) : Prop :=
  Between c C (S₁.mixTime S₁.P ε : ℝ) (S₂.mixTime S₂.P ε) ∧
    Between c C (S₁.mixTime S₁.K ε : ℝ) (S₂.mixTime S₂.K ε)

/-- The states, and hence `D` and `M`, do not depend on the moves. -/
theorem width_card_eq (hA : D₁.A = D₂.A) (S₁ : SingleFiber D₁) (S₂ : SingleFiber D₂)
    (hb : S₁.rhs = S₂.rhs) : S₁.width = S₂.width ∧ S₁.card = S₂.card := by
  obtain ⟨A, _, _, _, _, _⟩ := D₁
  obtain ⟨A', _, _, _, _, _⟩ := D₂
  obtain rfl : A = A' := hA
  obtain ⟨b, _, _, _⟩ := S₁
  obtain ⟨b', _, _, _⟩ := S₂
  obtain rfl : b = b' := hb
  exact ⟨rfl, rfl⟩

private theorem comparable_of {S₁ : SingleFiber D₁} {S₂ : SingleFiber D₂} {h₁ : 1 < S₁.card}
    {h₂ : 1 < S₂.card} {c C ε : ℝ} (hε : 0 < ε)
    (hP : FiberMix.ComparableTime (S₁.slice h₁).P (S₂.slice h₂).P ε c C)
    (hK : FiberMix.ComparableTime (S₁.slice h₁).K (S₂.slice h₂).K ε c C) :
    Comparable S₁ S₂ c C ε := by
  obtain ⟨_, _, a, b, h⟩ := hP
  obtain ⟨_, _, a', b', h'⟩ := hK
  rw [← (S₁.hit_slice_P h₁ hε).1 a, ← (S₂.hit_slice_P h₂ hε).1 b] at h
  rw [← (S₁.hit_slice_K h₁ hε).1 a', ← (S₂.hit_slice_K h₂ hε).1 b'] at h'
  exact ⟨h, h'⟩

/-- **Corollary co:basis.** The constants depend on the matrix and both lists. The right hand side
is arbitrary, subject to connectivity by each of the lists. -/
theorem basis (D₁ D₂ : MoveData m n) (hA : D₁.A = D₂.A) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ (S₁ : SingleFiber D₁) (S₂ : SingleFiber D₂), S₁.rhs = S₂.rhs → 1 < S₁.card →
        Comparable S₁ S₂ c C (1 / 4) ∧
        (d₀ ≤ S₁.width → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → Comparable S₁ S₂ c C ε) := by
  have hcard := fun S₁ S₂ hb => (width_card_eq hA S₁ S₂ hb).2
  obtain ⟨A, B₁, p₁, p₂, p₃, p₄⟩ := D₁
  obtain ⟨A', B₂, r₁, r₂, r₃, r₄⟩ := D₂
  obtain rfl : A = A' := hA
  obtain ⟨c, C, d₀, hc, hC, hd, H⟩ := FiberMix.basisCompare_slice A
    (fmMoves ⟨A, B₁, p₁, p₂, p₃, p₄⟩) (fmMoves ⟨A, B₂, r₁, r₂, r₃, r₄⟩)
  refine ⟨c, C, d₀, hc, hC, hd, fun S₁ S₂ hb h₁ => ?_⟩
  have h₂ : 1 < S₂.card := hcard S₁ S₂ hb ▸ h₁
  obtain ⟨hP, hK⟩ := H (S₁.slice h₁) (S₂.slice h₂) hb
  exact ⟨comparable_of (by norm_num) hP.1 hK.1,
    fun hw ε h0 h1 => comparable_of h0 (hP.2 hw ε h0 h1) (hK.2 hw ε h0 h1)⟩

/-- Corollary co:basis at one accuracy `0 < ε ≤ 1 / 4`, for every width. Here the constants also
depend on `ε`. -/
theorem basis_fixed (D₁ D₂ : MoveData m n) (hA : D₁.A = D₂.A) (ε : ℝ) (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S₁ : SingleFiber D₁) (S₂ : SingleFiber D₂),
      S₁.rhs = S₂.rhs → 1 < S₁.card → Comparable S₁ S₂ c C ε := by
  have hcard := fun S₁ S₂ hb => (width_card_eq hA S₁ S₂ hb).2
  obtain ⟨A, B₁, p₁, p₂, p₃, p₄⟩ := D₁
  obtain ⟨A', B₂, r₁, r₂, r₃, r₄⟩ := D₂
  obtain rfl : A = A' := hA
  obtain ⟨c, C, hc, hC, H⟩ := FiberMix.basisCompare_fixed_eps_slice A
    (fmMoves ⟨A, B₁, p₁, p₂, p₃, p₄⟩) (fmMoves ⟨A, B₂, r₁, r₂, r₃, r₄⟩) ε h0 h1
  refine ⟨c, C, hc, hC, fun S₁ S₂ hb h₁ => ?_⟩
  have h₂ : 1 < S₂.card := hcard S₁ S₂ hb ▸ h₁
  obtain ⟨hP, hK⟩ := H (S₁.slice h₁) (S₂.slice h₂) hb
  exact comparable_of h0 hP hK

end Basis

variable {D : MoveData m n}

/-! ### Cutoff -/

/-- Cutoff for a sequence of mixing times `T k ε`, as defined in Chapter 9: the ratio at any two
fixed thresholds in `(0, 1)` tends to one. -/
def Cutoff (T : ℕ → ℝ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    Tendsto (fun k => (T k a : ℝ) / (T k b : ℝ)) atTop (𝓝 1)

/-- There is a threshold `a < 1 / 4`, depending only on the matrix and the moves, at which every
fiber of large width needs more than twice the time `mix (1 / 4)`. -/
theorem slow_mode (D : MoveData m n) :
    ∃ a ∈ Set.Ioo (0 : ℝ) (1 / 4), ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ S : SingleFiber D, d₀ ≤ S.width →
      2 * S.mixTime S.P (1 / 4) < S.mixTime S.P a ∧
      2 * S.mixTime S.K (1 / 4) < S.mixTime S.K a := by
  obtain ⟨_, C₁, _, _, hC₁, _, H₁⟩ := UniformOrder.uniform_order D
  obtain ⟨_, C, _, hC, H⟩ := both_quarter D
  have ha := FiberMix.cutoffThreshold_mem_Ioo C (2 * C₁)
  refine ⟨_, ha, max 1 (2 * (2 * C₁)), lt_max_of_lt_left one_pos, fun S hS => ?_⟩
  have hw1 : (1 : ℝ) ≤ S.width := (le_max_left _ _).trans hS
  have hw2 : 2 * (2 * C₁) ≤ (S.width : ℝ) ^ 2 :=
    ((le_max_right _ _).trans hS).trans (le_self_pow₀ hw1 two_ne_zero)
  have hw0 : (0 : ℝ) < S.width := one_pos.trans_le hw1
  have h : 1 < S.card := S.width_pos_iff.1 (by exact_mod_cast hw0)
  have := S.one_lt_card_iff.1 h
  have hgap : FiberMix.gap S.kernelP * (S.width : ℝ) ^ 2 ≤ C₁ := by
    have h1 := (H₁ S h).1.2
    rw [← SingleFiber.gap_slice, SingleFiber.kernelP_slice, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)] at h1
    exact h1
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  constructor
  · exact (FiberMix.two_mul_lt_of_slow_gap S.kernelP hw0 hC (by linarith) hw2
      ((S.hit_P_iff hq).2 rfl) (H S h).1.2 ((S.hit_P_iff ha.1).2 rfl)).2.1
  · exact (FiberMix.two_mul_lt_of_slow_gap S.kernelK hw0 hC
      (by rw [S.gap_kernelK]; linarith) hw2
      ((S.hit_K_iff hq).2 rfl) (H S h).2.2 ((S.hit_K_iff ha.1).2 rfl)).2.1

/-- **No total variation cutoff**, for either kernel, along any sequence of connected fibers whose
width tends to infinity. The mixing time in the denominator is positive for the pair of thresholds
used in the proof. -/
theorem noCutoff (S : ℕ → SingleFiber D) (hS : Tendsto (fun k => (S k).width) atTop atTop) :
    ¬ Cutoff (fun k => (S k).mixTime (S k).P) ∧ ¬ Cutoff (fun k => (S k).mixTime (S k).K) := by
  obtain ⟨a, ha, d₀, hd, H⟩ := slow_mode D
  have hev : ∀ᶠ k in atTop, d₀ ≤ (S k).width :=
    (tendsto_natCast_atTop_atTop.comp hS).eventually_ge_atTop d₀
  have key (T : ℕ → ℝ → ℕ) (h1 : ∀ᶠ k in atTop, 1 ≤ T k (1 / 4))
      (h2 : ∀ᶠ k in atTop, 2 * T k (1 / 4) < T k a) : ¬ Cutoff T := fun hc => by
    refine FiberMix.not_tendsto_one_of_eventually_gt_two ?_
      (hc a (1 / 4) ha.1 ha.2 (by norm_num))
    filter_upwards [h1, h2] with k h1 h2
    have h1' : (0 : ℝ) < T k (1 / 4) := by exact_mod_cast h1
    rw [lt_div_iff₀ h1']
    exact_mod_cast h2
  have hcard {k : ℕ} (hk : d₀ ≤ (S k).width) : 1 < (S k).card :=
    (S k).width_pos_iff.1 (by exact_mod_cast hd.trans_le hk)
  exact ⟨key _ (hev.mono fun k hk =>
      SingleFiber.one_le_mixTime_P (hcard hk) (by norm_num) (by norm_num))
      (hev.mono fun k hk => (H _ hk).1),
    key _ (hev.mono fun k hk =>
      SingleFiber.one_le_mixTime_K (hcard hk) (by norm_num) (by norm_num))
      (hev.mono fun k hk => (H _ hk).2)⟩

/-! ### Expansion and rapid mixing -/

/-- `ρ(K)`, the largest absolute value of an eigenvalue of the rejection kernel on functions of mean
zero. -/
def absRate (S : SingleFiber D) : ℝ := sSup (abs '' Clocks.meanZeroEigenvalues S.K)

theorem absRate_eq (S : SingleFiber D) [Nontrivial S.State] :
    absRate S = FiberMix.rho S.kernelK := (Clocks.isGreatest_rho S.kernelK).csSup_eq

/-- The supremum is attained on a nontrivial fiber. -/
theorem isGreatest_absRate (S : SingleFiber D) (h : 1 < S.card) :
    IsGreatest (abs '' Clocks.meanZeroEigenvalues S.K) (absRate S) := by
  have := S.one_lt_card_iff.1 h
  rw [absRate_eq]
  exact Clocks.isGreatest_rho S.kernelK

theorem absRate_lt_one (S : SingleFiber D) (h : 1 < S.card) : absRate S < 1 := by
  have := S.one_lt_card_iff.1 h
  rw [absRate_eq]
  exact S.rho_kernelK_lt_one

/-- `1 - ρ(K) ≤ 2 γ ≤ C M ^ (-2 / q)`, where `γ` is the gap of `P`. The dimension of the affine span
of the states may replace `q`. -/
theorem absGap_le (D : MoveData m n) : ∃ C : ℝ, 0 < C ∧ ∀ (S : SingleFiber D) (h : 1 < S.card),
    1 - absRate S ≤ 2 * (1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩) ∧
    2 * (1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩) ≤
      C * (S.card : ℝ) ^ (-2 / (D.kerDim : ℝ)) ∧
    2 * (1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩) ≤
      C * (S.card : ℝ) ^ (-2 / (S.affDim : ℝ)) := by
  obtain ⟨C, hC, H⟩ := FiberMix.absGap_K_le_rpow D.A (fmMoves D)
  refine ⟨C, hC, fun S h => ?_⟩
  have := S.one_lt_card_iff.1 h
  have h1 := H (S.slice h)
  rw [SingleFiber.gap_slice, SingleFiber.kernelK_slice] at h1
  rw [absRate_eq, kerDim_eq, affDim_eq]
  exact h1

/-- `M ^ (2 / q)` grows faster than every power of `1 + log M`. -/
theorem tendsto_rpow_div_log {q : ℕ} (hq : 0 < q) (j : ℕ) :
    Tendsto (fun M : ℝ => M ^ (2 / (q : ℝ)) / (1 + Real.log M) ^ j) atTop atTop :=
  FiberMix.tendsto_rpow_div_one_add_log_pow (by positivity) j

/-- **No rapid mixing.** In any class of connected fibers with unbounded numbers of states, neither
`(1 - ρ(K))⁻¹` nor the mixing time of either kernel is bounded by a polynomial in `log M`. -/
theorem not_rapid (F : Set (SingleFiber D)) (hF : ∀ N, ∃ S ∈ F, N ≤ S.card) (j : ℕ) (R : ℝ) :
    ∃ S ∈ F, 1 < S.card ∧
      R * (1 + Real.log S.card) ^ j < (1 - absRate S)⁻¹ ∧
      R * (1 + Real.log S.card) ^ j < S.mixTime S.P (1 / 4) ∧
      R * (1 + Real.log S.card) ^ j < S.mixTime S.K (1 / 4) := by
  obtain ⟨C, hC, H⟩ := absGap_le D
  obtain ⟨c, _, hc, _, H'⟩ := size D
  obtain ⟨S₀, -, hS₀⟩ := hF 2
  have hq : (0 : ℝ) < D.kerDim := by exact_mod_cast one_le_kerDim S₀ hS₀
  obtain ⟨M₀, -, hM₀⟩ := FiberMix.exists_threshold_rpow_gt_log_pow
    (β := 2 / (D.kerDim : ℝ)) (by positivity) j (|R| * (C + c⁻¹))
  obtain ⟨S, hS, hcard⟩ := hF (max 2 ⌈M₀⌉₊)
  have h : 1 < S.card := (le_max_left _ _).trans hcard
  have hM : (1 : ℝ) ≤ S.card := by exact_mod_cast h.le
  have hlt := hM₀ S.card (Nat.ceil_le.1 ((le_max_right _ _).trans hcard))
  set U := (S.card : ℝ) ^ (2 / (D.kerDim : ℝ)) with hU
  set l := (1 + Real.log S.card) ^ j
  have hl : 0 ≤ l := pow_nonneg (by linarith [Real.log_nonneg hM]) j
  have hR : R * l ≤ |R| * l := mul_le_mul_of_nonneg_right (le_abs_self R) hl
  have hRl : 0 ≤ |R| * l := by positivity
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have hgap : 1 - absRate S ≤ C / U := by
    have h1 := (H S h).1.trans (H S h).2.1
    rwa [neg_div, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv] at h1
  have hpos : 0 < 1 - absRate S := sub_pos.2 (absRate_lt_one S h)
  have hinv : U / C ≤ (1 - absRate S)⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ hpos hgap
  have h1 : R * l < U / C := by
    rw [lt_div_iff₀ hC]
    nlinarith [mul_nonneg hRl hc'.le, mul_le_mul_of_nonneg_right hR hC.le]
  have h2 : R * l < c * U := by
    have h3 : |R| * l ≤ c * (|R| * (C + c⁻¹) * l) := by
      have : c * (|R| * (C + c⁻¹) * l) = |R| * l * (c * C) + |R| * l * (c * c⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hc.ne', mul_one]
      nlinarith [mul_nonneg hRl (mul_pos hc hC).le]
    exact (hR.trans h3).trans_lt (mul_lt_mul_of_pos_left hlt hc)
  exact ⟨S, hS, h, h1.trans_le hinv, h2.trans_le (H' S h _ (.inl rfl)).1,
    h2.trans_le (H' S h _ (.inr rfl)).1⟩

/-- **No expansion.** The absolute gap of `K` has no positive lower bound on such a class. -/
theorem not_expander (F : Set (SingleFiber D)) (hF : ∀ N, ∃ S ∈ F, N ≤ S.card) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ F, 1 < S.card → δ ≤ 1 - absRate S := by
  rintro ⟨δ, hδ, H⟩
  obtain ⟨S, hS, h, h1, -⟩ := not_rapid F hF 0 δ⁻¹
  rw [pow_zero, mul_one] at h1
  exact absurd (inv_anti₀ hδ (H S hS h)) (not_le.2 h1)

end ReflectedFiber.OrderCorollaries
