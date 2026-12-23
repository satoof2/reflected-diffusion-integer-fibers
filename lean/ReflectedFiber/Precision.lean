module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Precision.Scalar
public import ReflectedFiber.Precision.Discrete
public import ReflectedFiber.Precision.Continuous
import ReflectedFiber.Profile
import ReflectedFiber.Columns

/-!
# Theorem B at arbitrarily small accuracy

This file combines the exponential bounds of the walk (`Precision.Discrete`) and of the diffusion
(`Precision.Continuous`) with the inversion lemmas of `Precision.Scalar`.

* `logMixing`: `Contract.LogMixing`, the expansion `ρ T = log (1 / ε) + O(1)` uniformly in `ε`.
* `precisionLimit_of`: `LogMixing` and `Contract.FixedPrecision` give `PrecisionLimit`.
* `precisionLimit`, `precisionLimit_of_contracts`: the second part of Theorem B.
* `relaxationLimit`, `vanishingPrecision`: the two consequences in Chapter 6.

For `precisionLimit`, `Main.theoremB` supplies the following arguments for each heat kernel:

* `Body.IsHeatKernel` and `Contract.KernelProperties` for `q`,
* `KernelLimit S q`,
* `Body.IsSpectrum` and the convergence of the first positive eigenvalue, which is
  `EigenvalueLimit β` at the index `1`.
-/

public section

open Filter Set Topology

namespace ReflectedFiber.Precision

open Body Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-! ### The walk -/

theorem tendsto_rate {β₁ : ℝ} (he : Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 β₁)) :
    Tendsto (rate F) atTop (𝓝 β₁) :=
  tendsto_rate_of F.scale_cast_pos (tendsto_natCast_atTop_atTop.comp F.tendsto_scale) he

/-- The expansion of the discrete mixing time. The constant does not depend on `k` or `ε`. -/
theorem discrete_log_error {β₁ B : ℝ} (hβ : 0 < β₁)
    (he : Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 β₁))
    (hB : ∀ᶠ k in atTop, ∀ z w, F.density k (F.scale k ^ 2) z w ≤ B) :
    ∃ C', ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε < 1 →
      |rate F k * F.mixTime k ε / (F.scale k : ℝ) ^ 2 - Real.log (1 / ε)| ≤ C' := by
  have hx : Tendsto (fun k => F.eigenvalue k 1 / (F.scale k : ℝ) ^ 2) atTop (𝓝 0) :=
    he.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp F.tendsto_scale))
  set A := max 1 ((B + 1) / 2) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨Real.log 2 + Real.log A + 2 * (β₁ + 1), ?_⟩
  filter_upwards [hB, he.eventually_const_lt hβ, hx.eventually_lt_const one_pos,
    (tendsto_rate he).eventually_lt_const (lt_add_one β₁)] with k h1 h2 h3 h4 ε h5 h6
  have hcard := one_lt_card h2.ne'
  have h0 : 0 < theta F k := sub_pos.2 h3
  have hr := rate_pos h0 (gap hcard).2.1
  have hL1 : (1 : ℝ) ≤ (F.scale k : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (F.scale_pos k).ne')
  have hL : 0 < (F.scale k : ℝ) ^ 2 := one_pos.trans_le hL1
  have hrL : rate F k / (F.scale k : ℝ) ^ 2 ≤ rate F k := div_le_self hr.le hL1
  obtain ⟨h7, h8⟩ := hit_nat (d := F.worstTV k) (div_pos hr hL)
    (one_le_mul_of_one_le_of_one_le hA1 (Real.one_le_exp hr.le)) h5 h6.le
    (fun m => (worst_bounds hcard h0 h1 m).1) (fun m => (worst_bounds hcard h0 h1 m).2)
  rw [Real.log_mul (one_pos.trans_le hA1).ne' (Real.exp_pos _).ne', Real.log_exp] at h8
  have e : rate F k * F.mixTime k ε / (F.scale k : ℝ) ^ 2 =
      rate F k / (F.scale k : ℝ) ^ 2 * (sInf {m | F.worstTV k m ≤ ε} : ℕ) :=
    mul_div_right_comm _ _ _
  have h9 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h10 : 0 ≤ Real.log A := Real.log_nonneg hA1
  rw [e, abs_le]
  constructor <;> linarith

variable {S : ScalingLimit F} {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} {β : ℕ → ℝ}
  {u : ℕ → S.V → ℝ}

/-- Uniform kernel convergence bounds the density after `L²` steps. -/
theorem density_bound (h : IsHeatKernel S.body C q) (hk : KernelLimit S q) :
    ∃ B, ∀ᶠ k in atTop, ∀ z w, F.density k (F.scale k ^ 2) z w ≤ B := by
  have hK := S.isCompact_body
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (Profile.continuousOn_kernel h one_pos)
  refine ⟨B + 1, ?_⟩
  filter_upwards [hk 1 one_pos 1 one_pos] with k h1 z w
  have h2 := h1 1 le_rfl z w
  have e : F.clock k 1 = F.scale k ^ 2 := by
    rw [FiberFamily.clock, one_mul, ← Nat.cast_pow, Nat.floor_natCast]
  rw [e] at h2
  have h3 := (abs_le.1 (hB (S.pos k z, S.pos k w) ⟨S.pos_mem_body k z, S.pos_mem_body k w⟩)).2
  linarith [(abs_lt.1 h2).2]

/-! ### The diffusion -/

/-- The expansion of the mixing time of the limit. -/
theorem body_log_error (hC : IsPosDef C) (h : IsHeatKernel S.body C q)
    (hp : KernelProperties S.body q) (hs : IsSpectrum S.body C β u) :
    ∃ C', ∀ ε, 0 < ε → ε < 1 →
      |β 1 * Body.mixTime S.body q ε - Real.log (1 / ε)| ≤ C' := by
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨A, hA, hb⟩ := worst_bounds_body S.isCompact_body hc hi hC h hp hs
  refine ⟨Real.log 2 + Real.log A, fun ε h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hit_real (beta_one_pos S.isCompact_body hc hi hC h hp hs) hA h1 h2
    (fun t ht => (hb t ht).1) (fun t ht => (hb t ht).2)
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h6 : 0 ≤ Real.log A := Real.log_nonneg hA
  change Real.log (1 / ε) - Real.log 2 ≤ β 1 * Body.mixTime S.body q ε at h3
  change β 1 * Body.mixTime S.body q ε ≤ Real.log (1 / ε) + Real.log A at h4
  rw [abs_le]
  constructor <;> linarith

/-! ### Both expansions -/

/-- **Logarithmic expansion of both mixing times**, uniform in the accuracy. -/
theorem logMixing (hC : IsPosDef C) (h : IsHeatKernel S.body C q)
    (hp : KernelProperties S.body q) (hk : KernelLimit S q) (hs : IsSpectrum S.body C β u)
    (he : Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 (β 1))) : LogMixing S q (β 1) := by
  have hβ := beta_one_pos S.isCompact_body (Profile.convex_body S) (Columns.interior_nonempty S)
    hC h hp hs
  obtain ⟨B, hB⟩ := density_bound h hk
  obtain ⟨C₁, h1⟩ := body_log_error hC h hp hs
  obtain ⟨C₂, h2⟩ := discrete_log_error hβ he hB
  refine ⟨hβ, tendsto_rate he, max C₁ C₂, fun ε h3 h4 => (h1 ε h3 h4).trans (le_max_left _ _), ?_⟩
  filter_upwards [h2] with k hk ε h3 h4 using (hk ε h3 h4).trans (le_max_right _ _)

/-- **No lower cutoff on the accuracy.** Convergence on compact accuracy intervals and the
logarithmic expansions imply uniform relative convergence for `0 < ε ≤ ε₀`. -/
theorem precisionLimit_of {β₁ : ℝ} (hl : LogMixing S q β₁) (hf : FixedPrecision S q) :
    PrecisionLimit S q := by
  obtain ⟨hβ, hρ, B, h1, h2⟩ := hl
  intro ε₀ h3 h4 δ hδ
  have e (k : ℕ) (ε : ℝ) : (F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * Body.mixTime S.body q ε) =
      (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2 / Body.mixTime S.body q ε :=
    (div_div _ _ _).symm
  have h := ratio_uniform (T := fun k ε => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) hβ hρ h3 h4 h1
    (h2.mono fun k hk ε h5 h6 => by rw [← mul_div_assoc]; exact hk ε h5 h6)
    (fun δ' h5 h6 η hη => (hf δ' ε₀ h5 h6 h4 η hη).mono fun k hk ε h7 h8 => by
      rw [← e]; exact hk ε h7 h8) δ hδ
  filter_upwards [h] with k hk ε h5 h6
  rw [e]
  exact hk ε h5 h6

/-- **Theorem B, second part**, from the results of Neumann, Kernel and Spectrum. -/
theorem precisionLimit (hC : IsPosDef C) (h : IsHeatKernel S.body C q)
    (hp : KernelProperties S.body q) (hk : KernelLimit S q) (hs : IsSpectrum S.body C β u)
    (he : Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 (β 1))) : PrecisionLimit S q :=
  precisionLimit_of (logMixing hC h hp hk hs he) (Profile.fixedPrecision h hp hk)

/-- The mixing time of the limit does not depend on the values that `IsHeatKernel` leaves free. -/
theorem mixTime_congr (hC : IsPosDef C) {q' : ℝ → S.V → S.V → ℝ} (h : IsHeatKernel S.body C q)
    (h' : IsHeatKernel S.body C q') (ε : ℝ) :
    Body.mixTime S.body q ε = Body.mixTime S.body q' ε := by
  have hK := S.isCompact_body
  have e : ∀ t > 0, Body.worstTV S.body q t = Body.worstTV S.body q' t := fun t ht => by
    refine iSup_congr fun x => congrArg (1 / 2 * ·) (MeasureTheory.integral_congr_ae ?_)
    filter_upwards [ae_mem_vol hK] with y hy
    rw [h.eq hK (Profile.convex_body S) (Columns.interior_nonempty S) hC h' ht x.2 hy]
  refine congrArg sInf (Set.ext fun t => and_congr_right fun ht => ?_)
  rw [e t ht]

/-- The same in terms of the propositions of `Contracts`, for every heat kernel as Theorem B
requires. The arguments are the conclusions of Neumann, Kernel and Spectrum. -/
theorem precisionLimit_of_contracts (hC : IsPosDef C) (h10 : NeumannTheory S.body C)
    (h14 : ∀ q, IsHeatKernel S.body C q → KernelLimit S q) (h15 : SpectralLimit S C) :
    ∀ q, IsHeatKernel S.body C q → PrecisionLimit S q := by
  intro q hq
  obtain ⟨-, -, -, -, q', hq', hp'⟩ := h10 (Profile.nontrivial_V S) S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S) hC
  obtain ⟨⟨β, u, hs⟩, h15⟩ := h15
  have h := precisionLimit hC hq' hp' (h14 q' hq') hs ((h15 β u hs).2.1 1).2
  intro ε₀ h1 h2 δ hδ
  simpa only [mixTime_congr hC hq hq'] using h ε₀ h1 h2 δ hδ

/-! ### Consequences -/

/-- `t_rel ~ L² / β₁`. -/
theorem relaxationLimit {β₁ : ℝ} (hβ : 0 < β₁)
    (he : Tendsto (fun k => F.eigenvalue k 1) atTop (𝓝 β₁)) : RelaxationLimit (F := F) β₁ := by
  refine ⟨hβ, ?_⟩
  have h1 := (tendsto_const_nhds (x := β₁)).div he hβ.ne'
  rw [div_self hβ.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [he.eventually_const_lt hβ] with k hk
  have hL : (F.scale k : ℝ) ≠ 0 := (F.scale_cast_pos k).ne'
  simp only [relaxTime, Pi.div_apply]
  field_simp

/-- `T_L(ε_L) ~ (L² / β₁) log (1 / ε_L)` when `ε_L → 0` at any speed. -/
theorem vanishingPrecision {β₁ : ℝ} (hl : LogMixing S q β₁) : VanishingPrecision (F := F) β₁ := by
  obtain ⟨hβ, hρ, B, -, h2⟩ := hl
  refine ⟨hβ, fun ε h0 hε => ?_⟩
  have hu : Tendsto (fun k => Real.log (1 / ε k)) atTop atTop := by
    have h3 : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hε, .of_forall h0⟩
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp h3.inv_tendsto_nhdsGT_zero
  have h := tendsto_vanishing (a := fun k => (F.mixTime k (ε k) : ℝ) / (F.scale k : ℝ) ^ 2) hβ hρ hu
    (B := B) (by
      filter_upwards [h2, hε.eventually_lt_const one_pos] with k h3 h4
      rw [← mul_div_assoc]
      exact h3 _ (h0 k) h4)
  refine h.congr fun k => ?_
  have hL : (F.scale k : ℝ) ≠ 0 := (F.scale_cast_pos k).ne'
  field_simp

end ReflectedFiber.Precision
