import ReflectedFiber.Applications.SquareMixing

/-!
# The limit `k → ∞` of the values at fixed `k`

At fixed `k` the thresholds of the walk on the scale `n²` are `(k-1)²` times those of the heat flow
of `Δ`, and the distances at `⌊c k n²⌋` steps converge to those of the flow at time `c k / (k-1)²`.
This file lets `k → ∞` in these limits, using `th:square` only.
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Filter Set Topology
open SquareReflection (HeatKernel NeumannSpec hit)
open SquareMixing (MixStart Fσ)

variable {K : (k : ℕ) → HeatKernel k}

private theorem tendsto_sub_div (a b : ℝ) :
    Tendsto (fun k : ℕ => (a * (k : ℝ) - b) / k) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).sub
    ((tendsto_const_nhds (x := b)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- `(a k - b)² / k` times the threshold tends to `a² / 2`. -/
theorem outer_time (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (σ : MixStart) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    Tendsto (fun k : ℕ => (a * (k : ℝ) - b) ^ 2 * hit (Fσ K σ k) α / k) atTop
      (𝓝 (a ^ 2 / 2)) := by
  have h := ((tendsto_sub_div a b).pow 2).mul ((SquareMixing.main hK σ).2 α hα)
  rw [mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- The step profile survives the change of time from `c / k` to `c k / (k-1)²`. -/
theorem outer_tv (hK : ∀ k ≥ 2, NeumannSpec k 1 (K k)) (σ : MixStart) {c : ℝ} (hc : 0 < c)
    (hne : c ≠ 1 / 2) :
    Tendsto (fun k : ℕ => Fσ K σ k (c * k / ((k : ℝ) - 1) ^ 2)) atTop
      (𝓝 (if c < 1 / 2 then 1 else 0)) := by
  have hbound : ∀ k ≥ 2, ∀ t, Fσ K σ k t ∈ Icc (0 : ℝ) 1 := fun k hk t =>
    ⟨(SquareBridge.tv_nonneg _ _).trans (SquareMixing.Fσ_bounds (by omega) (hK k hk) σ t).1,
      (SquareMixing.Fσ_bounds (by omega) (hK k hk) σ t).2.trans
        (SquareMixing.worstTV_le_one (by omega) (hK k hk) t)⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_left h]
    -- a slightly later time is still below the critical constant
    obtain ⟨c', h1, h2⟩ := exists_between h
    have hl := SquareMixing.Fσ_tendsto hK σ c' (hc.trans h1) h2.ne
    rw [ite_eq_left h2] at hl
    have hr : Tendsto (fun k : ℕ => c' * (((1 : ℝ) * k - 1) / k) ^ 2) atTop (𝓝 c') := by
      simpa using ((tendsto_sub_div 1 1).pow 2).const_mul c'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [hr.eventually_const_lt h1, eventually_ge_atTop 2] with k h3 hk
      have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      refine SquareMixing.Fσ_antitone hK σ k hk (mem_Ici.2 (by positivity))
        (mem_Ici.2 (by have := hc.trans h1; positivity)) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [one_mul, div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at h3
      nlinarith
    · filter_upwards [eventually_ge_atTop 2] with k hk using (hbound k hk _).2
  · rw [ite_eq_right h.not_gt]
    have hl := SquareMixing.Fσ_tendsto hK σ c hc hne
    rw [ite_eq_right h.not_gt] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with k hk using (hbound k hk _).1
    · filter_upwards [eventually_ge_atTop 2] with k hk
      have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hk2 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      refine SquareMixing.Fσ_antitone hK σ k hk (mem_Ici.2 (by positivity))
        (mem_Ici.2 (by positivity)) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((k : ℝ) - 1) ^ 2 ≤ k * k := by nlinarith
      nlinarith

end ReflectedFiber.OrderOfLimits
