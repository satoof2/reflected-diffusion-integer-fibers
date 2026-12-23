module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Inverting two-sided exponential bounds

The real-variable part of the section "No lower cutoff on the accuracy" of `paper/spectra.tex`.
Nothing here refers to walks or diffusions.

* `tendsto_rate_of`: `-L² log (1 - λ / L²)` has the same positive limit as `λ`.
* `hit_nat`, `hit_real`: if `d` lies between `exp (-r t) / 2` and `A exp (-r t)`, its first time
  below `ε` is `log (1 / ε) / r` up to an error that does not depend on `ε`.
* `ratio_uniform`: two hitting times with such expansions and asymptotically equal rates have ratio
  close to one, uniformly down to accuracy zero.
* `tendsto_vanishing`: the leading term when the accuracy tends to zero at any speed.
-/

@[expose] public section

open Filter Set Topology

namespace ReflectedFiber.Precision

/-! ### The logarithmic rate -/

theorem neg_log_one_sub_bounds {x : ℝ} (h1 : x < 1) :
    x ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ x / (1 - x) := by
  have h : 0 < 1 - x := sub_pos.2 h1
  have a := Real.log_le_sub_one_of_pos h
  have b := Real.one_sub_inv_le_log_of_pos h
  have c : x / (1 - x) = (1 - x)⁻¹ - 1 := by
    have := mul_inv_cancel₀ h.ne'
    rw [div_eq_mul_inv]
    linarith
  exact ⟨by linarith, by rw [c]; linarith⟩

/-- The exact exponential rate converges. The rate is not replaced by `λ`, since times are
unbounded. -/
theorem tendsto_rate_of {L lam : ℕ → ℝ} {β : ℝ} (hL0 : ∀ k, 0 < L k) (hL : Tendsto L atTop atTop)
    (hlam : Tendsto lam atTop (𝓝 β)) :
    Tendsto (fun k => -(L k) ^ 2 * Real.log (1 - lam k / L k ^ 2)) atTop (𝓝 β) := by
  have hL2 : Tendsto (fun k => L k ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hL
  have hx : Tendsto (fun k => lam k / L k ^ 2) atTop (𝓝 0) := hlam.div_atTop hL2
  have hup : Tendsto (fun k => lam k / (1 - lam k / L k ^ 2)) atTop (𝓝 β) := by
    have := hlam.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hx) (by norm_num)
    rw [sub_zero, div_one] at this
    exact this
  have hev := hx.eventually_lt_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlam hup ?_ ?_
  · filter_upwards [hev] with k hk
    have hp : 0 < L k ^ 2 := pow_pos (hL0 k) 2
    have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_bounds hk).1 hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at h
    linarith
  · filter_upwards [hev] with k hk
    have hp : 0 < L k ^ 2 := pow_pos (hL0 k) 2
    have h := mul_le_mul_of_nonneg_left (neg_log_one_sub_bounds hk).2 hp.le
    rw [← mul_div_assoc, mul_div_cancel₀ _ hp.ne'] at h
    linarith

/-! ### First crossing -/

theorem log_le_of_exp_le {s ε : ℝ} (hε : 0 < ε) (h : 1 / 2 * Real.exp (-s) ≤ ε) :
    Real.log (1 / ε) - Real.log 2 ≤ s := by
  have h1 : -s ≤ Real.log (2 * ε) := (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  rw [Real.log_mul two_ne_zero hε.ne'] at h1
  rw [one_div, Real.log_inv]
  linarith

theorem exp_le_of_log_le {s A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (h : Real.log (1 / ε) + Real.log A ≤ s) : A * Real.exp (-s) ≤ ε := by
  have h1 : Real.exp (-s) ≤ ε / A := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_div hε.ne' hA.ne']
    rw [one_div, Real.log_inv] at h
    linarith
  rw [le_div_iff₀ hA] at h1
  linarith

theorem log_one_div_nonneg {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) :=
  Real.log_nonneg ((one_le_div hε).2 h1)

/-- **First crossing in integer time.** The rounding costs one step, that is `r`. -/
theorem hit_nat {d : ℕ → ℝ} {r A ε : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlo : ∀ m : ℕ, 1 / 2 * Real.exp (-(r * m)) ≤ d m)
    (hup : ∀ m : ℕ, d m ≤ A * Real.exp (-(r * m))) :
    Real.log (1 / ε) - Real.log 2 ≤ r * (sInf {m | d m ≤ ε} : ℕ) ∧
      r * (sInf {m | d m ≤ ε} : ℕ) ≤ Real.log (1 / ε) + Real.log A + r := by
  have hu : 0 ≤ Real.log (1 / ε) + Real.log A :=
    add_nonneg (log_one_div_nonneg hε hε1) (Real.log_nonneg hA)
  set N := ⌈(Real.log (1 / ε) + Real.log A) / r⌉₊ with hN
  have h1 : Real.log (1 / ε) + Real.log A ≤ r * N := by
    have := Nat.le_ceil ((Real.log (1 / ε) + Real.log A) / r)
    rw [div_le_iff₀ hr] at this
    linarith
  have h2 : r * N ≤ Real.log (1 / ε) + Real.log A + r := by
    have := (Nat.ceil_lt_add_one (div_nonneg hu hr.le)).le
    rw [← sub_le_iff_le_add, le_div_iff₀ hr] at this
    linarith
  have hmem : N ∈ {m | d m ≤ ε} :=
    (hup N).trans (exp_le_of_log_le (one_pos.trans_le hA) hε h1)
  refine ⟨log_le_of_exp_le hε ((hlo _).trans (Nat.sInf_mem ⟨N, hmem⟩)), le_trans ?_ h2⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sInf_le hmem)) hr.le

/-- **First crossing in continuous time.** Only positive times are considered. -/
theorem hit_real {d : ℝ → ℝ} {r A ε : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε < 1)
    (hlo : ∀ t > 0, 1 / 2 * Real.exp (-(r * t)) ≤ d t)
    (hup : ∀ t > 0, d t ≤ A * Real.exp (-(r * t))) :
    Real.log (1 / ε) - Real.log 2 ≤ r * sInf {t | 0 < t ∧ d t ≤ ε} ∧
      r * sInf {t | 0 < t ∧ d t ≤ ε} ≤ Real.log (1 / ε) + Real.log A := by
  have hu : 0 < Real.log (1 / ε) + Real.log A :=
    add_pos_of_pos_of_nonneg (Real.log_pos ((one_lt_div hε).2 hε1)) (Real.log_nonneg hA)
  set t := (Real.log (1 / ε) + Real.log A) / r with ht
  have ht0 : 0 < t := div_pos hu hr
  have hrt : r * t = Real.log (1 / ε) + Real.log A := mul_div_cancel₀ _ hr.ne'
  have hmem : t ∈ {t | 0 < t ∧ d t ≤ ε} :=
    ⟨ht0, (hup t ht0).trans (exp_le_of_log_le (one_pos.trans_le hA) hε hrt.ge)⟩
  constructor
  · have : (Real.log (1 / ε) - Real.log 2) / r ≤ sInf {t | 0 < t ∧ d t ≤ ε} := by
      refine le_csInf ⟨t, hmem⟩ fun s hs => ?_
      rw [div_le_iff₀ hr, mul_comm]
      exact log_le_of_exp_le hε ((hlo s hs.1).trans hs.2)
    rw [div_le_iff₀ hr] at this
    linarith
  · rw [← hrt]
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun s hs => hs.1.le⟩ hmem) hr.le

/-! ### Ratios of hitting times -/

/-- Two quantities within `B` of a large `u` have ratio close to one, also after multiplication by
a factor `κ` close to one. -/
theorem ratio_close {κ a b u B η : ℝ} (hη : 0 < η) (hB : 0 ≤ B) (hu : 3 * B + 1 + 8 * B / η ≤ u)
    (ha : |a - u| ≤ B) (hb : |b - u| ≤ B) (hκ : |κ - 1| ≤ η / 4) : |κ * a / b - 1| < η := by
  have h0 : 0 ≤ 8 * B / η := by positivity
  have h1 : 0 < u - B := by linarith
  have h2 : 2 * B ≤ η / 4 * (u - B) := by
    have : 8 * B / η ≤ u - B := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  have hb0 : u - B ≤ b := by linarith [(abs_le.1 hb).1]
  have hbpos : 0 < b := h1.trans_le hb0
  have ha0 : |a| ≤ 2 * (u - B) := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith
  have e : κ * a / b - 1 = ((κ - 1) * a + (a - b)) / b := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hbpos, div_lt_iff₀ hbpos]
  have h3 : |(κ - 1) * a| ≤ η / 4 * (2 * (u - B)) := by
    rw [abs_mul]
    exact mul_le_mul hκ ha0 (abs_nonneg _) (by positivity)
  have h4 : |a - b| ≤ 2 * B := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith
  calc |(κ - 1) * a + (a - b)| ≤ |(κ - 1) * a| + |a - b| := abs_add_le _ _
    _ ≤ η / 4 * (2 * (u - B)) + η / 4 * (u - B) := by linarith
    _ = 3 / 4 * η * (u - B) := by ring
    _ < η * (u - B) := by nlinarith [mul_pos hη h1]
    _ ≤ η * b := mul_le_mul_of_nonneg_left hb0 hη.le

/-- **Uniformity down to accuracy zero.** The threshold `δ` between the two regimes is chosen before
the index `k`. -/
theorem ratio_uniform {T : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {ρ : ℕ → ℝ} {β B ε₀ : ℝ} (hβ : 0 < β)
    (hρ : Tendsto ρ atTop (𝓝 β)) (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    (hτ : ∀ ε, 0 < ε → ε < 1 → |β * τ ε - Real.log (1 / ε)| ≤ B)
    (hT : ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε < 1 → |ρ k * T k ε - Real.log (1 / ε)| ≤ B)
    (hfix : ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ η > 0, ∀ᶠ k in atTop, ∀ ε, δ ≤ ε → ε ≤ ε₀ →
      |T k ε / τ ε - 1| < η) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε ≤ ε₀ → |T k ε / τ ε - 1| < η := by
  intro η hη
  have hB : 0 ≤ B := (abs_nonneg _).trans (hτ ε₀ hε₀ hε₁)
  set U := 3 * B + 1 + 8 * B / η with hU
  have hδ : 0 < min (Real.exp (-U)) ε₀ := lt_min (Real.exp_pos _) hε₀
  have hκ : Tendsto (fun k => β / ρ k) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := β)).div hρ hβ.ne'
    rw [div_self hβ.ne'] at this
    exact this
  have hκ' := Metric.tendsto_nhds.1 hκ (η / 4) (by positivity)
  filter_upwards [hT, hfix _ hδ (min_le_right _ _) η hη, hκ', hρ.eventually_const_lt hβ]
    with k h1 h2 h3 h4 ε he0 he1
  rcases le_or_gt (min (Real.exp (-U)) ε₀) ε with hc | hc
  · exact h2 ε hc he1
  have he : ε < Real.exp (-U) := by
    rcases lt_min_iff.1 (hc.trans_le le_rfl) with ⟨h, -⟩
    exact h
  have hu : U ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log he0 he
    rw [Real.log_exp] at this
    linarith
  have hlt := he1.trans_lt hε₁
  rw [Real.dist_eq] at h3
  have h := ratio_close hη hB hu (h1 ε he0 hlt) (hτ ε he0 hlt) h3.le
  have e : β / ρ k * (ρ k * T k ε) / (β * τ ε) = T k ε / τ ε := by
    rw [← mul_assoc, div_mul_cancel₀ _ h4.ne', mul_div_mul_left _ _ hβ.ne']
  rwa [e] at h

/-- **Leading term at vanishing accuracy.** Only `u → ∞` is used, not its speed. -/
theorem tendsto_vanishing {a u ρ : ℕ → ℝ} {β B : ℝ} (hβ : 0 < β) (hρ : Tendsto ρ atTop (𝓝 β))
    (hu : Tendsto u atTop atTop) (h : ∀ᶠ k in atTop, |ρ k * a k - u k| ≤ B) :
    Tendsto (fun k => β * a k / u k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => (ρ k * a k - u k) / u k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := B)).div_atTop hu)
    filter_upwards [h, hu.eventually_gt_atTop 0] with k h2 h3
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h3]
    exact div_le_div_of_nonneg_right h2 h3.le
  have h2 : Tendsto (fun k => β / ρ k * (1 + (ρ k * a k - u k) / u k)) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := β)).div hρ hβ.ne').mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add h1)
    simpa [div_self hβ.ne'] using this
  refine h2.congr' ?_
  filter_upwards [hρ.eventually_const_lt hβ, hu.eventually_gt_atTop 0] with k h3 h4
  field_simp
  ring

end ReflectedFiber.Precision
