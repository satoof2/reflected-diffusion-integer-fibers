import ReflectedFiber.Applications.TwoModes.Finite
import ReflectedFiber.Applications.TwoModes.Limit

/-!
# The two-mode asymptotics next to the midpoint

`paper/spectra.tex`, section "A prescribed start one site off center". For the half-lazy walk on
`0, …, n` started at `n / 2 + 1` and the accuracy `n ^ (-p)`, `p > 0`, the mixing time divided by
`n² log n` tends to `max ((p - 1) / β) (p / (4 β))` with `β = π² / 4`.

* `tendsto_mixTimeFrom_start`: the limit along all `n`. The amplitude of the first mode at
  `n / 2 + 1` has order `1 / n` for both parities.
* `tendsto_mixTimeFrom_even`: the statement of the text, along even `n`, in explicit form.
* `tendsto_mixTimeFrom_mid`: the coefficient `p / (4 β)` of the diffusion from the exact midpoint.
* `coefficient_four_thirds`, `lt_coefficient_iff`: the two terms cross at `p = 4 / 3`.
* `tendsto_ratio`, `tendsto_ratio_one_iff`: the ratio of the two times tends to
  `max (4 (p - 1) / p) 1`, which is one exactly for `p ≤ 4 / 3`.
-/

open Filter Set Topology ReflectedFiber.Test ReflectedFiber.Prescribed

namespace ReflectedFiber.Applications.TwoModes

open ReflectedFiber.Applications.Interval Body

noncomputable section

/-! ### The coefficient -/

/-- The coefficient of `n² log n` at the accuracy `n ^ (-p)`. -/
def coefficient (p : ℝ) : ℝ := max ((p - 1) / beta) (p / (4 * beta))

theorem le_iff (p : ℝ) : (p - 1) / beta ≤ p / (4 * beta) ↔ p ≤ 4 / 3 := by
  have hb := beta_pos
  rw [div_le_div_iff₀ hb (by positivity), show (p - 1) * (4 * beta) = 4 * (p - 1) * beta by ring,
    mul_le_mul_iff_left₀ hb]
  constructor <;> intro h <;> linarith

theorem coefficient_of_le {p : ℝ} (hp : p ≤ 4 / 3) : coefficient p = p / (4 * beta) :=
  max_eq_right ((le_iff p).2 hp)

theorem coefficient_of_ge {p : ℝ} (hp : 4 / 3 ≤ p) : coefficient p = (p - 1) / beta := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [coefficient_of_le le_rfl]
    have := beta_pos.ne'
    field_simp
    norm_num
  · exact max_eq_left (le_of_not_ge fun h => absurd ((le_iff p).1 h) (not_le.2 hp))

/-- At the crossover both terms equal `1 / (3 β) = 4 / (3 π²)`. -/
theorem coefficient_four_thirds : ((4 / 3 : ℝ) - 1) / beta = 4 / 3 / (4 * beta) ∧
    coefficient (4 / 3) = 1 / (3 * beta) ∧ coefficient (4 / 3) = 4 / (3 * Real.pi ^ 2) := by
  have hb := beta_pos.ne'
  have e : coefficient (4 / 3) = 1 / (3 * beta) := by
    rw [coefficient_of_le le_rfl]
    field_simp
  refine ⟨by field_simp; norm_num, e, ?_⟩
  rw [e, beta]
  have := Real.pi_pos.ne'
  field_simp

/-- The coefficient exceeds that of the exact midpoint exactly for `p > 4 / 3`. -/
theorem lt_coefficient_iff (p : ℝ) : p / (4 * beta) < coefficient p ↔ 4 / 3 < p := by
  rw [coefficient, lt_max_iff, or_iff_left (lt_irrefl _), ← not_le, le_iff, not_le]

/-! ### The walk -/

theorem eventually_small {p : ℝ} (hp : 0 < p) : ∀ᶠ k in atTop,
    5 ≤ k ∧ 0 < Real.log (segFamily.scale k) ∧ level p k < 1 :=
  (eventually_ge_atTop 5).and ((tendsto_log_scale.eventually_gt_atTop 0).and
    ((tendsto_level hp).eventually_lt_const one_pos))

/-- The first mode gives the coefficient `(p - 1) / β` from below. -/
theorem first_lower {p : ℝ} {k : ℕ} (hu : 0 < Real.log (segFamily.scale k)) :
    (p - 1 - Real.log 4 / Real.log (segFamily.scale k)) / rho k ≤
      (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
        ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k)) := by
  have h := le_mixTimeFrom_start k (level_pos p k)
  rw [log_level] at h
  have h9 : Real.log (2 * ((k : ℝ) + 2)) ≤ Real.log 4 + Real.log (segFamily.scale k) := by
    rw [← Real.log_mul four_ne_zero (segFamily.scale_cast_pos k).ne', scale_eq]
    exact Real.log_le_log (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])
  set u := Real.log (segFamily.scale k)
  rw [div_le_iff₀ (rho_pos k), ← div_div, div_mul_eq_mul_div, le_div_iff₀ hu, sub_mul,
    div_mul_cancel₀ _ hu.ne', mul_comm _ (rho k)]
  linarith

/-- The second mode gives the coefficient `p / (4 β)` from below. -/
theorem second_lower {p : ℝ} {k : ℕ} (hk : 5 ≤ k) (hu : 0 < Real.log (segFamily.scale k)) :
    (p - Real.log 4 / Real.log (segFamily.scale k)) / rhoTwo k ≤
      (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
        ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k)) := by
  have h := le_mixTimeFrom_start_second hk (level_pos p k)
  rw [log_level] at h
  have hL : 0 < (segFamily.scale k : ℝ) ^ 2 := pow_pos (segFamily.scale_cast_pos k) 2
  have hr : 0 < rhoTwo k := by
    rw [rhoTwo, neg_mul, ← mul_neg]
    exact mul_pos hL (neg_pos.2 (Real.log_neg (rate_two_pos (by omega)) (rate_two_lt_one k)))
  set u := Real.log (segFamily.scale k)
  set T : ℝ := (segFamily.mixTimeFrom k (start k) (level p k) : ℝ)
  have e : rhoTwo k * (T / (segFamily.scale k : ℝ) ^ 2) = -Real.log (rate k 2) * T := by
    have hs := (segFamily.scale_cast_pos k).ne'
    rw [rhoTwo]
    field_simp
  rw [div_le_iff₀ hr, ← div_div, div_mul_eq_mul_div, le_div_iff₀ hu, sub_mul,
    div_mul_cancel₀ _ hu.ne', mul_comm _ (rhoTwo k), e]
  linarith

/-- The matching upper bound. -/
theorem start_upper {p : ℝ} {k : ℕ} (hu : 0 < Real.log (segFamily.scale k))
    (h1 : level p k < 1) :
    (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
        ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k)) ≤
      (1 + 1 / (segFamily.scale k : ℝ)) ^ 2 *
          (coefficient p + 2 / beta / Real.log (segFamily.scale k)) +
        1 / ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k)) := by
  have h := mixTimeFrom_start_le k (level_pos p k) h1.le
  have hb := beta_pos
  have hs := segFamily.scale_cast_pos k
  have hN : (k : ℝ) + 2 = segFamily.scale k + 1 := by rw [scale_eq]; ring
  rw [log_level, hN] at h
  have hl : Real.log (segFamily.scale k) ≤ Real.log ((segFamily.scale k : ℝ) + 1) :=
    Real.log_le_log hs (by linarith)
  set u := Real.log (segFamily.scale k)
  set s : ℝ := (segFamily.scale k : ℝ)
  have hM : max (p * u - Real.log (s + 1)) (p * u / 4) ≤ beta * coefficient p * u := by
    refine max_le ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left (le_max_left ((p - 1) / beta) (p / (4 * beta))) hb.le
      rw [mul_div_cancel₀ _ hb.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hu.le
      rw [coefficient]
      linarith
    · have h2 := mul_le_mul_of_nonneg_left (le_max_right ((p - 1) / beta) (p / (4 * beta))) hb.le
      rw [show beta * (p / (4 * beta)) = p / 4 by field_simp] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 hu.le
      rw [coefficient]
      linarith
  have h4 : (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) ≤
      (s + 1) ^ 2 / beta * (beta * coefficient p * u + 2) + 1 :=
    h.trans (by gcongr)
  rw [div_le_iff₀ (by positivity)]
  refine h4.trans_eq ?_
  field_simp

/-- **The two-mode asymptotics**, along all `n = k + 1`. -/
theorem tendsto_mixTimeFrom_start {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k))) atTop
      (𝓝 (coefficient p)) := by
  have hb := beta_pos
  have hu := tendsto_log_scale
  have l1 : Tendsto (fun k => (p - 1 - Real.log 4 / Real.log (segFamily.scale k)) / rho k) atTop
      (𝓝 ((p - 1) / beta)) := by
    have h := ((tendsto_const_nhds (x := p - 1)).sub (hu.const_div_atTop (Real.log 4))).div
      tendsto_rho (show Real.pi ^ 2 / 4 ≠ 0 from hb.ne')
    rw [sub_zero] at h
    exact h
  have l2 : Tendsto (fun k => (p - Real.log 4 / Real.log (segFamily.scale k)) / rhoTwo k) atTop
      (𝓝 (p / (4 * beta))) := by
    have h := ((tendsto_const_nhds (x := p)).sub (hu.const_div_atTop (Real.log 4))).div
      tendsto_rhoTwo (by positivity)
    rw [sub_zero] at h
    rw [show 4 * beta = Real.pi ^ 2 by unfold beta; ring]
    exact h
  have l3 : Tendsto (fun k => (1 + 1 / (segFamily.scale k : ℝ)) ^ 2 *
        (coefficient p + 2 / beta / Real.log (segFamily.scale k)) +
        1 / ((segFamily.scale k : ℝ) ^ 2 * Real.log (segFamily.scale k))) atTop
      (𝓝 (coefficient p)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_scale.const_div_atTop 1)).pow 2
    have h2 := (tendsto_const_nhds (x := coefficient p)).add (hu.const_div_atTop (2 / beta))
    have h3 := (((tendsto_pow_atTop two_ne_zero).comp tendsto_scale).atTop_mul_atTop₀
      hu).const_div_atTop 1
    have h := (h1.mul h2).add h3
    simp only [add_zero, one_pow, one_mul] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (l1.max l2) l3 ?_ ?_
  · filter_upwards [eventually_small hp] with k ⟨hk, h2, _⟩
    exact max_le (first_lower h2) (second_lower hk h2)
  · filter_upwards [eventually_small hp] with k ⟨_, h2, h3⟩ using start_upper h2 h3

/-- **The statement of the text**: `n = 2 r + 2` is even, the start is `n / 2 + 1 = r + 2` and the
accuracy is `n ^ (-p)`. -/
theorem tendsto_mixTimeFrom_even {p : ℝ} (hp : 0 < p) :
    Tendsto (fun r : ℕ => (segFamily.mixTimeFrom (2 * r + 1)
        (st (2 * r + 1) (r + 2) (by omega)) (((2 * r + 2 : ℕ) : ℝ) ^ (-p)) : ℝ) /
      (((2 * r + 2 : ℕ) : ℝ) ^ 2 * Real.log ((2 * r + 2 : ℕ) : ℝ))) atTop
      (𝓝 (max ((p - 1) / (Real.pi ^ 2 / 4)) (p / (4 * (Real.pi ^ 2 / 4))))) := by
  have hsub : Tendsto (fun r : ℕ => 2 * r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2 * r + 1 by omega) tendsto_id
  refine ((tendsto_mixTimeFrom_start hp).comp hsub).congr fun r => ?_
  have e : start (2 * r + 1) = st (2 * r + 1) (r + 2) (by omega) := by
    unfold start
    congr 1
    omega
  rw [Function.comp_apply, e]
  rfl

/-! ### The diffusion from the exact midpoint -/

section Midpoint

variable {C : segLimit.V →L[ℝ] segLimit.V} {q : ℝ → segLimit.V → segLimit.V → ℝ}

/-- The second mode bounds the distance from the midpoint from below. -/
theorem le_tv_mid (hC : IsEffective segLimit segLabels C) (h : IsHeatKernel segLimit.body C q)
    {t : ℝ} (ht : 0 < t) :
    1 / 2 * Real.exp (-(Real.pi ^ 2 * t)) ≤ Body.tv segLimit.body q t mid := by
  have hclock : Tendsto (fun k => (segFamily.clock k t : ℝ) / (segFamily.scale k : ℝ) ^ 2)
      atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_scale)
  have h1 := (tendsto_rhoTwo.mul hclock).neg.rexp
  have h2 : Tendsto (fun k : ℕ => 1 - 2 * (Real.pi / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
    have h3 := (((tendsto_inv.const_mul Real.pi).pow 2).const_mul 2).const_sub 1
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_one_div] at h3
    exact h3
  have h4 := tendsto_tv h (Kernel.kernelLimit segLimit segLabels hC h) tendsto_start ht
  have h5 := le_of_tendsto_of_tendsto (h1.mul h2) (h4.const_mul 2) (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hr := rate_two_pos hk
    have hs := (segFamily.scale_cast_pos k).ne'
    have e : Real.exp (-(rhoTwo k * ((segFamily.clock k t : ℝ) / (segFamily.scale k : ℝ) ^ 2))) =
        rate k 2 ^ segFamily.clock k t := by
      conv_rhs => rw [← Real.exp_log hr, ← Real.exp_nat_mul]
      congr 1
      rw [rhoTwo]
      field_simp
    rw [e]
    exact (mul_le_mul_of_nonneg_left (le_abs_wave_two_start k) (pow_nonneg hr.le _)).trans
      ((le_max_right _ _).trans (two_modes_le_tv k _)))
  linarith

/-- The mixing time from the midpoint is `log (1 / ε) / π²` up to a constant. -/
theorem exists_mixTimeFrom_mid_bounds (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) : ∃ A, ∀ ε, 0 < ε → ε < 1 →
      0 < Body.mixTimeFrom segLimit.body q mid ε ∧
      Real.log (1 / ε) - Real.log 2 ≤ Real.pi ^ 2 * Body.mixTimeFrom segLimit.body q mid ε ∧
      Real.pi ^ 2 * Body.mixTimeFrom segLimit.body q mid ε ≤ Real.log (1 / ε) + A := by
  obtain ⟨A, -, hA⟩ := exists_mixTimeFrom_mid_le hC h
  refine ⟨A, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := mixTimeFrom_spec segLabels hC h tendsto_start ⟨h0, h1⟩
  exact ⟨h2, Precision.log_le_of_exp_le h0 ((le_tv_mid hC h h2).trans_eq h3), hA ε h0 h1⟩

/-- **The coefficient of the exact midpoint** is `p / (4 β)`, for every heat kernel of the limit
problem. The scaled time is divided by `log n`. -/
theorem tendsto_mixTimeFrom_mid_of (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => Body.mixTimeFrom segLimit.body q mid (level p k) /
      Real.log (segFamily.scale k)) atTop (𝓝 (p / (4 * beta))) := by
  obtain ⟨A, hA⟩ := exists_mixTimeFrom_mid_bounds hC h
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have l1 := ((tendsto_const_nhds (x := p)).sub
    (tendsto_log_scale.const_div_atTop (Real.log 2))).div_const (Real.pi ^ 2)
  have l2 := ((tendsto_const_nhds (x := p)).add
    (tendsto_log_scale.const_div_atTop A)).div_const (Real.pi ^ 2)
  rw [sub_zero] at l1
  rw [add_zero] at l2
  rw [show 4 * beta = Real.pi ^ 2 by unfold beta; ring]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [eventually_small hp] with k ⟨_, hu, h1⟩
    have h2 := (hA _ (level_pos p k) h1).2.1
    rw [log_level] at h2
    rw [div_le_div_iff₀ hpi hu, sub_mul, div_mul_cancel₀ _ hu.ne']
    linarith
  · filter_upwards [eventually_small hp] with k ⟨_, hu, h1⟩
    have h2 := (hA _ (level_pos p k) h1).2.2
    rw [log_level] at h2
    rw [div_le_div_iff₀ hu hpi, add_mul, div_mul_cancel₀ _ hu.ne']
    linarith

/-- The ratio of the two mixing times at the accuracy `n ^ (-p)`. -/
theorem tendsto_ratio_of (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body q mid (level p k))) atTop
      (𝓝 (max (4 * (p - 1) / p) 1)) := by
  obtain ⟨A, hA⟩ := exists_mixTimeFrom_mid_bounds hC h
  have hb := beta_pos
  have h1 := (tendsto_mixTimeFrom_start hp).div (tendsto_mixTimeFrom_mid_of hC h hp)
    (by positivity)
  have e : coefficient p / (p / (4 * beta)) = max (4 * (p - 1) / p) 1 := by
    rw [coefficient, ← max_div_div_right (show 0 ≤ p / (4 * beta) by positivity),
      div_self (by positivity)]
    congr 1
    field_simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_small hp] with k ⟨_, hu, h2⟩
  have h3 := (hA _ (level_pos p k) h2).1.ne'
  have hs := (segFamily.scale_cast_pos k).ne'
  have hu' := hu.ne'
  simp only [Pi.div_apply]
  field_simp

end Midpoint

/-- The effective matrix and a heat kernel exist, so the results above are not vacuous. -/
theorem exists_data : ∃ C q, IsEffective segLimit segLabels C ∧ IsHeatKernel segLimit.body C q := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA segLimit segLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel segLimit.isCompact_body
    (Profile.convex_body segLimit) (Columns.interior_nonempty segLimit) hC.toIsPosDef
  exact ⟨C, q, hC, hq⟩

/-- **The coefficient of the exact midpoint**, for the explicit cosine series `Interval.heat`. -/
theorem tendsto_mixTimeFrom_mid {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => Body.mixTimeFrom segLimit.body heat mid (level p k) /
      Real.log (segFamily.scale k)) atTop (𝓝 (p / (4 * beta))) := by
  obtain ⟨C, q, hC, hq⟩ := exists_data
  simpa only [mixTimeFrom_eq_heat hC hq mid_mem] using tendsto_mixTimeFrom_mid_of hC hq hp

/-- The ratio of the walk next to the midpoint and the diffusion from the midpoint. -/
theorem tendsto_ratio {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body heat mid (level p k))) atTop
      (𝓝 (max (4 * (p - 1) / p) 1)) := by
  obtain ⟨C, q, hC, hq⟩ := exists_data
  simpa only [mixTimeFrom_eq_heat hC hq mid_mem] using tendsto_ratio_of hC hq hp

/-- **The crossover.** The ratio tends to one exactly for `p ≤ 4 / 3`, the value `4 / 3`
included. -/
theorem tendsto_ratio_one_iff {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body heat mid (level p k))) atTop
      (𝓝 1) ↔ p ≤ 4 / 3 := by
  have e : max (4 * (p - 1) / p) 1 = 1 ↔ p ≤ 4 / 3 := by
    rw [max_eq_right_iff, div_le_one hp]
    constructor <;> intro h <;> linarith
  rw [← e]
  exact ⟨fun h => tendsto_nhds_unique (tendsto_ratio hp) h, fun h => h ▸ tendsto_ratio hp⟩

end

end ReflectedFiber.Applications.TwoModes
