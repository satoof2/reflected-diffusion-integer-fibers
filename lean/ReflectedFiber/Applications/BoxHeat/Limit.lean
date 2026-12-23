import ReflectedFiber.Applications.BoxHeat.Modes
import ReflectedFiber.Applications.BoxHeat.Body
import ReflectedFiber.Applications.UniformTV
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits of the eigenvalues and eigenfunctions of a box

The discrete multipliers are not products: only one coordinate is attempted at each step, so
`rate` is an average over the coordinates. At the time `⌊L² t⌋` the exponential turns this average
into a product. `Kernel` uses these limits to identify the heat kernel.

* `tendsto_multiplier`: the limit of `rate ^ clock` at a fixed frequency.
* `tendsto_multiplier_collapsed`: every nonconstant mode of a collapsed coordinate disappears.
* `multiplier_bound`: a summable bound, uniform in the scale.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter MeasureTheory Set Topology
open scoped Real

variable {d : ℕ}

/-! ### Sums over products -/

theorem pi_count (d : ℕ) :
    Measure.pi (fun _ : Fin d => (Measure.count : Measure ℕ)) = Measure.count :=
  Measure.ext_of_singleton fun a => by simp [Measure.pi_singleton]

theorem integral_count_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → ℝ} (hf : Integrable f Measure.count) :
    ∫ a, f a ∂Measure.count = ∑' a, f a := by
  rw [integral_countable hf]
  simp [measureReal_def]

theorem summable_prod {f : Fin d → ℕ → ℝ} (hf : ∀ i, Summable (f i)) :
    Summable fun m : Fin d → ℕ => ∏ i, f i (m i) := by
  have h := Integrable.fintype_prod_dep (μ := fun _ : Fin d => (Measure.count : Measure ℕ))
    fun i => integrable_count_iff.2 (hf i).norm
  rw [pi_count] at h
  exact (integrable_count_iff.1 h).of_norm

theorem tsum_prod_eq {f : Fin d → ℕ → ℝ} (hf : ∀ i, Summable (f i)) :
    ∑' m : Fin d → ℕ, ∏ i, f i (m i) = ∏ i, ∑' m, f i m := by
  have h := Integrable.fintype_prod_dep (μ := fun _ : Fin d => (Measure.count : Measure ℕ))
    fun i => integrable_count_iff.2 (hf i).norm
  have h1 := integral_fintype_prod_eq_prod f (μ := fun _ : Fin d => (Measure.count : Measure ℕ))
  rw [pi_count] at h h1
  rw [integral_count_eq h] at h1
  rw [h1]
  exact Finset.prod_congr rfl fun i _ => integral_count_eq (integrable_count_iff.2 (hf i).norm)

/-! ### The spectral gap of one coordinate -/

theorem gap_eq_sin (N m : ℕ) : gap N m = Real.sin (m * π / 2 * (1 / (N + 1))) ^ 2 := by
  rw [gap, show (m : ℝ) * π / (N + 1) = 2 * (m * π / 2 * (1 / (N + 1))) by ring,
    Real.cos_two_mul, Real.cos_sq']
  ring

theorem gap_nonneg (N m : ℕ) : 0 ≤ gap N m := by rw [gap_eq_sin]; positivity

theorem gap_le_one (N m : ℕ) : gap N m ≤ 1 := by
  rw [gap]; linarith [Real.neg_one_le_cos (m * π / (N + 1))]

theorem le_gap {N m : ℕ} (h : m ≤ N) : ((m : ℝ) / (N + 1)) ^ 2 ≤ gap N m := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hs := Real.le_sin_mul (x := (m : ℝ) / (N + 1)) (by positivity)
    ((div_le_one hN).2 (by exact_mod_cast h.trans (Nat.le_succ N)))
  rw [show π / 2 * ((m : ℝ) / (N + 1)) = m * π / 2 * (1 / (N + 1)) by ring] at hs
  rw [gap_eq_sin]
  exact pow_le_pow_left₀ (by positivity) hs _

/-- On the diffusive scale the gap of frequency `m` tends to `(π m / (2 a))²`. -/
theorem tendsto_gap {N : ℕ → ℕ} {L : ℕ → ℝ} {a : ℝ} (hL : ∀ k, 0 < L k) (ha : 0 < a)
    (hN : Tendsto (fun k => ((N k : ℝ) + 1) / L k) atTop (𝓝 a)) (hL' : Tendsto L atTop atTop)
    (m : ℕ) : Tendsto (fun k => L k ^ 2 * gap (N k) m) atTop (𝓝 ((m * π / (2 * a)) ^ 2)) := by
  let c := (m : ℝ) * π / 2
  have h1 : Tendsto (fun k => L k / ((N k : ℝ) + 1)) atTop (𝓝 a⁻¹) :=
    (hN.inv₀ ha.ne').congr fun k => inv_div _ _
  have h2 : Tendsto (fun k => c * (1 / ((N k : ℝ) + 1))) atTop (𝓝 0) := by
    have := (h1.mul (hL'.const_div_atTop 1)).const_mul c
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    have := (hL k).ne'
    have : (N k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h3 := (Real.continuous_sinc.tendsto 0).comp h2
  rw [Real.sinc_zero] at h3
  have h4 := ((h1.const_mul c).mul h3).pow 2
  rw [mul_one] at h4
  have e : (c * a⁻¹) ^ 2 = (m * π / (2 * a)) ^ 2 := by simp only [c]; field_simp
  rw [e] at h4
  refine h4.congr fun k => ?_
  rw [gap_eq_sin]
  change (_ * Real.sinc (c * (1 / ((N k : ℝ) + 1)))) ^ 2 = _ * Real.sin (c * _) ^ 2
  have hx : (N k : ℝ) + 1 ≠ 0 := by positivity
  by_cases hc : c = 0
  · simp [hc]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hc (one_div_ne_zero hx))]
    field_simp

theorem tendsto_wave {N : ℕ → ℕ} {L : ℕ → ℝ} {a x : ℝ} {j : ℕ → ℤ} (hL : ∀ k, 0 < L k)
    (ha : 0 < a) (hN : Tendsto (fun k => ((N k : ℝ) + 1) / L k) atTop (𝓝 a))
    (hL' : Tendsto L atTop atTop) (hj : Tendsto (fun k => (j k : ℝ) / L k) atTop (𝓝 x)) (m : ℕ) :
    Tendsto (fun k => wave (N k) m (j k)) atTop (𝓝 (Real.cos (π * m * (x / a)))) := by
  have h := ((hj.add (hL'.const_div_atTop (1 / 2))).div hN ha.ne').const_mul (π * m)
  rw [add_zero] at h
  refine ((Real.continuous_cos.tendsto _).comp h).congr fun k => ?_
  have h1 := (hL k).ne'
  have h2 : (N k : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, wave, Pi.div_apply]
  congr 1
  field_simp

/-! ### The multiplier -/

variable [NeZero d]

theorem rate_mem (n m : Fin d → ℕ) : 0 ≤ rate n m ∧ rate n m ≤ 1 := by
  have hd := d_pos (d := d)
  have h1 : ∑ i, gap (n i) (m i) ≤ d := by
    refine (Finset.sum_le_sum fun i _ => gap_le_one (n i) (m i)).trans ?_
    simp
  have h2 : 0 ≤ ∑ i, gap (n i) (m i) := Finset.sum_nonneg fun i _ => gap_nonneg _ _
  have h3 : 1 / (d : ℝ) * ∑ i, gap (n i) (m i) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one hd]; exact h1
  have h4 : 0 ≤ 1 / (d : ℝ) * ∑ i, gap (n i) (m i) := by positivity
  unfold rate
  constructor <;> linarith

theorem rate_pow_le (n m : Fin d → ℕ) (l : ℕ) :
    rate n m ^ l ≤ Real.exp (-(l * (1 / d * ∑ i, gap (n i) (m i)))) := by
  have h := Real.add_one_le_exp (rate n m - 1)
  refine (pow_le_pow_left₀ (rate_mem n m).1 (show rate n m ≤ Real.exp (rate n m - 1) by linarith)
    l).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  unfold rate
  ring

variable (B : Boxes d)

theorem tendsto_scale' : Tendsto (fun k => (B.scale k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp B.tendsto_scale

theorem scale_pos' (k : ℕ) : (0 : ℝ) < B.scale k := Nat.cast_pos.2 (B.scale_pos k)

omit [NeZero d] in
theorem tendsto_width_succ (i : Fin d) :
    Tendsto (fun k => ((B.width k i : ℝ) + 1) / B.scale k) atTop (𝓝 (B.a i)) := by
  have h := (B.tendsto_width i).add ((tendsto_natCast_atTop_atTop.comp B.tendsto_scale
    : Tendsto (fun k => (B.scale k : ℝ)) atTop atTop).const_div_atTop 1)
  rw [add_zero] at h
  exact h.congr fun k => (add_div _ _ _).symm

theorem tendsto_clock {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (B.family.clock k t : ℝ) / (B.scale k : ℝ) ^ 2) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_scale' B))

theorem eventually_clock {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k in atTop, t / 2 * (B.scale k : ℝ) ^ 2 ≤ B.family.clock k t := by
  filter_upwards [(tendsto_clock B ht).eventually_const_lt (half_lt_self ht)] with k hk
  exact ((lt_div_iff₀ (pow_pos (scale_pos' B k) 2)).1 hk).le

/-- The multiplier when every collapsed coordinate has frequency zero. -/
theorem tendsto_multiplier {t : ℝ} (ht : 0 < t) {m : Fin d → ℕ}
    (hm : ∀ i, B.a i = 0 → m i = 0) :
    Tendsto (fun k => rate (B.width k) m ^ B.family.clock k t) atTop
      (𝓝 (Real.exp (-(1 / d * ∑ i, (m i * π / (2 * B.a i)) ^ 2 * t)))) := by
  have hg (i) : Tendsto (fun k => (B.scale k : ℝ) ^ 2 * gap (B.width k i) (m i)) atTop
      (𝓝 ((m i * π / (2 * B.a i)) ^ 2)) := by
    by_cases hi : 0 < B.a i
    · exact tendsto_gap (scale_pos' B) hi (tendsto_width_succ B i) (tendsto_scale' B) (m i)
    · simp [hm i (eq_zero_of_not_pos B hi)]
  have hs := (tendsto_finsetSum Finset.univ fun i _ => hg i).const_mul (1 / (d : ℝ))
  have hr := Precision.tendsto_rate_of (scale_pos' B) (tendsto_scale' B) hs
  have h := (hr.neg.mul (tendsto_clock B ht)).rexp
  rw [show -(1 / (d : ℝ) * ∑ i, (m i * π / (2 * B.a i)) ^ 2) * t =
    -(1 / d * ∑ i, (m i * π / (2 * B.a i)) ^ 2 * t) by rw [← Finset.sum_mul]; ring] at h
  refine h.congr' ?_
  have hz := hs.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_scale' B))
  filter_upwards [hz.eventually_lt_const one_pos] with k hk
  have hL := scale_pos' B k
  have e : 1 / (d : ℝ) * ∑ i, (B.scale k : ℝ) ^ 2 * gap (B.width k i) (m i) =
      (1 - rate (B.width k) m) * (B.scale k : ℝ) ^ 2 := by
    rw [← Finset.mul_sum, rate]; ring
  simp only [Function.comp_apply] at hk
  rw [e, mul_div_cancel_right₀ _ (by positivity)] at hk ⊢
  have hp : 0 < rate (B.width k) m := by linarith
  rw [sub_sub_cancel]
  conv_rhs => rw [← Real.exp_log hp, ← Real.exp_nat_mul]
  congr 1
  field_simp

/-- A nonconstant mode of a collapsed coordinate disappears at every positive time. -/
theorem tendsto_multiplier_collapsed {t : ℝ} (ht : 0 < t) {m : Fin d → ℕ} {i : Fin d}
    (hi : B.a i = 0) (hm : m i ≠ 0) :
    Tendsto (fun k => if m ∈ freqs (B.width k) then rate (B.width k) m ^ B.family.clock k t else 0)
      atTop (𝓝 0) := by
  have hd := d_pos (d := d)
  have h1 : Tendsto (fun k => (B.scale k : ℝ) / ((B.width k i : ℝ) + 1)) atTop atTop := by
    have h := tendsto_width_succ B i
    rw [hi] at h
    have h' : Tendsto (fun k => ((B.width k i : ℝ) + 1) / B.scale k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun k => by
        have := scale_pos' B k
        simp only [mem_Ioi]; positivity⟩
    exact (tendsto_inv_nhdsGT_zero.comp h').congr fun k => inv_div _ _
  have h2 : Tendsto (fun k => Real.exp (-(t / (2 * d) *
      ((B.scale k : ℝ) / ((B.width k i : ℝ) + 1)) ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).comp h1).const_mul_atTop (by positivity))
  refine squeeze_zero' (.of_forall fun k => ?_) ?_ h2
  · split_ifs
    · exact pow_nonneg (rate_mem _ _).1 _
    · exact le_rfl
  filter_upwards [eventually_clock B ht] with k hk
  split_ifs with hf
  · refine (rate_pow_le _ _ _).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have hw : (0 : ℝ) < (B.width k i : ℝ) + 1 := by positivity
    have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have h3 : (1 / ((B.width k i : ℝ) + 1)) ^ 2 ≤ ∑ j, gap (B.width k j) (m j) := by
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => gap_nonneg _ _) (Finset.mem_univ i))
      refine le_trans ?_ (le_gap (mem_freqs.1 hf i))
      gcongr
    calc
      _ = t / 2 * (B.scale k : ℝ) ^ 2 * (1 / d * (1 / ((B.width k i : ℝ) + 1)) ^ 2) := by
        field_simp
      _ ≤ _ := by gcongr
  · positivity

/-- A summable bound that does not depend on the states. -/
theorem multiplier_bound {t : ℝ} (ht : 0 < t) : ∃ c > 0, ∀ᶠ k in atTop, ∀ m ∈ freqs (B.width k),
    rate (B.width k) m ^ B.family.clock k t ≤ ∏ i, Real.exp (-c) ^ m i := by
  have hd := d_pos (d := d)
  let M := ∑ i, B.a i + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => B.a_nonneg i) one_pos
  refine ⟨t / (2 * d * M ^ 2), by positivity, ?_⟩
  have hw : ∀ᶠ k in atTop, ∀ i, ((B.width k i : ℝ) + 1) / B.scale k < M :=
    eventually_all.2 fun i => (tendsto_width_succ B i).eventually_lt_const
      ((Finset.single_le_sum (fun j _ => B.a_nonneg j) (Finset.mem_univ i)).trans_lt
        (lt_add_one _))
  filter_upwards [hw, eventually_clock B ht] with k h1 h2 m hm
  refine (rate_pow_le _ _ _).trans ?_
  simp only [← Real.exp_nat_mul]
  rw [← Real.exp_sum, Real.exp_le_exp]
  simp only [mul_neg, Finset.sum_neg_distrib]
  refine neg_le_neg ?_
  have hL := scale_pos' B k
  calc
    _ ≤ ∑ i, t / 2 * (B.scale k : ℝ) ^ 2 * (1 / d * gap (B.width k i) (m i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn : (0 : ℝ) < (B.width k i : ℝ) + 1 := by positivity
      have h3 := le_gap (mem_freqs.1 hm i)
      have h4 : (m i : ℝ) ≤ (m i : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
      have h5 : (B.width k i : ℝ) + 1 ≤ M * B.scale k := ((div_lt_iff₀ hL).1 (h1 i)).le
      have h6 : (m i : ℝ) / M ^ 2 ≤ (B.scale k : ℝ) ^ 2 * gap (B.width k i) (m i) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc (m i : ℝ) * ((B.width k i : ℝ) + 1) ^ 2 ≤ (m i : ℝ) ^ 2 * (M * B.scale k) ^ 2 := by
              gcongr
          _ = _ := by ring
      calc
        _ = t / (2 * d) * ((m i : ℝ) / M ^ 2) := by field_simp
        _ ≤ t / (2 * d) * ((B.scale k : ℝ) ^ 2 * gap (B.width k i) (m i)) := by gcongr
        _ = _ := by field_simp
    _ = t / 2 * (B.scale k : ℝ) ^ 2 * (1 / d * ∑ i, gap (B.width k i) (m i)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right h2 ?_
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => gap_nonneg _ _)

end ReflectedFiber.Applications.BoxHeat
