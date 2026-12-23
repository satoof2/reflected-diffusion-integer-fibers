import ReflectedFiber.Applications.Interval
import ReflectedFiber.Applications.UniformTV

/-!
# The rate of the second mode and the exact midpoint

`paper/spectra.tex`, section "A prescribed start one site off center".

* `tendsto_rhoTwo`: the scaled logarithmic rate of the second mode tends to `π²`.
* `heat_mid`: at the exact midpoint of the limit the first mode is absent.
* `eq_heat`, `mixTimeFrom_eq_heat`: every heat kernel of the limit problem is the explicit cosine
  series `Interval.heat`, with the same mixing times.
-/

open Filter Set Topology MeasureTheory ReflectedFiber.Test ReflectedFiber.Prescribed
namespace ReflectedFiber.Applications.TwoModes
open ReflectedFiber.Applications.Interval Body
noncomputable section

theorem scale_eq (k : ℕ) : (segFamily.scale k : ℝ) = k + 1 := by
  change ((k + 1 : ℕ) : ℝ) = _
  push_cast
  rfl

theorem tendsto_scale : Tendsto (fun k => (segFamily.scale k : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp segFamily.tendsto_scale

theorem tendsto_log_scale : Tendsto (fun k => Real.log (segFamily.scale k)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_scale

theorem tendsto_inv : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2)) atTop (𝓝 0) := by
  simp only [one_div]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := (2 : ℝ)))).inv_tendsto_atTop

/-- The rate of the second mode. -/
def rhoTwo (k : ℕ) : ℝ := -(segFamily.scale k : ℝ) ^ 2 * Real.log (rate k 2)

/-- The rate of the second mode tends to `π² = 4 (π² / 4)`. -/
theorem tendsto_rhoTwo : Tendsto rhoTwo atTop (𝓝 (Real.pi ^ 2)) := by
  have hz : Tendsto (fun k : ℕ => Real.pi * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using tendsto_inv.const_mul Real.pi
  have hs := (Real.continuous_sinc.tendsto 0).comp hz
  rw [Real.sinc_zero] at hs
  have hg : Tendsto (fun k => (segFamily.scale k : ℝ) ^ 2 * (1 - rate k 2)) atTop
      (𝓝 (Real.pi ^ 2)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv).mul_const Real.pi).mul hs).pow 2
    simp only [sub_zero, one_mul, mul_one, Function.comp_def] at h
    refine h.congr fun k => ?_
    have e : 1 - rate k 2 = Real.sin (Real.pi * (1 / ((k : ℝ) + 2))) ^ 2 := by
      rw [rate, show ((2 : ℕ) : ℝ) * Real.pi / (k + 2) = 2 * (Real.pi * (1 / ((k : ℝ) + 2))) by
        push_cast; ring, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [e, Real.sinc_of_ne_zero (by positivity), scale_eq]
    field_simp
    ring
  refine (Precision.tendsto_rate_of segFamily.scale_cast_pos tendsto_scale hg).congr fun k => ?_
  have hL : (segFamily.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (segFamily.scale_cast_pos k) 2).ne'
  rw [mul_div_cancel_left₀ _ hL, sub_sub_cancel, rhoTwo]

/-! ### The exact midpoint -/

private theorem tsum_drop_first (f : ℕ → ℝ) (h : f 0 = 0) : ∑' n, f n = ∑' n, f (n + 1) := by
  refine ((add_left_injective 1).tsum_eq fun n hn => ?_).symm
  rcases n with _ | n
  · exact absurd h hn
  · exact ⟨n, rfl⟩

theorem mid_mem : mid ∈ segLimit.body := mem_body_of_tendsto tendsto_start

theorem coord_mid : coord mid = 1 / 2 := by
  change segPoint (1 / 2) 0 = 1 / 2
  simp [segPoint]

/-- **The first mode is absent at the exact midpoint.** The cosine series of the heat kernel from
the midpoint starts at the second mode. -/
theorem heat_mid {t : ℝ} (ht : 0 < t) {y : segLimit.V} (hy : y ∈ segLimit.body) :
    Real.cos (coord mid * (1 : ℕ) * Real.pi) = 0 ∧
    heat t mid y = 1 + ∑' n : ℕ, 2 * Real.exp (-(Real.pi ^ 2 * t / 4) * ((n + 2 : ℕ) : ℝ) ^ 2) *
      Real.cos (coord mid * (n + 2 : ℕ) * Real.pi) * Real.cos (coord y * (n + 2 : ℕ) * Real.pi) := by
  have h0 : Real.cos (coord mid * (1 : ℕ) * Real.pi) = 0 := by
    rw [coord_mid, ← Real.cos_pi_div_two]
    congr 1
    push_cast
    ring
  refine ⟨h0, ?_⟩
  have e := tsum_drop_first (fun n : ℕ => 2 * Real.exp (-(Real.pi ^ 2 * t / 4) *
    ((n + 1 : ℕ) : ℝ) ^ 2) * Real.cos (coord mid * (n + 1 : ℕ) * Real.pi) *
      Real.cos (coord y * (n + 1 : ℕ) * Real.pi)) (by
    beta_reduce
    rw [zero_add, h0, mul_zero, zero_mul])
  refine (heat_cosine ht mid_mem hy).trans ((congrArg (fun a : ℝ => 1 + a) e).trans ?_)
  refine congrArg (fun a : ℝ => 1 + a) (tsum_congr fun n => ?_)
  rw [show n + 2 = n + 1 + 1 from rfl]

/-- Every heat kernel of the limit problem is the explicit one. -/
theorem eq_heat {C : segLimit.V →L[ℝ] segLimit.V} {q : ℝ → segLimit.V → segLimit.V → ℝ}
    (hC : IsEffective segLimit segLabels C) (h : IsHeatKernel segLimit.body C q) {t : ℝ}
    (ht : 0 < t) {x y : segLimit.V} (hx : x ∈ segLimit.body) (hy : y ∈ segLimit.body) :
    q t x y = heat t x y := by
  obtain ⟨z, hz⟩ := UniformTV.exists_states_tendsto segLimit hx
  obtain ⟨w, hw⟩ := UniformTV.exists_states_tendsto segLimit hy
  have hk := Kernel.kernelLimit segLimit segLabels hC h
  have hzw := hz.prodMk_nhds hw
  have h1 : Tendsto (fun k => q t (segLimit.pos k (z k)) (segLimit.pos k (w k))) atTop
      (𝓝 (q t x y)) :=
    (h.continuousOn (x := (t, x, y)) ⟨ht, hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := t)).prodMk_nhds hzw,
        .of_forall fun k => ⟨ht, segLimit.pos_mem_body k _, segLimit.pos_mem_body k _⟩⟩)
  have h2 : Tendsto (fun k => heat t (segLimit.pos k (z k)) (segLimit.pos k (w k))) atTop
      (𝓝 (heat t x y)) := by
    have hs := series_cont ht
    have hcz := (coord.continuous.tendsto x).comp hz
    have hcw := (coord.continuous.tendsto y).comp hw
    have h3 := (((hs.tendsto _).comp (hcz.sub hcw)).add
      ((hs.tendsto _).comp (hcz.add hcw))).const_add 1
    rw [heat_eq ht hx hy]
    exact h3.congr fun k =>
      (heat_eq ht (segLimit.pos_mem_body k _) (segLimit.pos_mem_body k _)).symm
  have h4 : Tendsto (fun k => q t (segLimit.pos k (z k)) (segLimit.pos k (w k)) -
      heat t (segLimit.pos k (z k)) (segLimit.pos k (w k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hk t ht (ε / 2) (half_pos hε), uniform_kernel t ht (ε / 2) (half_pos hε)]
      with k h5 h6
    have h7 := abs_lt.1 (h5 t le_rfl (z k) (w k))
    have h8 := abs_lt.1 (h6 t le_rfl (z k) (w k))
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) h4)

theorem mixTimeFrom_eq_heat {C : segLimit.V →L[ℝ] segLimit.V}
    {q : ℝ → segLimit.V → segLimit.V → ℝ} (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) {x : segLimit.V} (hx : x ∈ segLimit.body) (ε : ℝ) :
    Body.mixTimeFrom segLimit.body q x ε = Body.mixTimeFrom segLimit.body heat x ε := by
  have e : ∀ t, 0 < t → Body.tv segLimit.body q t x = Body.tv segLimit.body heat t x :=
    fun t ht => by
      unfold Body.tv
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_vol segLimit.isCompact_body] with y hy
      rw [eq_heat hC h ht hx hy]
  unfold Body.mixTimeFrom
  congr 1
  ext t
  exact and_congr_right fun ht => by rw [e t ht]

end
end ReflectedFiber.Applications.TwoModes
