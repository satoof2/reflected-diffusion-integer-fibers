import ReflectedFiber.Applications.Dilation.Cosine
import ReflectedFiber.Applications.Interval
import ReflectedFiber.Applications.UniformTV
import ReflectedFiber.Applications.TransferModels.Mixing
import ReflectedFiber.Consequences.Formulas.Test

/-!
# One-dimensional limit bodies and the unit interval

`H(ε)` of `paper/opening.tex` is the worst-case mixing time of `∂²` on the unit interval. Interval
treats the half-lazy walk on an interval, whose limit is `∂² / 4`.

* `unitTime`: `H(ε)`, defined as one quarter of the time of Interval.
* `unit_kernel`, `unit_time`: every heat kernel of `∂²` on `[0, 1]` is `cosKernel` and has the
  mixing time `unitTime`. `unitTime_spec` characterizes `H(ε)` by the integral at the endpoint.
* `line_kernel`: if the body is `{a + x w : 0 ≤ x ≤ 1}` and `⟨C v, v⟩ = c ⟨v, w⟩²`, the kernel in the
  coordinate `x` is `cosKernel (c t)` and the mixing time is `H(ε) / c`.
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Real

namespace ReflectedFiber.Dilation

open Test Applications

/-! ### Bodies on a line -/

section Line

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem isPosDef_smul_real {c : ℝ} (hc : 0 < c) :
    Body.IsPosDef (c • ContinuousLinearMap.id ℝ ℝ) where
  symm v w := by simp; ring
  pos v hv := by
    have := mul_pos hc (mul_self_pos.2 hv)
    have e : ⟪(c • ContinuousLinearMap.id ℝ ℝ) v, v⟫ = c * (v * v) := by simp; ring
    rwa [e]

/-- Change of coordinates to the parameter `x ∈ [0, 1]` of the segment `a + x w`. -/
theorem line_kernel {K : Set W} {a w : W} (hw : w ≠ 0) (hs : ∀ v, ∃ s : ℝ, s • w = v)
    (hK : K = (fun x : ℝ => a + x • w) '' Icc 0 1) {C : W →L[ℝ] W} (hC : Body.IsPosDef C) {c : ℝ}
    (hc : 0 < c) (hq2 : ∀ v, ⟪C v, v⟫ = c * ⟪v, w⟫ ^ 2) {q : ℝ → W → W → ℝ}
    (hq : Body.IsHeatKernel K C q) {κ : ℝ → ℝ → ℝ → ℝ}
    (hκ : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ) :
    (∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      q t (a + x • w) (a + y • w) = κ (c * t) x y) ∧
    ∀ ε, Body.mixTime K q ε = Body.mixTime (Icc (0 : ℝ) 1) κ ε / c := by
  let e : ℝ ≃L[ℝ] W := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ W w)
    ⟨fun x y h => smul_left_injective ℝ hw h, hs⟩).toContinuousLinearEquiv
  have he (x : ℝ) : e x = x • w := rfl
  have hadj (v : W) : (e : ℝ →L[ℝ] W).adjoint v = ⟪v, w⟫ := by
    have h2 := ContinuousLinearMap.adjoint_inner_left (e : ℝ →L[ℝ] W) (1 : ℝ) v
    have h3 : (e : ℝ →L[ℝ] W) 1 = w := by
      change e 1 = _
      rw [he, one_smul]
    rw [h3] at h2
    rw [← h2]
    simp
  -- the coefficient in the chart
  let C₀ : W →L[ℝ] W := ((e : ℝ →L[ℝ] W).comp (c • ContinuousLinearMap.id ℝ ℝ)).comp
    (e : ℝ →L[ℝ] W).adjoint
  have hC₀ (v : W) : C₀ v = (c * ⟪v, w⟫) • w := by
    change e (c • (e : ℝ →L[ℝ] W).adjoint v) = _
    rw [he, hadj, smul_eq_mul]
  have hquad (v : W) : ⟪C₀ v, v⟫ = c * ⟪v, w⟫ ^ 2 := by
    rw [hC₀, real_inner_smul_left, real_inner_comm]; ring
  have hp₀ : Body.IsPosDef C₀ := by
    refine ⟨fun v v' => ?_, fun v hv => ?_⟩
    · rw [hC₀, hC₀, real_inner_smul_left, real_inner_smul_right, real_inner_comm v' w]; ring
    · rw [hquad]
      obtain ⟨s, rfl⟩ := hs v
      have hs0 : s ≠ 0 := fun h => hv (by rw [h, zero_smul])
      rw [real_inner_smul_left]
      have := real_inner_self_pos.2 hw
      positivity
  have hCe : C = C₀ := by
    have := Period.eq_smul_of_quadratic (a := 1) hp₀ hC fun v => by rw [hq2, hquad, one_mul]
    rwa [one_smul] at this
  have hCT (v : W) : C v = e ((c • ContinuousLinearMap.id ℝ ℝ) ((e : ℝ →L[ℝ] W).adjoint v)) := by
    rw [hCe]; rfl
  have hpre : Neumann.chart e a ⁻¹' K = Icc (0 : ℝ) 1 := by
    ext x
    rw [hK, mem_preimage, Neumann.chart_apply, he]
    constructor
    · rintro ⟨y, hy, h⟩
      rwa [← smul_left_injective ℝ hw (add_left_cancel h)]
    · exact fun hx => ⟨x, hx, rfl⟩
  have h1 := Neumann.isHeatKernel_comp_chart e a hCT hq
  have h2 := Period.isHeatKernel_smul hκ hc
  rw [hpre] at h1
  have hi : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun t ht x hx y hy => ?_, fun ε => ?_⟩
  · exact Body.IsHeatKernel.eq isCompact_Icc (convex_Icc 0 1) hi (isPosDef_smul_real hc) h1 h2 ht
      hx hy
  · have hKi : K = Neumann.chart e a '' Icc (0 : ℝ) 1 := by
      rw [← hpre, image_preimage_eq _ (Neumann.chart e a).surjective]
    have k1 : IsCompact K := hKi ▸ isCompact_Icc.image (Neumann.chart e a).continuous
    have k2 : (interior K).Nonempty := by
      rw [hKi, ← (Neumann.chart e a).image_interior]
      exact hi.image _
    have k3 : Convex ℝ K := by
      rw [hK]
      have : (fun x : ℝ => a + x • w) = (fun y => a + y) ∘ LinearMap.toSpanSingleton ℝ W w := rfl
      rw [this, image_comp]
      exact ((convex_Icc 0 1).linear_image _).translate a
    have h4 := TransferModels.mixTime_chart e a k1 k3 k2 (isPosDef_smul_real hc) hCT hq
      (q' := fun t => κ (c * t)) (by rw [hpre]; exact h2) ε
    rw [h4, hpre, Period.mixTime_smul hc]

end Line

/-! ### The unit interval -/

/-- `H(ε)`, the worst-case mixing time of `∂²` on the unit interval; see `unit_time`. -/
def unitTime (ε : ℝ) : ℝ := Interval.H ε / 4

theorem exists_unit_kernel :
    ∃ κ, Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ := by
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (convex_Icc 0 1) (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩)
    (C := ContinuousLinearMap.id ℝ ℝ) (by simpa using isPosDef_smul_real one_pos)
  exact ⟨q, hq⟩

private theorem seg_quadratic {C : segLimit.V →L[ℝ] segLimit.V}
    (hC : IsEffective segLimit segLabels C) (v : segLimit.V) :
    ⟪C v, v⟫ = 1 / 4 * ⟪v, Interval.coord.symm 1⟫ ^ 2 := by
  rw [seg_formula hC]
  have h : ((Interval.coord.symm 1 : segLimit.V) : E 2) = toE ![1, -1] := by
    change (1 : ℝ) • segPoint 1 = _
    ext i
    fin_cases i <;> simp [segPoint]
  have h2 : ⟪v, Interval.coord.symm 1⟫ = ⟪(v : E 2), toE ![1, -1]⟫ := by rw [← h]; rfl
  rw [h2, sq]

private theorem seg_body : segLimit.body =
    (fun x : ℝ => (0 : segLimit.V) + x • Interval.coord.symm 1) '' Icc 0 1 := by
  have h (x : ℝ) : (0 : segLimit.V) + x • Interval.coord.symm 1 = Interval.coord.symm x := by
    rw [zero_add, ← map_smul, smul_eq_mul, mul_one]
  have h' (x : ℝ) : ((Interval.coord.symm x : segLimit.V) : E 2) = segPoint x := by
    change x • segPoint 1 = _
    ext j
    fin_cases j <;> simp [segPoint]
  ext v
  simp only [h]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, Subtype.ext ((h' x).trans e)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (h' x).symm⟩

/-- The heat kernel of Interval agrees with every kernel of the effective matrix. -/
private theorem heat_unique {C : segLimit.V →L[ℝ] segLimit.V}
    (hC : IsEffective segLimit segLabels C) {q : ℝ → segLimit.V → segLimit.V → ℝ}
    (hq : Body.IsHeatKernel segLimit.body C q) {t : ℝ} (ht : 0 < t) {x y : segLimit.V}
    (hx : x ∈ segLimit.body) (hy : y ∈ segLimit.body) : q t x y = Interval.heat t x y := by
  obtain ⟨z, hz⟩ := UniformTV.exists_states_tendsto segLimit hx
  obtain ⟨w, hw⟩ := UniformTV.exists_states_tendsto segLimit hy
  have hp : Tendsto (fun k => (segLimit.pos k (z k), segLimit.pos k (w k))) atTop
      (𝓝[segLimit.body ×ˢ segLimit.body] (x, y)) :=
    tendsto_nhdsWithin_iff.2 ⟨hz.prodMk_nhds hw, .of_forall fun k =>
      ⟨segLimit.pos_mem_body k _, segLimit.pos_mem_body k _⟩⟩
  have c1 : ContinuousOn (fun p : segLimit.V × segLimit.V => q t p.1 p.2)
      (segLimit.body ×ˢ segLimit.body) :=
    hq.continuousOn.comp (f := fun p : segLimit.V × segLimit.V => (t, p.1, p.2)) (by fun_prop)
      fun p hp => ⟨ht, hp.1, hp.2⟩
  have c2 : ContinuousOn (fun p : segLimit.V × segLimit.V => Interval.heat t p.1 p.2)
      (segLimit.body ×ˢ segLimit.body) := by
    have hs := Interval.series_cont ht
    have : Continuous fun p : segLimit.V × segLimit.V =>
        1 + (Interval.series t (Interval.coord p.1 - Interval.coord p.2) +
          Interval.series t (Interval.coord p.1 + Interval.coord p.2)) := by fun_prop
    exact this.continuousOn.congr fun p hp => Interval.heat_eq ht hp.1 hp.2
  have h1 := ((c1 (x, y) ⟨hx, hy⟩).tendsto.comp hp).sub ((c2 (x, y) ⟨hx, hy⟩).tendsto.comp hp)
  have h2 : Tendsto (fun k => q t (segLimit.pos k (z k)) (segLimit.pos k (w k)) -
      Interval.heat t (segLimit.pos k (z k)) (segLimit.pos k (w k))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [Kernel.kernelLimit segLimit segLabels hC hq t ht (η / 2) (half_pos hη),
      Interval.uniform_kernel t ht (η / 2) (half_pos hη)] with k a b
    have a := abs_lt.1 (a t le_rfl (z k) (w k))
    have b := abs_lt.1 (b t le_rfl (z k) (w k))
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

private theorem unit_aux {κ : ℝ → ℝ → ℝ → ℝ}
    (hκ : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ) :
    (∀ t, 0 < t → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, κ t x y = cosKernel t x y) ∧
    ∀ ε, 0 < ε → ε < 1 → Body.mixTime (Icc (0 : ℝ) 1) κ ε = unitTime ε := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA segLimit segLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel segLimit.isCompact_body
    (Profile.convex_body segLimit) (Columns.interior_nonempty segLimit) hC.toIsPosDef
  have hw : (Interval.coord.symm 1 : segLimit.V) ≠ 0 := by simp
  have hs (v : segLimit.V) : ∃ s : ℝ, s • Interval.coord.symm 1 = v :=
    ⟨Interval.coord v, by rw [← map_smul, smul_eq_mul, mul_one, ContinuousLinearEquiv.symm_apply_apply]⟩
  obtain ⟨h1, h2⟩ := line_kernel hw hs seg_body hC.toIsPosDef (by norm_num : (0 : ℝ) < 1 / 4)
    (seg_quadratic hC) hq hκ
  refine ⟨fun t ht x hx y hy => ?_, fun ε h0 h1' => ?_⟩
  · have h3 := h1 (4 * t) (by positivity) x hx y hy
    have e (x : ℝ) : (0 : segLimit.V) + x • Interval.coord.symm 1 = Interval.coord.symm x := by
      rw [zero_add, ← map_smul, smul_eq_mul, mul_one]
    have hm (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (Interval.coord.symm x : segLimit.V) ∈ segLimit.body := by
      rw [seg_body]; exact ⟨x, hx, e x⟩
    rw [e, e, heat_unique hC hq (by positivity) (hm x hx) (hm y hy),
      Interval.heat_cosine (by positivity) (hm x hx) (hm y hy),
      show 1 / 4 * (4 * t) = t by ring] at h3
    rw [← h3, cosKernel, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    push_cast
    rw [show -(π ^ 2 * (4 * t) / 4) * ((n : ℝ) + 1) ^ 2 = -(π ^ 2 * ((n : ℝ) + 1) ^ 2 * t) by ring,
      show x * ((n : ℝ) + 1) * π = ((n : ℝ) + 1) * π * x by ring,
      show y * ((n : ℝ) + 1) * π = ((n : ℝ) + 1) * π * y by ring]
    ring
  · have h3 := NoCutoff.tendsto_mixTime hq (NoCutoff.kernelProperties hC hq)
      (Kernel.kernelLimit segLimit segLabels hC hq) h0 h1'
    have h4 := tendsto_nhds_unique h3 (Interval.mixing_limit h0 h1')
    rw [h2 ε] at h4
    rw [unitTime, ← h4]
    ring

/-- **The kernel of `∂²`** on the unit interval is the cosine series. -/
theorem unit_kernel {κ : ℝ → ℝ → ℝ → ℝ}
    (hκ : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ) {t : ℝ} (ht : 0 < t)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : κ t x y = cosKernel t x y :=
  (unit_aux hκ).1 t ht x hx y hy

/-- **`unitTime` is the mixing time of `∂²`** on the unit interval. -/
theorem unit_time {κ : ℝ → ℝ → ℝ → ℝ}
    (hκ : Body.IsHeatKernel (Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) : Body.mixTime (Icc (0 : ℝ) 1) κ ε = unitTime ε :=
  (unit_aux hκ).2 ε h0 h1

theorem unitTime_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < unitTime ε :=
  div_pos (Interval.H_unique h0 h1).1 (by norm_num)

/-- `H(ε)` is the unique time at which the distance from an endpoint equals `ε`. -/
theorem unitTime_spec {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (∫ v in (0 : ℝ)..1, |Interval.series (4 * unitTime ε) v|) = ε ∧
      ∀ t : ℝ, 0 < t → (∫ v in (0 : ℝ)..1, |Interval.series (4 * t) v|) = ε → t = unitTime ε := by
  obtain ⟨-, h, hu⟩ := Interval.H_integral_unique h0 h1
  have e : 4 * unitTime ε = Interval.H ε := by unfold unitTime; ring
  refine ⟨e ▸ h, fun t ht h' => ?_⟩
  have := hu (4 * t) (by positivity) h'
  unfold unitTime
  linarith

end ReflectedFiber.Dilation
