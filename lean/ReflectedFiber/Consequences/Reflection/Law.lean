module

public import ReflectedFiber.Consequences.Reflection.Local
public import Mathlib.Probability.Moments.Covariance

/-!
# The same statements for the law on path space

`Q` is the law on `C([0, T], V)` of the reflected diffusion from `x` (`Body.IsReflectedLaw`), so
these are statements about the process of Theorem C and its actual covariance.

* `integral_eval`: `E_Q f(X_t) = P_t f x` for `0 < t ≤ T`.
* `tendsto_covariance`: `Cov_Q(⟪X_t, v⟫, ⟪X_t, w⟫) / t → 2 ⟪C v, w⟫` from an interior point.
* `integral_displacement`: `E_Q (X_t - x) = mean K q t x`.
* `tendsto_displacement_direction`: from a point of a smooth face with inward unit normal `n` the
  direction of `E_Q (X_t - x₀)` tends to that of `C n`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Reflection

open Body Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
  {x x₀ n : V} {T : ℝ} {hT : 0 ≤ T} {Q : Measure C(Icc 0 T, V)}

/-- The position at time `t`, for `t ∈ [0, T]`. -/
noncomputable def pos (hT : 0 ≤ T) (t : ℝ) (ω : C(Icc 0 T, V)) : V := ω (projIcc 0 T hT t)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_pos [NormedSpace ℝ V] (hT : 0 ≤ T) (t : ℝ) :
    Continuous (pos hT t : C(Icc 0 T, V) → V) :=
  continuous_eval_const _

theorem integral_eval (hQ : IsReflectedLaw K q hT x Q) {t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    {f : V → ℝ} (hf : Continuous f) : ∫ ω, f (pos hT t ω) ∂Q = heatOp K q t f x := by
  have h := hQ.fdd [(t, f)] (by simpa using ⟨ht, hf⟩) (by simpa using htT)
  simpa [pathObs, chainExp, heatOp, pos] using h

theorem memLp_eval (hK : IsCompact K) (hQ : IsReflectedLaw K q hT x Q) (t : ℝ) {f : V → ℝ}
    (hf : Continuous f) (p : ENNReal) : MemLp (fun ω => f (pos hT t ω)) p Q := by
  have := hQ.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.comp (continuous_pos hT t)).aestronglyMeasurable B
    (hQ.mem.mono fun ω hω => hB _ (hω _))

/-- **Covariance per unit time in the interior.** -/
theorem tendsto_covariance (hK : IsCompact K) (hc : Convex ℝ K) (hC : IsPosDef C)
    (hq : IsHeatKernel K C q) (hp : KernelProperties K q) (hx : x ∈ interior K) (hT0 : 0 < T)
    (hQ : IsReflectedLaw K q hT x Q) (v w : V) :
    Tendsto (fun t => cov[fun ω => ⟪pos hT t ω, v⟫, fun ω => ⟪pos hT t ω, w⟫; Q] / t) (𝓝[>] 0)
      (𝓝 (2 * ⟪C v, w⟫)) := by
  have := hQ.isProbabilityMeasure
  have hi : (interior K).Nonempty := ⟨x, hx⟩
  have hxK := interior_subset hx
  have hcont (u : V) : Continuous fun y : V => ⟪y - x, u⟫ := by fun_prop
  -- the first moments are `o(t)`
  have m1 (u : V) : Tendsto (fun t => heatOp K q t (fun y => ⟪y - x, u⟫) x / t) (𝓝[>] 0) (𝓝 0) := by
    have h := Filter.Tendsto.inner (𝕜 := ℝ) (tendsto_mean_interior hK hc hC hq hp hx)
      (tendsto_const_nhds (x := u))
    rw [inner_zero_left] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
    simp only [div_eq_inv_mul]
    rw [real_inner_smul_left, inner_mean hK hi hq ht hxK]
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (tendsto_secondMoment hK hc hC hq hp hx v w).sub (((m1 v).mul (m1 w)).mul ht0)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hT0] with t ht htT
  have ht : 0 < t := ht
  have hL (u : V) : MemLp (fun ω => ⟪pos hT t ω - x, u⟫) 2 Q := memLp_eval hK hQ t (hcont u) 2
  have hI (u : V) : Integrable (fun ω => ⟪pos hT t ω, u⟫) Q :=
    memLp_one_iff_integrable.1 (memLp_eval hK hQ t (f := fun y => ⟪y, u⟫) (by fun_prop) 1)
  have e1 : cov[fun ω => ⟪pos hT t ω, v⟫, fun ω => ⟪pos hT t ω, w⟫; Q] =
      cov[fun ω => ⟪pos hT t ω - x, v⟫, fun ω => ⟪pos hT t ω - x, w⟫; Q] := by
    simp only [inner_sub_left]
    rw [covariance_sub_const_left (hI v), covariance_sub_const_right (hI w)]
  have e2 : ∫ ω, ⟪pos hT t ω - x, v⟫ * ⟪pos hT t ω - x, w⟫ ∂Q =
      heatOp K q t (fun y => ⟪y - x, v⟫ * ⟪y - x, w⟫) x :=
    integral_eval hQ ht htT.2 ((hcont v).mul (hcont w))
  rw [e1, covariance_eq_sub (hL v) (hL w)]
  simp only [Pi.mul_apply]
  rw [e2, integral_eval hQ ht htT.2 (hcont v), integral_eval hQ ht htT.2 (hcont w)]
  field_simp

theorem integral_displacement (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hq : IsHeatKernel K C q) (hQ : IsReflectedLaw K q hT x Q) (hx : x ∈ K) {t : ℝ} (ht : 0 < t)
    (htT : t ≤ T) : ∫ ω, (pos hT t ω - x) ∂Q = mean K q t x := by
  have := hQ.isProbabilityMeasure
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun y => y - x) (by fun_prop)
  have hint : Integrable (fun ω => pos hT t ω - x) Q :=
    Integrable.of_bound ((continuous_pos hT t).sub continuous_const).aestronglyMeasurable B
      (hQ.mem.mono fun ω hω => hB _ (hω _))
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_mean hK hi hq ht hx, real_inner_comm, ← integral_inner hint,
    ← integral_eval hQ ht htT (f := fun y => ⟪y - x, v⟫) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun ω => real_inner_comm _ _)

/-- **Direction of reflection for the process.** -/
theorem tendsto_displacement_direction (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hC : IsPosDef C) (hq : IsHeatKernel K C q)
    (hp : KernelProperties K q) (h : IsSmoothFace K x₀ n) (hT0 : 0 < T)
    (hQ : IsReflectedLaw K q hT x₀ Q) :
    Tendsto (fun t => ‖∫ ω, (pos hT t ω - x₀) ∂Q‖⁻¹ • ∫ ω, (pos hT t ω - x₀) ∂Q) (𝓝[>] 0)
      (𝓝 (‖C n‖⁻¹ • C n)) := by
  refine (tendsto_direction hK hc hi hC hq hp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hT0] with t ht htT
  rw [integral_displacement hK hi hq hQ h.mem ht htT.2]

end ReflectedFiber.Reflection
