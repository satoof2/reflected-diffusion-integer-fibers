module

public import ReflectedFiber.Applications.DesignHeat.Geometry
public import ReflectedFiber.NeumannKernel.Existence
public import ReflectedFiber.NeumannSpectral.Existence
public import ReflectedFiber.Profile
public import ReflectedFiber.Precision.Continuous
import ReflectedFiber.Precision.Scalar
import ReflectedFiber.Consequences.Reflection.Green

/-!
# The heat equation on the five-dimensional body

`paper/special.tex`, Chapter "A five-dimensional design constant", §1 to §3, for the operator
`(32/5) Δ` on `K5` with normal reflection (`speed5`).

* `kernel_act`: the kernel is unchanged when one group element acts on both arguments.
* `tv_eq_chamber`: the distance from `a` as an integral over the chamber, with the sum over the group
  inside the integral and outside the absolute value.
* `chamberTV`, `exists_max`, `worstTV_eq`: the worst distance is the maximum of this integral over
  `a ∈ F5`.
* `gap_le`: the first positive eigenvalue is at most `3024/25`, from a coordinate function.
* `existsUnique_time`: the integral equation at level `1/4` has exactly one positive solution, and
  `lower_bound`: it is at least `25 log 2 / 3024`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff Gradient

namespace ReflectedFiber.DesignHeat

/-- The coefficient `32/5`. -/
def speed5 : E 5 →L[ℝ] E 5 := (32 / 5 : ℝ) • ContinuousLinearMap.id ℝ (E 5)

theorem speed5_apply (v : E 5) : speed5 v = (32 / 5 : ℝ) • v := rfl

theorem isPosDef_speed5 : Body.IsPosDef speed5 where
  symm v w := by rw [speed5_apply, speed5_apply, real_inner_smul_left, real_inner_smul_right]
  pos v hv := by
    rw [speed5_apply, real_inner_smul_left]
    have := real_inner_self_pos.2 hv
    positivity

theorem exists_heatKernel : ∃ q, Body.IsHeatKernel K5 speed5 q ∧ Contract.KernelProperties K5 q :=
  NeumannKernel.exists_heatKernel isCompact_K5 convex_K5 nonempty_interior isPosDef_speed5

variable {q : ℝ → E 5 → E 5 → ℝ} {t : ℝ}

theorem kernelProperties (hq : Body.IsHeatKernel K5 speed5 q) : Contract.KernelProperties K5 q :=
  NeumannKernel.kernelProperties_heatKernel isCompact_K5 convex_K5 nonempty_interior isPosDef_speed5
    hq

/-! ### Symmetry -/

/-- **Simultaneous transformation of both arguments preserves the kernel.** -/
theorem kernel_act (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) (g : G) {x y : E 5}
    (hx : x ∈ K5) (hy : y ∈ K5) : q t (act g x) (act g y) = q t x y := by
  let e := (act g).toContinuousLinearEquiv
  have hC (w : E 5) : speed5 w = e (speed5 ((e : E 5 →L[ℝ] E 5).adjoint w)) := by
    have h : (e : E 5 →L[ℝ] E 5).adjoint w = (act g).symm w := by
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪w, act g v⟫ = _
      rw [← (act g).inner_map_map ((act g).symm w) v, LinearIsometryEquiv.apply_symm_apply]
    rw [h, speed5_apply, speed5_apply, map_smul]
    congr 1
    exact ((act g).apply_symm_apply w).symm
  have h1 := Neumann.isHeatKernel_comp_chart e 0 hC hq
  rw [preimage_K5] at h1
  have h2 := h1.eq isCompact_K5 convex_K5 nonempty_interior isPosDef_speed5 hq ht hx hy
  simp only [Neumann.chart_apply, zero_add] at h2
  exact h2

theorem tv_act (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) (g : G) {x : E 5} (hx : x ∈ K5) :
    Body.tv K5 q t (act g x) = Body.tv K5 q t x := by
  rw [Body.tv, Body.tv, ← integral_act g fun y => |q t (act g x) y - 1|]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol isCompact_K5] with y hy
  rw [kernel_act hq ht g hx hy]

/-- The left side of the integral equation before the maximum: `(1/3840) ∫_F Σ_g |k_t(a, g y) - 1|`
for the uniform probability on the chamber. -/
def chamberTV (q : ℝ → E 5 → E 5 → ℝ) (t : ℝ) (a : E 5) : ℝ :=
  1 / 3840 * ∫ y, ∑ g : G, |q t a (act g y) - 1| ∂Body.vol F5

theorem continuousOn_abs (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) {a : E 5} (ha : a ∈ K5) :
    ContinuousOn (fun y => |q t a y - 1|) K5 :=
  ((hq.continuousOn_section ht ha).sub continuousOn_const).abs

/-- **The distance to equilibrium as an integral over the chamber.** -/
theorem tv_eq_chamber (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) {a : E 5} (ha : a ∈ K5) :
    Body.tv K5 q t a = chamberTV q t a := by
  have hc := continuousOn_abs hq ht ha
  have hi (g : G) : Integrable (fun y => |q t a (act g y) - 1|) (Body.vol F5) := by
    have h1 : IntegrableOn (fun y => |q t a (act g y) - 1|) F5 :=
      (hc.comp (act g).continuous.continuousOn fun y hy =>
        act_mem_K5 g (F5_subset hy)).integrableOn_compact isCompact_F5
    exact h1.smul_measure (ENNReal.inv_ne_top.2 fun h => volume_F5_pos.ne' (by
      rw [measureReal_def, h, ENNReal.toReal_zero]))
  rw [Body.tv, chamberTV, integral_finsetSum _ fun g _ => hi g,
    integral_K5 (hc.integrableOn_compact isCompact_K5), ← mul_assoc]
  norm_num

/-- **The worst distance is a maximum over the chamber.** -/
theorem exists_max (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) :
    ∃ a ∈ F5, IsMaxOn (chamberTV q t) F5 a ∧ Body.worstTV K5 q t = chamberTV q t a := by
  have hp := kernelProperties hq
  obtain ⟨x, hx, h1⟩ := Profile.exists_tv_eq isCompact_K5 nonempty_interior hq hp ht
  obtain ⟨g, a, ha, rfl⟩ := exists_act_mem_F5 hx
  have ha' := F5_subset ha
  rw [tv_act hq ht g ha', tv_eq_chamber hq ht ha'] at h1
  refine ⟨a, ha, fun b hb => ?_, h1.symm⟩
  change chamberTV q t b ≤ chamberTV q t a
  rw [h1, ← tv_eq_chamber hq ht (F5_subset hb)]
  exact Profile.tv_le_worstTV isCompact_K5 nonempty_interior hq hp ht (F5_subset hb)

/-- The maximum of `chamberTV` over the chamber, the left side of the integral equation. -/
def maxTV (q : ℝ → E 5 → E 5 → ℝ) (t : ℝ) : ℝ := sSup (chamberTV q t '' F5)

theorem worstTV_eq (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) :
    Body.worstTV K5 q t = maxTV q t := by
  obtain ⟨a, ha, h1, h2⟩ := exists_max hq ht
  rw [h2]
  exact (IsGreatest.csSup_eq ⟨mem_image_of_mem _ ha, by rintro _ ⟨b, hb, rfl⟩; exact h1 hb⟩).symm

/-- The supremum in `maxTV` is attained. -/
theorem isGreatest_maxTV (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) :
    IsGreatest (chamberTV q t '' F5) (maxTV q t) := by
  obtain ⟨a, ha, h1, h2⟩ := exists_max hq ht
  rw [← worstTV_eq hq ht, h2]
  exact ⟨mem_image_of_mem _ ha, by rintro _ ⟨b, hb, rfl⟩; exact h1 hb⟩

/-- The maximum decreases strictly from one to zero. -/
theorem maxTV_strict (hq : Body.IsHeatKernel K5 speed5 q) : StrictAntiOn (maxTV q) (Ioi 0) ∧
    Tendsto (maxTV q) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (maxTV q) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := Profile.strictProfile isCompact_K5 convex_K5 nonempty_interior hq
    (kernelProperties hq)
  refine ⟨h1.congr fun t ht => worstTV_eq hq ht, h2.congr' ?_, h3.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using worstTV_eq hq ht
  · filter_upwards [eventually_gt_atTop 0] with t ht using worstTV_eq hq ht

/-! ### The Rayleigh quotient -/

/-- The first positive eigenvalue is bounded by the Rayleigh quotient of a mean-zero function. -/
theorem rayleigh {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {β : ℕ → ℝ} {u : ℕ → V → ℝ}
    (hC : Body.IsPosDef C) (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : Body.IsSpectrum K C β u) {f : V → ℝ} {G : V → V} (hf : Body.HasWeakGrad K f G)
    (h0 : ∫ x, f x ∂Body.vol K = 0) :
    β 1 * ∫ x, f x ^ 2 ∂Body.vol K ≤ Body.form K C G G := by
  obtain ⟨e, h, -⟩ := Neumann.exists_l2_of_isSpectrum hC hs
  obtain ⟨v, h1, h2⟩ := Neumann.exists_sobolev hf
  have h3 := Neumann.poincare_of_l2Spectrum hK hc hi h (u := v) (by rw [integral_congr_ae h1, h0])
  have h4 : ‖Neumann.incl K v‖ ^ 2 = ∫ x, f x ^ 2 ∂Body.vol K := by
    rw [← real_inner_self_eq_norm_sq, Neumann.inner_L2 h1 h1]; simp only [sq]
  have h5 : (Neumann.bodyForm K hC).a v v = Body.form K C G G := by
    rw [Neumann.reflectedForm_eq_form]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  rwa [h4, h5] at h3

/-- **The gap is at most `(32/5)(189/10) = 3024/25`.** -/
theorem gap_le {β : ℕ → ℝ} {u : ℕ → E 5 → ℝ} (hs : Body.IsSpectrum K5 speed5 β u) :
    β 1 ≤ 3024 / 25 := by
  have := Body.isProbabilityMeasure_vol isCompact_K5 nonempty_interior
  have hd : ContDiff ℝ ∞ fun y : E 5 => y 0 := (EuclideanSpace.proj 0 : E 5 →L[ℝ] ℝ).contDiff
  have hg : ∇ (fun y : E 5 => y 0) = fun _ => EuclideanSpace.single 0 1 := by
    funext x
    refine ext_inner_right ℝ fun v => ?_
    have h1 : fderiv ℝ (fun y : E 5 => y 0) x = EuclideanSpace.proj 0 :=
      (EuclideanSpace.proj 0 : E 5 →L[ℝ] ℝ).fderiv
    rw [gradient, h1, InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_left]
    simp
  have h1 := Reflection.hasWeakGrad_of_contDiff isCompact_K5 nonempty_interior hd
  rw [hg] at h1
  have h2 := rayleigh isPosDef_speed5 isCompact_K5 convex_K5 nonempty_interior hs h1
    (integral_coord 0)
  rw [integral_coord_sq, Body.form] at h2
  simp only [speed5_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    PiLp.norm_single, integral_const, probReal_univ] at h2
  norm_num at h2
  linarith

/-! ### The integral equation -/

/-- **The integral equation has exactly one positive solution**: `max_{a ∈ F} (1/3840) ∫_F Σ_g
|k_t(a, g y) - 1| dν_F(y) = ε` for each `0 < ε < 1`. -/
theorem existsUnique_time (hq : Body.IsHeatKernel K5 speed5 q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃! τ, 0 < τ ∧ maxTV q τ = ε := by
  obtain ⟨a, b, c⟩ := maxTV_strict hq
  have hd : ContinuousOn (maxTV q) (Ioi 0) :=
    (Profile.continuousOn_worstTV isCompact_K5 nonempty_interior hq).congr
      fun t ht => (worstTV_eq hq ht).symm
  obtain ⟨τ, hτ, h⟩ := Profile.exists_eq hd b c ⟨h0, h1⟩
  exact ⟨τ, ⟨hτ, h⟩, fun s hs => a.injOn hs.1 hτ (hs.2.trans h.symm)⟩

/-- **The lower bound** `25 log 2 / 3024` for the solution at level `1/4`. -/
theorem lower_bound (hq : Body.IsHeatKernel K5 speed5 q) (ht : 0 < t) (h : maxTV q t = 1 / 4) :
    25 * Real.log 2 / 3024 ≤ t := by
  obtain ⟨β, u, hs⟩ := Neumann.exists_isSpectrum isPosDef_speed5 isCompact_K5 convex_K5
    nonempty_interior
  have h1 := Precision.worst_lower_body isCompact_K5 convex_K5 nonempty_interior isPosDef_speed5 hq
    (kernelProperties hq) hs ht
  rw [worstTV_eq hq ht, h] at h1
  have h2 := Precision.log_le_of_exp_le (by norm_num : (0 : ℝ) < 1 / 4) h1
  have h3 : Real.log (1 / (1 / 4)) = 2 * Real.log 2 := by
    rw [show (1 : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_right (gap_le hs) ht.le
  linarith

end ReflectedFiber.DesignHeat
