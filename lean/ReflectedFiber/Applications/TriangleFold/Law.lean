module

public import ReflectedFiber.Applications.TriangleFold.Heat

/-!
# The vertex equality for probability measures

`torusLaw t` and `triLaw q t x` are the laws at time `t` of the torus diffusion from zero and of
reflected diffusion from `x`. `dTV μ ν` is the supremum of `|μ A - ν A|` over measurable sets.

* `map_torusLaw`: folding maps the law of the torus diffusion from zero to that of reflected diffusion
  from the vertex.
* `dTV_triLaw`: `Body.tv` is the distance `dTV` to equilibrium, from every starting point.
* `dTV_vertex`: the distances of the two laws to equilibrium are equal.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set
open scoped RealInnerProductSpace

/-- Total variation distance between measures: the supremum of the differences on events. -/
def dTV {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  ⨆ A : {A : Set X // MeasurableSet A}, |μ.real A - ν.real A|

/-- For a density `f` of mean one the supremum is half of the `L¹` distance to one. -/
theorem dTV_withDensity {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (h0 : 0 ≤ᵐ[μ] f) (h1 : ∫ x, f x ∂μ = 1) :
    dTV (μ.withDensity fun x => ENNReal.ofReal (f x)) μ = 1 / 2 * ∫ x, |f x - 1| ∂μ := by
  have hi : Integrable (fun x => f x - 1) μ := hf.sub (integrable_const 1)
  have hz : ∫ x, (f x - 1) ∂μ = 0 := by
    rw [integral_sub hf (integrable_const 1), h1]; simp
  have hA (A : Set X) (hA : MeasurableSet A) :
      (μ.withDensity fun x => ENNReal.ofReal (f x)).real A - μ.real A = ∫ x in A, (f x - 1) ∂μ := by
    rw [integral_sub hf.integrableOn (integrable_const 1).integrableOn, measureReal_def,
      withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0)
        hf.aestronglyMeasurable.restrict]
    simp
  have hle (A : Set X) (hA' : MeasurableSet A) :
      |∫ x in A, (f x - 1) ∂μ| ≤ 1 / 2 * ∫ x, |f x - 1| ∂μ := by
    have a := integral_add_compl hA' hi
    have b := integral_add_compl hA' hi.abs
    have c : |∫ x in A, (f x - 1) ∂μ| ≤ ∫ x in A, |f x - 1| ∂μ := abs_integral_le_integral_abs
    have d : |∫ x in Aᶜ, (f x - 1) ∂μ| ≤ ∫ x in Aᶜ, |f x - 1| ∂μ := abs_integral_le_integral_abs
    rw [hz] at a
    rw [show ∫ x in Aᶜ, (f x - 1) ∂μ = -∫ x in A, (f x - 1) ∂μ by linarith, abs_neg] at d
    linarith
  have hne : Nonempty {A : Set X // MeasurableSet A} := ⟨⟨∅, .empty⟩⟩
  refine le_antisymm (ciSup_le fun A => ?_) ?_
  · rw [hA _ A.2]; exact hle _ A.2
  · -- the supremum is attained where the density exceeds one
    obtain ⟨g, hg, hfg⟩ := hi.aestronglyMeasurable
    have hm : MeasurableSet {x | 0 ≤ g x} := measurableSet_le measurable_const hg.measurable
    refine le_trans (le_of_eq ?_) (le_ciSup (f := fun A : {A : Set X // MeasurableSet A} =>
      |(μ.withDensity fun x => ENNReal.ofReal (f x)).real A - μ.real A|)
      ⟨_, by rintro _ ⟨A, rfl⟩; dsimp only; rw [hA _ A.2]; exact hle _ A.2⟩ ⟨_, hm⟩)
    dsimp only
    rw [hA _ hm]
    have a := integral_add_compl hm hi
    have b := integral_add_compl hm hi.abs
    have c : ∫ x in {x | 0 ≤ g x}, |f x - 1| ∂μ = ∫ x in {x | 0 ≤ g x}, (f x - 1) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfg, ae_restrict_mem hm] with x h2 h3
      rw [abs_of_nonneg (h2 ▸ h3)]
    have d : ∫ x in {x | 0 ≤ g x}ᶜ, |f x - 1| ∂μ = -∫ x in {x | 0 ≤ g x}ᶜ, (f x - 1) ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfg, ae_restrict_mem hm.compl] with x h2 h3
      have h3 : ¬0 ≤ g x := h3
      rw [abs_of_neg (h2 ▸ not_le.1 h3)]
    have e : 0 ≤ ∫ x in {x | 0 ≤ g x}, (f x - 1) ∂μ := by
      rw [← c]; exact integral_nonneg fun x => abs_nonneg _
    rw [abs_of_nonneg e]
    linarith

variable {q : ℝ → V → V → ℝ} {t : ℝ}

/-- The probability area of the torus in the coordinates of its periods. -/
def torusArea : Measure P := volume.restrict (Set.Icc (0 : P) (1, 1))

instance : IsProbabilityMeasure torusArea :=
  ⟨by rw [torusArea, Measure.restrict_apply_univ, squareArea]⟩

/-- The law of the torus diffusion from zero. -/
def torusLaw (t : ℝ) : Measure P :=
  torusArea.withDensity fun u => ENNReal.ofReal (kernel t (period u))

/-- The law of reflected diffusion on the triangle from `x`. -/
def triLaw (q : ℝ → V → V → ℝ) (t : ℝ) (x : V) : Measure V :=
  (Body.vol tri).withDensity fun y => ENNReal.ofReal (q t x y)

theorem kernel_fold (t : ℝ) (p : P) : kernel t (fold p) = kernel t p := by
  have h := eq_of_invariant (kernel_periodic t) (invariantS t) (invariantT t) p
  exact h.symm

/-- **Folding maps the torus law from zero to the reflected law from the vertex.** -/
theorem map_torusLaw (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    (torusLaw t).map foldTorus = triLaw q t 0 := by
  have hk : Measurable fun x => ENNReal.ofReal (kernel t (embed.symm x)) :=
    ((continuous_kernel ht).comp embed.symm.continuous).measurable.ennreal_ofReal
  have h1 : triLaw q t 0 =
      (Body.vol tri).withDensity fun x => ENNReal.ofReal (kernel t (embed.symm x)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy
    rw [heatKernel_vertex hq ht hy]
  rw [h1, ← measurePreserving_fold.map_eq]
  ext s hs
  have hm := continuous_foldTorus.measurable
  rw [Measure.map_apply hm hs, torusLaw, torusArea, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, Measure.restrict_map hm hs, lintegral_map hk hm]
  refine lintegral_congr fun u => ?_
  rw [foldTorus, ContinuousLinearEquiv.symm_apply_apply, kernel_fold]

theorem isProbabilityMeasure_triLaw (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {x : V}
    (hx : x ∈ tri) : IsProbabilityMeasure (triLaw q t x) := by
  have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
  have hp := NeumannKernel.kernelProperties_heatKernel isCompact_tri convex_tri
    nonempty_interior_tri isPosDef_speed hq
  have hi : Integrable (q t x) (Body.vol tri) := (Body.memLp_of_continuousOn isCompact_tri
    nonempty_interior_tri (hq.continuousOn_section ht hx) 1).integrable le_rfl
  refine ⟨?_⟩
  rw [triLaw, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi, hp.mass t ht x hx, ENNReal.ofReal_one]
  filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy using (hp.pos t ht x hx y hy).le

/-- `Body.tv` is the distance to equilibrium of the law, as a supremum over events. -/
theorem dTV_triLaw (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {x : V} (hx : x ∈ tri) :
    dTV (triLaw q t x) (Body.vol tri) = Body.tv tri q t x := by
  have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
  have hp := NeumannKernel.kernelProperties_heatKernel isCompact_tri convex_tri
    nonempty_interior_tri isPosDef_speed hq
  have hi : Integrable (q t x) (Body.vol tri) := (Body.memLp_of_continuousOn isCompact_tri
    nonempty_interior_tri (hq.continuousOn_section ht hx) 1).integrable le_rfl
  exact dTV_withDensity hi (by
    filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy using (hp.pos t ht x hx y hy).le)
    (hp.mass t ht x hx)

theorem kernel_pos (ht : 0 < t) (p : P) : 0 < kernel t p := by
  obtain ⟨q, hq, hp⟩ := exists_heatKernel
  rw [← kernel_fold]
  have h := heatKernel_vertex hq ht (embed_mem_tri.2 (fold_mem p))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact hp.pos t ht 0 zero_mem_tri _ (embed_mem_tri.2 (fold_mem p))

theorem integral_kernel (ht : 0 < t) : ∫ u, kernel t (period u) ∂torusArea = 1 := by
  obtain ⟨q, hq, hp⟩ := exists_heatKernel
  have h := integral_torus_eq_tri (kernel_periodic t)
    ((continuous_kernel ht).continuousOn.integrableOn_compact isCompact_hexP)
  rw [torusArea, h, ← hp.mass t ht 0 zero_mem_tri]
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy
  rw [heatKernel_vertex hq ht hy, (vertex t _).2]

theorem dTV_torusLaw (ht : 0 < t) : dTV (torusLaw t) torusArea = tv (kernel t) := by
  have hc : Continuous fun u => kernel t (period u) :=
    (continuous_kernel ht).comp periodEquiv.continuous
  have hi : Integrable (fun u => kernel t (period u)) torusArea :=
    hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [torusLaw, dTV_withDensity hi
    (.of_forall fun u => (kernel_pos ht _).le) (integral_kernel ht), tv, torusArea,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  ring

/-- **Equality in the TV comparison at the vertex**, for the laws as probability measures. -/
theorem dTV_vertex (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    dTV (triLaw q t 0) (Body.vol tri) = dTV (torusLaw t) torusArea := by
  rw [dTV_triLaw hq ht zero_mem_tri, tv_vertex hq ht, dTV_torusLaw ht]

end ReflectedFiber.TriangleFold
