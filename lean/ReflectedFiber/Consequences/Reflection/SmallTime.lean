module

public import ReflectedFiber.Operators.Continuum
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The heat kernel at small times

* `IsGenPair K C f g`: `f ∈ H¹(K)` solves `⟨C ∇f, ∇v⟩ = -⟨g, v⟩` against all of `H¹(K)`. This is the
  weak form of "`div (C ∇ f) = g` with conormal reflection".
* `tendsto_heatOp`: the Feller property `P_t f x → f x`, also for `x` in the boundary.
* `hasDerivAt_heatOp`, `tendsto_heatOp_sub_div`: `d/dt P_t f x = P_t g x` for `t > 0`, and
  `(P_t f x - f x) / t → g x` as `t ↓ 0`, at every point of `K`.
* `tendsto_heatOp_local`: the same limit for a function which is only locally of this kind.

Everything here is a statement about the transition density `q`, not a formal computation.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Reflection

open Body Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}

/-- `f` is in the domain of the reflected generator and `g` is its image. -/
def IsGenPair (K : Set V) (C : V →L[ℝ] V) (f g : V → ℝ) : Prop :=
  ∃ G, HasWeakGrad K f G ∧ ∀ v Gv, HasWeakGrad K v Gv → form K C G Gv = -∫ x, g x * v x ∂vol K

theorem form_comm (hC : IsPosDef C) (G G' : V → V) : form K C G G' = form K C G' G :=
  integral_congr_ae (.of_forall fun x => by
    simp only
    rw [hC.symm, real_inner_comm])

theorem integrable_heatOp (hK : IsCompact K) (hi : (interior K).Nonempty)
    (hq : IsHeatKernel K C q) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) {f : V → ℝ}
    (hf : ContinuousOn f K) : Integrable (fun y => q t x y * f y) (vol K) :=
  memLp_one_iff_integrable.1
    (memLp_of_continuousOn hK hi ((hq.continuousOn_section ht hx).mul hf) 1)

/-- The Feller property, up to the boundary. -/
theorem tendsto_heatOp (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hq : IsHeatKernel K C q) {f : V → ℝ} (hf : ContinuousOn f K) {x : V}
    (hx : x ∈ K) : Tendsto (fun t => heatOp K q t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hB : NeumannKernel.IsBody K := ⟨hK, hc, hi⟩
  obtain ⟨s, hs⟩ := NeumannKernel.exists_rootInv hC
  have hI := NeumannKernel.uniformInitial_heat hB hC hs (Neumann.smoothDense hK hc hi)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hI f hf (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have h1 := Operators.heat_ae_eq_heatOp hK hc hi hC hq ht0 (hB.toL2_ae hf)
  have hcont : ContinuousOn (heatOp K q t f) K :=
    (hq.continuousOn_heatOp hK hi hf).comp (f := fun x => (t, x)) (by fun_prop)
      fun x hx => ⟨ht0, hx⟩
  have h2 : ∀ᵐ y ∂vol K, |heatOp K q t f y - f y| ≤ ε / 2 := by
    filter_upwards [ht, h1] with y hy hy'
    rw [← hy']
    exact hy
  have h3 := hB.le_of_ae_le (hcont.sub hf).abs continuousOn_const h2 hx
  rw [Real.dist_eq]
  exact h3.trans_lt (half_lt_self hε)

/-- The backward equation at positive times, pointwise on `K`. -/
theorem hasDerivAt_heatOp (hK : IsCompact K) (hC : IsPosDef C)
    (hq : IsHeatKernel K C q) (hp : KernelProperties K q) {f g : V → ℝ} (hfg : IsGenPair K C f g)
    {x : V} (hx : x ∈ K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatOp K q s f x) (heatOp K q t g x) t := by
  obtain ⟨Gf, hGf, hgen⟩ := hfg
  have h2 : 0 < t / 2 := half_pos ht
  obtain ⟨G, hG, hder⟩ := hq.weak (q (t / 2) x) (hq.continuousOn_section h2 hx)
  -- the solution started from a row of the kernel is a later row
  have hrow {s : ℝ} (hs : 0 < s) {y : V} (hy : y ∈ K) :
      heatOp K q s (q (t / 2) x) y = q (t / 2 + s) x y := by
    rw [← hp.comp _ h2 _ hs x hx y hy]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with z hz
    rw [hp.symm s hs y hy z hz, mul_comm]
  have hint {s : ℝ} (hs : 0 < s) (φ : V → ℝ) :
      ∫ y, heatOp K q s (q (t / 2) x) y * φ y ∂vol K = heatOp K q (t / 2 + s) φ x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with y hy
    rw [hrow hs hy]
  have hd := hder f Gf hGf (t / 2) h2
  rw [form_comm hC, hgen _ _ (hG _ h2), neg_neg] at hd
  have e : ∫ y, g y * heatOp K q (t / 2) (q (t / 2) x) y ∂vol K = heatOp K q t g x := by
    simp only [mul_comm (g _)]
    rw [hint h2, add_halves]
  rw [e] at hd
  have hd' : HasDerivAt (fun s => ∫ y, heatOp K q (s - t / 2) (q (t / 2) x) y * f y ∂vol K)
      (heatOp K q t g x) t := by
    have hd2 : HasDerivAt (fun s => ∫ y, heatOp K q s (q (t / 2) x) y * f y ∂vol K)
        (heatOp K q t g x) (t - t / 2) := by rwa [sub_half]
    exact hd2.comp_sub_const t (t / 2)
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  rw [hint (sub_pos.2 hs), add_sub_cancel]

/-- **The generator at time zero**, at every point of `K` including the boundary. -/
theorem tendsto_heatOp_sub_div (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hq : IsHeatKernel K C q) (hp : KernelProperties K q) {f g : V → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (hfg : IsGenPair K C f g) {x : V}
    (hx : x ∈ K) :
    Tendsto (fun t => (heatOp K q t f x - f x) / t) (𝓝[>] 0) (𝓝 (g x)) := by
  let φ : ℝ → ℝ := fun t => if 0 < t then heatOp K q t f x else f x
  have hφ {t : ℝ} (ht : 0 < t) : φ t = heatOp K q t f x := ite_eq_left ht
  have hφ0 : φ 0 = f x := ite_eq_right (lt_irrefl _)
  have hd {t : ℝ} (ht : 0 < t) : HasDerivAt φ (heatOp K q t g x) t := by
    refine (hasDerivAt_heatOp hK hC hq hp hfg hx ht).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs using hφ hs
  have h : HasDerivWithinAt φ (g x) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun t ht => (hd ht).differentiableAt.differentiableWithinAt) ?_ self_mem_nhdsWithin ?_
    · rw [ContinuousWithinAt, hφ0]
      exact (tendsto_heatOp hK hc hi hC hq hf hx).congr'
        (eventually_mem_nhdsWithin.mono fun t ht => (hφ ht).symm)
    · exact (tendsto_heatOp hK hc hi hC hq hg hx).congr'
        (eventually_mem_nhdsWithin.mono fun t ht => (hd ht).deriv.symm)
  have h' := (hasDerivWithinAt_iff_tendsto_slope' (fun h => lt_irrefl _ h)).1 (h.mono Ioi_subset_Ici_self)
  refine h'.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  rw [slope_def_field, hφ ht, hφ0, sub_zero]

/-- The probability of being away from `x` is `o(t)`, tested with a cutoff `χ` equal to one near
`x`. -/
theorem tendsto_heatOp_one_sub (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hq : IsHeatKernel K C q) (hp : KernelProperties K q) {χ g : V → ℝ}
    (hχ : ContinuousOn χ K) (hg : ContinuousOn g K) (hχg : IsGenPair K C χ g) {x : V}
    (hx : x ∈ K) (h1 : χ x = 1) (h0 : g x = 0) :
    Tendsto (fun t => heatOp K q t (fun y => 1 - χ y) x / t) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_heatOp_sub_div hK hc hi hC hq hp hχ hg hχg hx).neg
  rw [h0, neg_zero] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  have e : heatOp K q t (fun y => 1 - χ y) x = 1 - heatOp K q t χ x := by
    have i : ∫ y, (q t x y - q t x y * χ y) ∂vol K =
        ∫ y, q t x y ∂vol K - ∫ y, q t x y * χ y ∂vol K :=
      integral_sub (memLp_one_iff_integrable.1
        (memLp_of_continuousOn hK hi (hq.continuousOn_section ht hx) 1))
        (integrable_heatOp hK hi hq ht hx hχ)
    rw [hp.mass t ht x hx] at i
    exact Eq.trans (integral_congr_ae (.of_forall fun y => by simp only; ring)) i
  simp only [e, h1]
  ring

/-- **Localization.** If `χ` is a cutoff at `x` and `f χ` is in the domain of the generator with image
`g`, then `(P_t f x - f x) / t → g x`. -/
theorem tendsto_heatOp_local (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (hq : IsHeatKernel K C q) (hp : KernelProperties K q) {f χ g g' : V → ℝ}
    (hf : ContinuousOn f K) (hχ : ContinuousOn χ K) (hχ1 : ∀ y ∈ K, χ y ≤ 1)
    (hg : ContinuousOn g K) (hg' : ContinuousOn g' K)
    (hfg : IsGenPair K C (fun y => f y * χ y) g) (hχg : IsGenPair K C χ g') {x : V} (hx : x ∈ K)
    (h1 : χ x = 1) (h0 : g' x = 0) :
    Tendsto (fun t => (heatOp K q t f x - f x) / t) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have a : Tendsto (fun t => (heatOp K q t (fun y => f y * χ y) x - f x * χ x) / t) (𝓝[>] 0)
      (𝓝 (g x)) := tendsto_heatOp_sub_div hK hc hi hC hq hp (hf.mul hχ) hg hfg hx
  have b := (tendsto_heatOp_one_sub hK hc hi hC hq hp hχ hg' hχg hx h1 h0).const_mul M
  rw [mul_zero] at b
  have c : Tendsto (fun t => heatOp K q t (fun y => f y * (1 - χ y)) x / t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_) b
    rw [norm_div, Real.norm_of_nonneg ht.le, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have i := integrable_heatOp hK hi hq ht hx (continuousOn_const.sub hχ : ContinuousOn
      (fun y => 1 - χ y) K)
    rw [heatOp, heatOp, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i.const_mul M) ?_
    filter_upwards [ae_mem_vol hK] with y hy
    have hq0 := (hp.pos t ht x hx y hy).le
    have h2 : 0 ≤ 1 - χ y := sub_nonneg.2 (hχ1 y hy)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hq0, Real.norm_of_nonneg h2]
    calc q t x y * (‖f y‖ * (1 - χ y)) ≤ q t x y * (M * (1 - χ y)) := by
          gcongr; exact hM y hy
      _ = _ := by ring
  have d := a.add c
  rw [add_zero] at d
  refine d.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  have e : heatOp K q t f x = heatOp K q t (fun y => f y * χ y) x +
      heatOp K q t (fun y => f y * (1 - χ y)) x := by
    have i : ∫ y, (q t x y * (f y * χ y) + q t x y * (f y * (1 - χ y))) ∂vol K =
        ∫ y, q t x y * (f y * χ y) ∂vol K + ∫ y, q t x y * (f y * (1 - χ y)) ∂vol K :=
      integral_add (integrable_heatOp hK hi hq ht hx (hf.mul hχ))
        (integrable_heatOp hK hi hq ht hx (hf.mul (continuousOn_const.sub hχ)))
    exact Eq.trans (integral_congr_ae (.of_forall fun y => by simp only; ring)) i
  simp only [e, h1]
  ring

end ReflectedFiber.Reflection
