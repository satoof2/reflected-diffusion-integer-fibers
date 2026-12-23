module

public import ReflectedFiber.Core
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The propositions of Chapters 4 and 6

This file fixes the types shared by the proofs of Theorems A, B and C and states the theorems and
the intermediate results between the modules of the project.

**A `def … : Prop` in this file is a statement, not a result.** Nothing here asserts that
`TheoremA`, `TheoremB`, `TheoremC` or a proposition of the namespace `Contract` holds. The only
results are the declarations marked `theorem`; they check that the definitions say what they should.

## Contents

* `Body`: a body `K` in a finite-dimensional real inner product space `V` with a coefficient `C`:
  normalized volume, weak gradients, the heat kernel of `div (C ∇)` with conormal reflection, total
  variation, the spectrum and the law of reflected diffusion.
* `MoveData.P`, `FiberFamily.*`: the walk, its density, total variation, mixing time, energy,
  eigenvalues, spectral kernels and the law of the interpolated path.
* `BoundedLabels`, `IsEffective`: the subsequence and the matrix of Theorem A.
* `TheoremA`, `TheoremB`, `TheoremC`, `MainTheorem`.
* `Contract`: intermediate statements, and the consequences drawn in Chapter 6.

## Conventions

* `L = F.scale k`. "For large `L`" is `∀ᶠ k in atTop`. Suprema tending to zero are written in the
  form `∀ ε > 0, ∀ᶠ k in atTop, ∀ …, |…| < ε`, so that no boundedness is presupposed.
* Limit objects are characterized by predicates and not constructed here. A theorem about such an
  object asserts that it exists and that the conclusion holds for *every* object satisfying the
  predicate, so it is neither vacuous nor dependent on a choice.
* Functions on `K` are functions on `V` whose values outside `K` are irrelevant: `Body.vol K` does
  not charge the complement of `K`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber

/-! ### Reflected diffusion on a body -/

namespace Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Normalized volume `ν` on `K`. Volume is Lebesgue measure of the space `V` itself. -/
noncomputable def vol (K : Set V) : Measure V := ProbabilityTheory.cond volume K

/-- A symmetric positive definite coefficient. -/
structure IsPosDef (C : V →L[ℝ] V) : Prop where
  symm : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫
  pos : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫

open scoped ContDiff in
/-- `f ∈ H¹(K)` with weak gradient `G`. Test functions have compact support in the interior, so
nothing is required of `f` at the boundary. -/
structure HasWeakGrad (K : Set V) (f : V → ℝ) (G : V → V) : Prop where
  memLp : MemLp f 2 (vol K)
  memLp_grad : MemLp G 2 (vol K)
  integral_eq : ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior K →
    ∀ w, ∫ x, f x * fderiv ℝ φ x w ∂vol K = -∫ x, φ x * ⟪G x, w⟫ ∂vol K

/-- The limiting form `∫_K ∇fᵀ C ∇g dν` in terms of the gradients. -/
noncomputable def form (K : Set V) (C : V →L[ℝ] V) (G G' : V → V) : ℝ :=
  ∫ x, ⟪C (G x), G' x⟫ ∂vol K

/-- The operator with kernel `q t` relative to `ν`. -/
noncomputable def heatOp (K : Set V) (q : ℝ → V → V → ℝ) (t : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∫ y, q t x y * f y ∂vol K

/-- `q` is the heat kernel relative to `ν` of `div (C ∇)` on `K` with conormal reflection: it is
continuous up to the boundary, `u t = heatOp K q t f` lies in `H¹(K)`, solves
`d/dt ⟨u, v⟩ = -∫ ∇uᵀ C ∇v dν` and has initial value `f`. The test functions `v` range over all of
`H¹(K)`, with arbitrary boundary traces; this is the conormal condition. Values of `q` at `t ≤ 0` or
outside `K` are irrelevant. The kernel is unique, see `IsHeatKernel.eq`. -/
structure IsHeatKernel (K : Set V) (C : V →L[ℝ] V) (q : ℝ → V → V → ℝ) : Prop where
  continuousOn : ContinuousOn (fun a : ℝ × V × V => q a.1 a.2.1 a.2.2) (Ioi 0 ×ˢ K ×ˢ K)
  weak : ∀ f, ContinuousOn f K → ∃ G : ℝ → V → V,
    (∀ t, 0 < t → HasWeakGrad K (heatOp K q t f) (G t)) ∧
    ∀ v Gv, HasWeakGrad K v Gv → ∀ t, 0 < t →
      HasDerivAt (fun s => ∫ x, heatOp K q s f x * v x ∂vol K) (-form K C (G t) Gv) t
  initial : ∀ f, ContinuousOn f K →
    Tendsto (fun t => ∫ x, (heatOp K q t f x - f x) ^ 2 ∂vol K) (𝓝[>] 0) (𝓝 0)

/-- Total variation distance to equilibrium at time `t` from `x`. -/
noncomputable def tv (K : Set V) (q : ℝ → V → V → ℝ) (t : ℝ) (x : V) : ℝ :=
  1 / 2 * ∫ y, |q t x y - 1| ∂vol K

/-- The worst distance over the starting points in `K`. -/
noncomputable def worstTV (K : Set V) (q : ℝ → V → V → ℝ) (t : ℝ) : ℝ := ⨆ x : K, tv K q t x

/-- The mixing time from `x`. At time zero the distance is one, so only `t > 0` is relevant. -/
noncomputable def mixTimeFrom (K : Set V) (q : ℝ → V → V → ℝ) (x : V) (ε : ℝ) : ℝ :=
  sInf {t | 0 < t ∧ tv K q t x ≤ ε}

/-- The worst-case mixing time `τ_C ε`. -/
noncomputable def mixTime (K : Set V) (q : ℝ → V → V → ℝ) (ε : ℝ) : ℝ :=
  sInf {t | 0 < t ∧ worstTV K q t ≤ ε}

/-- `β 0 ≤ β 1 ≤ …` are the eigenvalues of `-div (C ∇)` with conormal reflection, repeated with
multiplicity, and `u i` are continuous eigenfunctions forming a complete orthonormal system. -/
structure IsSpectrum (K : Set V) (C : V →L[ℝ] V) (β : ℕ → ℝ) (u : ℕ → V → ℝ) : Prop where
  mono : Monotone β
  tendsto : Tendsto β atTop atTop
  continuousOn : ∀ i, ContinuousOn (u i) K
  eigen : ∀ i, ∃ G, HasWeakGrad K (u i) G ∧ ∀ v Gv, HasWeakGrad K v Gv →
    form K C G Gv = β i * ∫ x, u i x * v x ∂vol K
  orthonormal : ∀ i j, ∫ x, u i x * u j x ∂vol K = if i = j then 1 else 0
  complete : ∀ f, MemLp f 2 (vol K) → (∀ i, ∫ x, f x * u i x ∂vol K = 0) → f =ᵐ[vol K] 0

/-- The kernel relative to `ν` of the projection onto the eigenspaces with eigenvalue in `(a, b)`.
The sum is finite because `β → ∞`. -/
noncomputable def clusterKernel (β : ℕ → ℝ) (u : ℕ → V → ℝ) (a b : ℝ) (x y : V) : ℝ :=
  ∑ᶠ (i : ℕ) (_ : a < β i ∧ β i < b), u i x * u i y

/-- The product of the observations `f₁, f₂, …` of a path at the times `s + h₁`, `s + h₁ + h₂`, …
for a list of pairs `(hᵢ, fᵢ)`. -/
noncomputable def pathObs {T : ℝ} (hT : 0 ≤ T) (ω : C(Icc 0 T, V)) :
    ℝ → List (ℝ × (V → ℝ)) → ℝ
  | _, [] => 1
  | s, a :: l => a.2 (ω (projIcc 0 T hT (s + a.1))) * pathObs hT ω (s + a.1) l

/-- The expectation of the same product for the Markov process with transition density `q`
started at `x`. -/
noncomputable def chainExp (K : Set V) (q : ℝ → V → V → ℝ) : V → List (ℝ × (V → ℝ)) → ℝ
  | _, [] => 1
  | x, a :: l => ∫ y, q a.1 x y * (a.2 y * chainExp K q y l) ∂vol K

/-- `Q` is the law on `[0, T]` of reflected diffusion from `x`: paths start at `x`, stay in `K` and
have the finite-dimensional distributions of the kernel `q`. -/
structure IsReflectedLaw (K : Set V) (q : ℝ → V → V → ℝ) {T : ℝ} (hT : 0 ≤ T) (x : V)
    (Q : Measure C(Icc 0 T, V)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  start : ∀ᵐ ω ∂Q, ω ⟨0, left_mem_Icc.2 hT⟩ = x
  mem : ∀ᵐ ω ∂Q, ∀ t, ω t ∈ K
  fdd : ∀ l : List (ℝ × (V → ℝ)), (∀ a ∈ l, 0 < a.1 ∧ Continuous a.2) →
    (l.map Prod.fst).sum ≤ T → ∫ ω, pathObs hT ω 0 l ∂Q = chainExp K q x l

/-! #### Uniqueness of the heat kernel -/

/-- Normalized volume of a compact body is a probability measure. -/
theorem isProbabilityMeasure_vol {K : Set V} (hK : IsCompact K) (hi : (interior K).Nonempty) :
    IsProbabilityMeasure (vol K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (Measure.measure_pos_of_nonempty_interior _ hi).ne' hK.measure_lt_top.ne

theorem ae_mem_vol {K : Set V} (hK : IsCompact K) : ∀ᵐ x ∂vol K, x ∈ K :=
  ProbabilityTheory.ae_cond_mem hK.measurableSet

/-- Continuous functions on a convex body that agree almost everywhere agree. -/
theorem eqOn_of_ae_eq_vol {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {f g : V → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : f =ᵐ[vol K] g) : EqOn f g K := by
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hf hg ?_
  · have h0 : (volume K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hK.measure_lt_top.ne
    exact (Measure.absolutelyContinuous_smul h0).ae_eq h
  · rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure

theorem memLp_of_continuousOn {K : Set V} (hK : IsCompact K) (hi : (interior K).Nonempty)
    {f : V → ℝ} (hf : ContinuousOn f K) (p : ENNReal) : MemLp f p (vol K) := by
  have := isProbabilityMeasure_vol hK hi
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ?_ B ((ae_mem_vol hK).mono hB)
  exact (hf.aestronglyMeasurable hK.measurableSet).mono_ac
    Measure.smul_absolutelyContinuous

theorem IsHeatKernel.continuousOn_section {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
    (h : IsHeatKernel K C q) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) :
    ContinuousOn (q t x) K :=
  h.continuousOn.comp (f := fun y => (t, x, y)) (by fun_prop) fun _ hy => ⟨ht, hx, hy⟩

theorem IsHeatKernel.continuousOn_heatOp {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
    (h : IsHeatKernel K C q) (hK : IsCompact K) (hi : (interior K).Nonempty) {f : V → ℝ}
    (hf : ContinuousOn f K) :
    ContinuousOn (fun a : ℝ × V => heatOp K q a.1 f a.2) (Ioi 0 ×ˢ K) := by
  have := isProbabilityMeasure_vol hK hi
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht : 0 < t := ht
  have hc : IsCompact (Icc (t / 2) (t + 1) ×ˢ K ×ˢ K) := isCompact_Icc.prod (hK.prod hK)
  have hsub : Icc (t / 2) (t + 1) ×ˢ K ×ˢ K ⊆ Ioi (0 : ℝ) ×ˢ K ×ˢ K :=
    prod_mono (fun s hs => (half_pos ht).trans_le hs.1) subset_rfl
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (h.continuousOn.mono hsub)
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hf
  have hN : ∀ᶠ a in 𝓝[Ioi 0 ×ˢ K] (t, x), a ∈ Icc (t / 2) (t + 1) ×ˢ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.tendsto (t, x)).eventually (Icc_mem_nhds (half_lt_self ht) (lt_add_one t)))]
      with a ha ha' using ⟨ha', ha.2⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B * B') ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (memLp_of_continuousOn hK hi ((h.continuousOn_section ha.1 ha.2).mul hf) 1).aestronglyMeasurable
  · filter_upwards [hN] with a ha
    filter_upwards [ae_mem_vol hK] with y hy
    rw [norm_mul]
    exact mul_le_mul (hB (a.1, a.2, y) ⟨ha.1, ha.2, hy⟩) (hB' y hy) (norm_nonneg _)
      ((norm_nonneg _).trans (hB (a.1, a.2, y) ⟨ha.1, ha.2, hy⟩))
  · filter_upwards [ae_mem_vol hK] with y hy
    refine Tendsto.mul_const _ ?_
    have hm : MapsTo (fun a : ℝ × V => (a.1, a.2, y)) (Ioi 0 ×ˢ K) (Ioi 0 ×ˢ K ×ˢ K) :=
      fun a ha => ⟨ha.1, ha.2, hy⟩
    exact h.continuousOn.comp (by fun_prop) hm (t, x) ⟨ht, hx⟩

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem integrable_inner_of_memLp {μ : Measure V} {f g : V → V} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun _ => norm_inner_le_norm _ _)

/-- **The heat kernel is unique.** The proof is the energy estimate: the squared norm of the
difference of two solutions does not increase and tends to zero at time zero. -/
theorem IsHeatKernel.eq {K : Set V} {C : V →L[ℝ] V} {q q' : ℝ → V → V → ℝ}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (h' : IsHeatKernel K C q') {t : ℝ} (ht : 0 < t) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) : q t x y = q' t x y := by
  have := isProbabilityMeasure_vol hK hi
  -- the two solutions with initial value `f` agree
  have key : ∀ f, ContinuousOn f K → ∀ t, 0 < t → ∀ x ∈ K,
      heatOp K q t f x = heatOp K q' t f x := by
    intro f hf T hT
    obtain ⟨G, hG, hder⟩ := h.weak f hf
    obtain ⟨G', hG', hder'⟩ := h'.weak f hf
    have hu := h.continuousOn_heatOp hK hi hf
    have hu' := h'.continuousOn_heatOp hK hi hf
    set w : ℝ → V → ℝ := fun s x => heatOp K q s f x - heatOp K q' s f x with hw
    have hwc : ContinuousOn (fun a : ℝ × V => w a.1 a.2) (Ioi 0 ×ˢ K) := hu.sub hu'
    have hwL (s : ℝ) (hs : 0 < s) : MemLp (w s) 2 (vol K) := (hG s hs).memLp.sub (hG' s hs).memLp
    have hwG (s : ℝ) (hs : 0 < s) : HasWeakGrad K (w s) (fun x => G s x - G' s x) := by
      refine ⟨hwL s hs, (hG s hs).memLp_grad.sub (hG' s hs).memLp_grad, fun φ h1 h2 h3 v => ?_⟩
      have hφ1 : MemLp φ 2 (vol K) := memLp_of_continuousOn hK hi h1.continuous.continuousOn 2
      have hφ2 : MemLp (fun x => fderiv ℝ φ x v) 2 (vol K) :=
        memLp_of_continuousOn hK hi
          ((h1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn 2
      have i1 := (hG s hs).memLp.integrable_mul hφ2
      have i2 := (hG' s hs).memLp.integrable_mul hφ2
      have j1 := hφ1.integrable_mul ((hG s hs).memLp_grad.inner_const v)
      have j2 := hφ1.integrable_mul ((hG' s hs).memLp_grad.inner_const v)
      have e1 := (hG s hs).integral_eq φ h1 h2 h3 v
      have e2 := (hG' s hs).integral_eq φ h1 h2 h3 v
      simp only [hw, sub_mul, inner_sub_left, mul_sub]
      refine (integral_sub i1 i2).trans ?_
      refine Eq.trans ?_ (congrArg Neg.neg (integral_sub j1 j2)).symm
      simp only [Pi.mul_apply]
      rw [e1, e2]
      ring
    set N : ℝ → ℝ := fun s => ∫ x, w s x ^ 2 ∂vol K with hN
    have hNc : ContinuousOn N (Ioi 0) := by
      intro s hs
      have hs : 0 < s := hs
      have hcc : IsCompact (Icc (s / 2) (s + 1) ×ˢ K) := isCompact_Icc.prod hK
      obtain ⟨B, hB⟩ := hcc.exists_bound_of_continuousOn
        (hwc.mono (prod_mono (fun r hr => (half_pos hs).trans_le hr.1) subset_rfl))
      refine ContinuousAt.continuousWithinAt ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ 2) ?_ ?_
        (integrable_const _) ?_
      · filter_upwards [lt_mem_nhds hs] with r hr using (hwL r hr).aestronglyMeasurable.pow 2
      · filter_upwards [Icc_mem_nhds (half_lt_self hs) (lt_add_one s)] with r hr
        filter_upwards [ae_mem_vol hK] with x hx
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB (r, x) ⟨hr, hx⟩) 2
      · filter_upwards [ae_mem_vol hK] with x hx
        refine Tendsto.pow ?_ 2
        have := hwc.comp (f := fun r => (r, x)) (s := Ioi 0) (by fun_prop) fun r hr => ⟨hr, hx⟩
        exact (this.continuousAt (Ioi_mem_nhds hs)).tendsto
    -- the squared norm does not increase
    have hmono (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) : N T ≤ N r := by
      have hslope : ∀ s ∈ Ico 0 (T - r), ∀ ρ, (0 : ℝ) < ρ →
          ∃ᶠ z in 𝓝[>] s, slope (fun s => -N (T - s)) s z < ρ := by
        intro s hs ρ hρ
        have hpos : 0 < T - s := by linarith [hs.2]
        set v := w (T - s)
        have hd : HasDerivAt (fun r => ∫ x, w r x * v x ∂vol K)
            (-form K C (fun x => G (T - s) x - G' (T - s) x)
              (fun x => G (T - s) x - G' (T - s) x)) (T - s) := by
          have hv := hwG (T - s) hpos
          have d := (hder v _ hv (T - s) hpos).sub (hder' v _ hv (T - s) hpos)
          have e : -form K C (fun x => G (T - s) x - G' (T - s) x)
              (fun x => G (T - s) x - G' (T - s) x) =
              -form K C (G (T - s)) (fun x => G (T - s) x - G' (T - s) x) -
                -form K C (G' (T - s)) (fun x => G (T - s) x - G' (T - s) x) := by
            have a1 := integrable_inner_of_memLp
              ((hG _ hpos).memLp_grad.continuousLinearMap_comp C) hv.memLp_grad
            have a2 := integrable_inner_of_memLp
              ((hG' _ hpos).memLp_grad.continuousLinearMap_comp C) hv.memLp_grad
            have a3 : form K C (fun x => G (T - s) x - G' (T - s) x)
                (fun x => G (T - s) x - G' (T - s) x) =
                form K C (G (T - s)) (fun x => G (T - s) x - G' (T - s) x) -
                  form K C (G' (T - s)) (fun x => G (T - s) x - G' (T - s) x) := by
              refine Eq.trans ?_ (integral_sub a1 a2)
              exact integral_congr_ae (.of_forall fun x => by simp only [map_sub, inner_sub_left])
            rw [a3]
            ring
          rw [e]
          refine d.congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hpos] with r hr
          simp only [hw, sub_mul]
          exact integral_sub ((hG r hr).memLp.integrable_mul (hwL _ hpos))
            ((hG' r hr).memLp.integrable_mul (hwL _ hpos))
        have hneg : -form K C (fun x => G (T - s) x - G' (T - s) x)
            (fun x => G (T - s) x - G' (T - s) x) ≤ 0 := by
          refine neg_nonpos.2 (integral_nonneg fun x => ?_)
          by_cases h0 : G (T - s) x - G' (T - s) x = 0
          · simp [h0]
          · exact (hC.pos _ h0).le
        have hd2 : HasDerivAt (fun z => -(2 * ∫ x, w (T - z) x * v x ∂vol K))
            (2 * -form K C (fun x => G (T - s) x - G' (T - s) x)
              (fun x => G (T - s) x - G' (T - s) x)) s := by
          have := ((HasDerivAt.comp_const_sub T s hd).const_mul 2).neg
          convert this using 1
          simp
        have hlt := (hasDerivAt_iff_tendsto_slope.1 hd2).mono_left
          (nhdsWithin_mono s fun z (hz : z ∈ Ioi s) => (ne_of_gt hz : z ≠ s))
        have hev := hlt.eventually_lt_const (show _ < ρ by linarith)
        refine Eventually.frequently ?_
        filter_upwards [hev, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < T by linarith [hs.2]))]
          with z hz hsz hzT
        refine lt_of_le_of_lt ?_ hz
        have hsz : s < z := hsz
        have hzp : 0 < T - z := by linarith [show z < T from hzT]
        rw [slope_def_field, slope_def_field]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hsz).le
        have i1 := (hwL _ hzp).integrable_sq
        have i2 := (hwL _ hpos).integrable_sq
        have i3 := (hwL _ hzp).integrable_mul (hwL _ hpos)
        have hsq : 0 ≤ ∫ x, (w (T - z) x - w (T - s) x) ^ 2 ∂vol K :=
          integral_nonneg fun _ => sq_nonneg _
        have hex : ∫ x, (w (T - z) x - w (T - s) x) ^ 2 ∂vol K =
            N (T - z) + N (T - s) - 2 * ∫ x, w (T - z) x * w (T - s) x ∂vol K := by
          rw [← integral_const_mul, ← integral_add i1 i2]
          refine Eq.trans ?_ (integral_sub (i1.add i2) (i3.const_mul 2))
          exact integral_congr_ae (.of_forall fun x => by
            change _ = _ ^ 2 + _ ^ 2 - 2 * (_ * _); ring)
        have hvv : ∫ x, w (T - s) x * v x ∂vol K = N (T - s) :=
          integral_congr_ae (.of_forall fun x => by simp only [v]; ring)
        rw [hvv]
        linarith
      have := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => -N (T - s))
        (a := 0) (b := T - r) (B := fun _ => -N T) (B' := fun _ => 0) ?_ (by simp)
        continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) hslope
        (right_mem_Icc.2 (sub_nonneg.2 hrT))
      · simpa using this
      · exact (hNc.comp (by fun_prop) fun s hs => by
          have := hs.2; simp only [mem_Ioi]; linarith).neg
    have hlim : Tendsto N (𝓝[>] 0) (𝓝 0) := by
      have hs := ((h.initial f hf).const_mul 2).add ((h'.initial f hf).const_mul 2)
      rw [mul_zero, add_zero] at hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
        (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hfL := memLp_of_continuousOn hK hi hf 2
      have i1 := ((hG s hs).memLp.sub hfL).integrable_sq
      have i2 := ((hG' s hs).memLp.sub hfL).integrable_sq
      simp only [Pi.sub_apply] at i1 i2
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
      refine integral_mono (hwL s hs).integrable_sq ((i1.const_mul 2).add (i2.const_mul 2))
        fun x => ?_
      simp only [hw]
      nlinarith [sq_nonneg (heatOp K q s f x - f x + (heatOp K q' s f x - f x))]
    have h0 : N T ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)]
        with r hr hrT using hmono r hr (le_of_lt hrT))
    have h1 : (fun x => w T x ^ 2) =ᵐ[vol K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hwL T hT).integrable_sq).1
        (h0.antisymm (integral_nonneg fun _ => sq_nonneg _))
    refine eqOn_of_ae_eq_vol hK hc hi ?_ ?_ ?_
    · exact hu.comp (f := fun x => (T, x)) (by fun_prop) fun x hx => ⟨hT, hx⟩
    · exact hu'.comp (f := fun x => (T, x)) (by fun_prop) fun x hx => ⟨hT, hx⟩
    · filter_upwards [h1] with x hx
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  -- test with the difference of the two rows
  have c := h.continuousOn_section ht hx
  have c' := h'.continuousOn_section ht hx
  have hd := c.sub c'
  have hz : ∫ y, (q t x y - q' t x y) ^ 2 ∂vol K = 0 := by
    have e := key _ hd t ht x hx
    simp only [heatOp] at e
    have i1 := (memLp_of_continuousOn hK hi c 2).integrable_mul (memLp_of_continuousOn hK hi hd 2)
    have i2 := (memLp_of_continuousOn hK hi c' 2).integrable_mul (memLp_of_continuousOn hK hi hd 2)
    rw [← sub_eq_zero] at e
    rw [← e]
    refine Eq.trans ?_ (integral_sub i1 i2)
    exact integral_congr_ae (.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (memLp_of_continuousOn hK hi hd 2).integrable_sq).1 hz
  refine eqOn_of_ae_eq_vol hK hc hi c c' ?_ hy
  filter_upwards [h1] with y hy
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hy)

end Body

/-! ### The walk -/

namespace MoveData

variable {m n : ℕ} (D : MoveData m n)

/-- The probability `p = 1 / (4 s)` of one signed proposal. -/
noncomputable def prob : ℝ := 1 / (4 * D.s)

theorem prob_pos : 0 < D.prob := by
  have : (0 : ℝ) < D.s := Nat.cast_pos.2 D.one_le_s
  unfold prob
  positivity

variable {b : Fin m → ℤ}

open Classical in
/-- The result of the proposal `g` at `z`. An infeasible proposal is rejected. -/
noncomputable def step (z : D.fiber b) (g : Fin n → ℤ) : D.fiber b :=
  if h : z.1 + g ∈ D.fiber b then ⟨z.1 + g, h⟩ else z

/-- The transition matrix: each signed move is proposed with probability `p`, and with the
remaining probability `1 - 2 s p = 1 / 2` the walk holds. -/
noncomputable def P (b : Fin m → ℤ) : Matrix (D.fiber b) (D.fiber b) ℝ := fun z w =>
  (if z = w then 1 / 2 else 0) + ∑ g ∈ D.moves,
    D.prob * ((if D.step z g = w then 1 else 0) + (if D.step z (-g) = w then 1 else 0))

theorem step_eq_iff {z w : D.fiber b} (h : z ≠ w) (g : Fin n → ℤ) :
    D.step z g = w ↔ w.1 = z.1 + g := by
  unfold step
  split_ifs with hg
  · rw [Subtype.ext_iff, eq_comm]
  · exact ⟨fun e => (h e).elim, fun e => (hg (e ▸ w.2)).elim⟩

/-- The walk is symmetric, so the uniform law is stationary. -/
theorem P_comm (z w : D.fiber b) : D.P b z w = D.P b w z := by
  by_cases h : z = w
  · rw [h]
  have key (x y : D.fiber b) (hxy : x ≠ y) (g : Fin n → ℤ) :
      D.step x g = y ↔ D.step y (-g) = x := by
    rw [D.step_eq_iff hxy, D.step_eq_iff hxy.symm, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  simp only [P, h, Ne.symm h, ite_false]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have h1 := key z w h g
  have h2 := key z w h (-g)
  rw [neg_neg] at h2
  simp only [h1, h2]
  ring

theorem P_nonneg (z w : D.fiber b) : 0 ≤ D.P b z w := by
  have := D.prob_pos
  unfold P
  positivity

open Classical in
/-- Off the diagonal the entry is `p` on an edge and `0` otherwise. Together with `sum_P` this
determines the matrix. -/
theorem P_apply_of_ne {z w : D.fiber b} (h : z ≠ w) :
    D.P b z w = if (D.fiberGraph b).Adj z w then D.prob else 0 := by
  have e1 (g : Fin n → ℤ) : D.step z g = w ↔ g = w.1 - z.1 := by
    rw [D.step_eq_iff h, eq_sub_iff_add_eq', eq_comm]
  have e2 (g : Fin n → ℤ) : D.step z (-g) = w ↔ g = z.1 - w.1 := by
    rw [e1, neg_eq_iff_eq_neg, neg_sub]
  simp only [P, h, ite_false, zero_add, e2]
  simp only [e1, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq', fiberGraph_adj]
  have := D.not_sub_mem_and_sub_mem z.1 w.1
  by_cases h1 : w.1 - z.1 ∈ D.moves <;> by_cases h2 : z.1 - w.1 ∈ D.moves <;> simp_all

theorem sum_P [Fintype (D.fiber b)] (z : D.fiber b) : ∑ w, D.P b z w = 1 := by
  have hs : (D.s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 D.one_le_s)
  simp only [P, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  change 1 / 2 + D.prob * ((D.s : ℝ) + D.s) = 1
  unfold prob
  field_simp
  norm_num

theorem P_isHermitian (b : Fin m → ℤ) : (D.P b).IsHermitian := by
  ext z w
  exact D.P_comm w z

end MoveData

namespace FiberFamily

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D)

/-- The transition matrix `P_L`. -/
noncomputable abbrev P (k : ℕ) : Matrix (F.State k) (F.State k) ℝ := D.P (F.rhs k)

/-- The number of states `M = |F_L|`. -/
noncomputable def card (k : ℕ) : ℕ := Fintype.card (F.State k)

theorem card_pos (k : ℕ) : 0 < F.card k := Fintype.card_pos

/-- The number of steps `⌊t L²⌋`. -/
noncomputable def clock (k : ℕ) (t : ℝ) : ℕ := ⌊t * (F.scale k : ℝ) ^ 2⌋₊

/-- The density `|F_L| P_L^m(z, w)` relative to the uniform law. -/
noncomputable def density (k m : ℕ) (z w : F.State k) : ℝ := F.card k * (F.P k ^ m) z w

/-- Total variation distance to the uniform law after `m` steps from `z`. -/
noncomputable def tv (k m : ℕ) (z : F.State k) : ℝ :=
  1 / 2 * ∑ w, |(F.P k ^ m) z w - (F.card k : ℝ)⁻¹|

/-- The worst distance over the starting states. -/
noncomputable def worstTV (k m : ℕ) : ℝ := ⨆ z, F.tv k m z

/-- The mixing time from `z`, in proposals. -/
noncomputable def mixTimeFrom (k : ℕ) (z : F.State k) (ε : ℝ) : ℕ := sInf {m | F.tv k m z ≤ ε}

/-- The worst-case mixing time `T_L ε = min {m : d(m) ≤ ε}`, in proposals. -/
noncomputable def mixTime (k : ℕ) (ε : ℝ) : ℕ := sInf {m | F.worstTV k m ≤ ε}

/-- The inner product of `L²(μ_L)`. -/
noncomputable def inner (k : ℕ) (f g : F.State k → ℝ) : ℝ := (F.card k : ℝ)⁻¹ * ∑ z, f z * g z

/-- The accelerated energy `⟨f, L² (1 - P_L) f⟩`. -/
noncomputable def energy (k : ℕ) (f : F.State k → ℝ) : ℝ :=
  (F.scale k : ℝ) ^ 2 * F.inner k f (f - (F.P k).mulVec f)

/-- The eigenvalues of `L² (1 - P_L)` in increasing order with multiplicity, starting at index `0`.
The value is `0` at an index `i ≥ |F_L|`, where there is no eigenvalue. -/
noncomputable def eigenvalue (k i : ℕ) : ℝ :=
  if h : i < F.card k then
    (F.scale k : ℝ) ^ 2 * (1 - (D.P_isHermitian (F.rhs k)).eigenvalues₀ ⟨i, h⟩)
  else 0

theorem eigenvalue_le_eigenvalue {k i j : ℕ} (hij : i ≤ j) (hj : j < F.card k) :
    F.eigenvalue k i ≤ F.eigenvalue k j := by
  rw [eigenvalue, eigenvalue, dite_eq_left (hij.trans_lt hj), dite_eq_left hj]
  have h := (D.P_isHermitian (F.rhs k)).eigenvalues₀_antitone
    (show (⟨i, hij.trans_lt hj⟩ : Fin (F.card k)) ≤ ⟨j, hj⟩ from hij)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (sq_nonneg _)

/-- The kernel relative to `μ_L` of the projection onto the eigenspaces of `L² (1 - P_L)` with
eigenvalue in `(a, b)`. -/
noncomputable def clusterKernel (k : ℕ) (a b : ℝ) (z w : F.State k) : ℝ :=
  let h := D.P_isHermitian (F.rhs k)
  F.card k * ∑ i, if a < (F.scale k : ℝ) ^ 2 * (1 - h.eigenvalues i) ∧
      (F.scale k : ℝ) ^ 2 * (1 - h.eigenvalues i) < b then
    h.eigenvectorBasis i z * h.eigenvectorBasis i w else 0

/-- The probability that the walk from `z` follows the path `a`. -/
noncomputable def pathWeight (k : ℕ) (z : F.State k) {N : ℕ} (a : Fin (N + 1) → F.State k) : ℝ :=
  (if a 0 = z then 1 else 0) * ∏ i : Fin N, F.P k (a i.castSucc) (a i.succ)

theorem pathWeight_nonneg (k : ℕ) (z : F.State k) {N : ℕ} (a : Fin (N + 1) → F.State k) :
    0 ≤ F.pathWeight k z a :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => D.P_nonneg _ _)

theorem sum_pathWeight (k : ℕ) (z : F.State k) (N : ℕ) :
    ∑ a : Fin (N + 1) → F.State k, F.pathWeight k z a = 1 := by
  induction N generalizing z with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (F.State k)).symm.sum_comp]
    simp [pathWeight]
  | succ N ih =>
    rw [← (Fin.consEquiv fun _ : Fin (N + 2) => F.State k).sum_comp, Fintype.sum_prod_type]
    have key (y : F.State k) (a : Fin (N + 1) → F.State k) :
        F.pathWeight k z (Fin.consEquiv (fun _ : Fin (N + 2) => F.State k) (y, a)) =
          (if y = z then 1 else 0) * ∑ w, F.P k y w * F.pathWeight k w a := by
      have : ∑ w, F.P k y w * F.pathWeight k w a =
          F.P k y (a 0) * ∏ i : Fin N, F.P k (a i.castSucc) (a i.succ) := by
        simp [pathWeight]
      rw [this]
      simp [pathWeight, Fin.consEquiv, Fin.prod_univ_succ]
    simp_rw [key, ← Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact D.sum_P z

end FiberFamily

/-! ### Linear interpolation -/

section Interpolation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The piecewise linear path with value `x i` at time `i / r`, for `0 ≤ i ≤ N`, constant after time
`N / r`. -/
noncomputable def interp (r T : ℝ) {N : ℕ} (x : Fin (N + 1) → V) : C(Icc 0 T, V) where
  toFun t := x 0 + ∑ i : Fin N, max 0 (min 1 (t * r - i)) • (x i.succ - x i.castSucc)
  continuous_toFun := by fun_prop

/-- On the `j`-th mesh interval the path is the segment from `x j` to `x (j + 1)`. -/
theorem interp_apply {r T : ℝ} {N : ℕ} (x : Fin (N + 1) → V) (j : Fin N) {t : Icc 0 T}
    (h0 : (j : ℝ) ≤ t * r) (h1 : t * r ≤ j + 1) :
    interp r T x t = x j.castSucc + (t * r - j) • (x j.succ - x j.castSucc) := by
  have key (f : ℕ → V) (c : ℕ → ℝ) (j : ℕ) (hc : ∀ i < j, c i = 1) (N : ℕ) (hj : j < N)
      (hc' : ∀ i, j < i → c i = 0) :
      f 0 + ∑ i ∈ Finset.range N, c i • (f (i + 1) - f i) = f j + c j • (f (j + 1) - f j) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.mem_range.1 hi), one_smul],
      Finset.sum_range_sub, Finset.sum_eq_zero (s := Finset.Ico (j + 1) N)
        fun i hi => by rw [hc' i (Finset.mem_Ico.1 hi).1, zero_smul]]
    abel
  let f : ℕ → V := fun i => if h : i < N + 1 then x ⟨i, h⟩ else 0
  have hf (i : Fin N) : x i.succ - x i.castSucc = f (i + 1) - f i := by
    simp [f, i.2, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have h := key f (fun i => max 0 (min 1 (t * r - i))) j (fun i hi => ?_) N j.2 fun i hi => ?_
  · simp only [interp, ContinuousMap.coe_mk]
    simp_rw [hf]
    rw [Fin.sum_univ_eq_sum_range (fun i => max 0 (min 1 (t * r - i)) • (f (i + 1) - f i)) N]
    have e0 : x 0 = f 0 := by simp [f]
    have ej : x j.castSucc = f j := by
      simp [f, Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [e0, ej, h, min_eq_right (by linarith), max_eq_right (by linarith)]
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hi
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]

end Interpolation

/-! ### The body in its span, and convergence of functions -/

namespace ScalingLimit

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- `K` as a subset of `V`. -/
def body : Set S.V := {v | (v : E n) ∈ S.K}

/-- `X_L z` as a point of `V`. -/
noncomputable def pos (k : ℕ) (z : F.State k) : S.V := ⟨S.X k z, S.K_subset_V (S.X_mem_K k z)⟩

theorem pos_mem_body (k : ℕ) (z : F.State k) : S.pos k z ∈ S.body := S.X_mem_K k z

theorem isCompact_body : IsCompact S.body :=
  Topology.IsClosedEmbedding.isCompact_preimage
    (S.V.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal) S.isCompact

/-- Strong convergence `f_L → u` across the varying spaces: `u` is approximated in `L²(ν)` by
continuous functions whose restrictions approximate `f_L`. -/
def Strong (f : ∀ k, F.State k → ℝ) (u : S.V → ℝ) : Prop :=
  MemLp u 2 (Body.vol S.body) ∧ ∀ δ > 0, ∃ g : S.V → ℝ, Continuous g ∧
    ∫ x, (g x - u x) ^ 2 ∂Body.vol S.body < δ ∧
    ∀ᶠ k in atTop, F.inner k (fun z => g (S.pos k z) - f k z) (fun z => g (S.pos k z) - f k z) < δ

/-- Weak convergence: bounded norms and convergence of the pairings with continuous functions. -/
def Weak (f : ∀ k, F.State k → ℝ) (u : S.V → ℝ) : Prop :=
  MemLp u 2 (Body.vol S.body) ∧ (∃ B, ∀ k, F.inner k (f k) (f k) ≤ B) ∧
  ∀ g : S.V → ℝ, Continuous g → Tendsto (fun k => F.inner k (f k) fun z => g (S.pos k z)) atTop
    (𝓝 (∫ x, u x * g x ∂Body.vol S.body))

/-- The law on `C([0, T], V)` of the projected walk from `z`, interpolated linearly at the multiples
of `L⁻²`. Only the first `⌈T L²⌉` steps matter. -/
noncomputable def pathLaw (k : ℕ) (T : ℝ) (z : F.State k) : Measure C(Icc 0 T, S.V) :=
  ∑ a : Fin (⌈T * (F.scale k : ℝ) ^ 2⌉₊ + 1) → F.State k,
    ENNReal.ofReal (F.pathWeight k z a) •
      Measure.dirac (interp ((F.scale k : ℝ) ^ 2) T fun i => S.pos k (a i))

instance (k : ℕ) (T : ℝ) (z : F.State k) : IsProbabilityMeasure (S.pathLaw k T z) where
  measure_univ := by
    simp only [pathLaw, sum_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => F.pathWeight_nonneg k z a, F.sum_pathWeight,
      ENNReal.ofReal_one]

/-! ### The cell problem at finite width -/

/-- The transverse label of a state: its class modulo `V`. In the coordinates
`z = z⁰ + B j + U a` of Chapter 9 this is the label `a`. -/
noncomputable def label (z : Fin n → ℤ) : E n ⧸ S.V := Submodule.Quotient.mk (toE z)

open Classical in
/-- The set `S_L` of transverse labels. -/
noncomputable def labels (k : ℕ) : Finset (E n ⧸ S.V) :=
  Finset.univ.image fun z : F.State k => S.label z.1

open Classical in
/-- The energy of the covector `v` corrected by the potential `χ` of the label. Each edge type
`(a, g)` is counted once, and loops `g ∈ V` are kept. -/
noncomputable def widthCost (k : ℕ) (v : S.V) (χ : E n ⧸ S.V → ℝ) : ℝ :=
  ∑ g ∈ D.moves, ∑ a ∈ S.labels k with a + S.label g ∈ S.labels k,
    (⟪(v : E n), toE g⟫ + χ (a + S.label g) - χ a) ^ 2

/-- The quadratic form `vᵀ B T_L^cell Bᵀ v` of the walk at finite width. The components of a move
transverse to `V` are absorbed by `χ`, so no lattice basis appears. -/
noncomputable def widthForm (k : ℕ) (v : S.V) : ℝ :=
  D.prob / (S.labels k).card * ⨅ χ, S.widthCost k v χ

theorem widthCost_nonneg (k : ℕ) (v : S.V) (χ : E n ⧸ S.V → ℝ) : 0 ≤ S.widthCost k v χ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end ScalingLimit

/-! ### The effective matrix -/

/-- The restriction of `z` to the coordinates in `H`. -/
def restr {n : ℕ} (H : Finset (Fin n)) (z : Fin n → ℤ) : H → ℤ := fun i => z i

/-- The sum of squares in Theorem A. The potential `f` is only evaluated on `Y`. A move with
`g_H = 0` contributes at every `y ∈ Y`. -/
noncomputable def MoveData.cellCost {m n : ℕ} (D : MoveData m n) (H : Finset (Fin n))
    (Y : Finset (H → ℤ)) (l : E n) (f : (H → ℤ) → ℝ) : ℝ :=
  ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, (⟪l, toE g⟫ + f (y + restr H g) - f y) ^ 2

/-- The values of the functional minimized in Theorem A, including the factor `p / |Y|`. -/
def MoveData.cellValues {m n : ℕ} (D : MoveData m n) (V : Submodule ℝ (E n)) (H : Finset (Fin n))
    (Y : Finset (H → ℤ)) (v : V) : Set ℝ :=
  {r | ∃ l f, V.orthogonalProjectionOnto l = v ∧ r = D.prob / Y.card * D.cellCost H Y l f}

/-- The largest value of the coordinate `i` on `F_L`. -/
noncomputable def FiberFamily.coordMax {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)
    (i : Fin n) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun z : F.State k => z.1 i

open Classical in
/-- The hypothesis of Theorem A on the (sub)sequence: every coordinate maximum is bounded or tends
to infinity, `H` indexes the bounded ones, and the joint projection onto `H` is a fixed set `Y` up
to translation. -/
structure BoundedLabels {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) where
  H : Finset (Fin n)
  bounded : ∀ i ∈ H, ∃ B, ∀ k, F.coordMax k i ≤ B
  diverging : ∀ i ∉ H, Tendsto (fun k => F.coordMax k i) atTop atTop
  Y : Finset (H → ℤ)
  shift : ℕ → H → ℤ
  image_eq : ∀ k, (Finset.univ.image fun z : F.State k => restr H z.1) = Y.image (· + shift k)

section Statements

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

theorem BoundedLabels.Y_nonempty (Λ : BoundedLabels F) : Λ.Y.Nonempty := by
  classical
  have h : (Λ.Y.image (· + Λ.shift 0)).Nonempty := by
    rw [← Λ.image_eq 0]
    exact Finset.univ_nonempty.image _
  exact Finset.image_nonempty.1 h

/-- `C` is the positive definite matrix on `V` given by the formula of Theorem A. `IsLeast` includes
that the minimum is attained. -/
structure IsEffective (Λ : BoundedLabels F) (C : S.V →L[ℝ] S.V) : Prop extends Body.IsPosDef C where
  formula : ∀ v, IsLeast (D.cellValues S.V Λ.H Λ.Y v) ⟪C v, v⟫

/-- The formula determines the matrix. -/
theorem IsEffective.eq {Λ : BoundedLabels F} {C C' : S.V →L[ℝ] S.V} (h : IsEffective S Λ C)
    (h' : IsEffective S Λ C') : C = C' := by
  have hsymm : ((C - C' : S.V →L[ℝ] S.V) : S.V →ₗ[ℝ] S.V).IsSymmetric := fun v w => by
    simp [inner_sub_left, inner_sub_right, h.symm v w, h'.symm v w]
  have h0 := hsymm.inner_map_self_eq_zero.1 fun v => by
    simp [inner_sub_left, (h.formula v).unique (h'.formula v)]
  exact sub_eq_zero.1 (ContinuousLinearMap.coe_injective h0)

/-! ### Theorems A, B and C -/

/-- "Every sequence admits such a subsequence." -/
def SubsequenceExists (F : FiberFamily D) : Prop :=
  ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (BoundedLabels (F.subseq φ hφ))

/-- **Theorem A.** The matrices of the walk at finite width converge to a positive definite matrix,
which is given by the formula. -/
def TheoremA (Λ : BoundedLabels F) : Prop :=
  ∃ C, IsEffective S Λ C ∧ ∀ v, Tendsto (fun k => S.widthForm k v) atTop (𝓝 ⟪C v, v⟫)

/-- Theorem B, first part: uniform convergence of the kernel for `t ≥ b`. -/
def KernelLimit (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ b > 0, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ b, ∀ z w : F.State k,
    |F.density k (F.clock k t) z w - q t (S.pos k z) (S.pos k w)| < ε

/-- Theorem B, second part: relative convergence of the worst-case mixing times, uniform over all
`0 < ε ≤ ε₀`. The index from which the bound holds does not depend on `ε`. -/
def PrecisionLimit (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ ε₀, 0 < ε₀ → ε₀ < 1 → ∀ δ > 0, ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε ≤ ε₀ →
    |(F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * Body.mixTime S.body q ε) - 1| < δ

/-- **Theorem B.** -/
def TheoremB (Λ : BoundedLabels F) : Prop :=
  ∀ C, IsEffective S Λ C → (∃ q, Body.IsHeatKernel S.body C q) ∧
    ∀ q, Body.IsHeatKernel S.body C q → KernelLimit S q ∧ PrecisionLimit S q

/-- Theorem C, paths: from any starting states with `X_L z_L → x`, in particular when `x` is a
vertex, the laws on every bounded interval converge weakly in the uniform topology. -/
def PathLimit (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ (z : ∀ k, F.State k) (x : S.V), Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x) →
    ∀ (T : ℝ) (hT : 0 < T), (∃ Q, Body.IsReflectedLaw S.body q hT.le x Q) ∧
      ∀ Q, Body.IsReflectedLaw S.body q hT.le x Q →
        ∀ Φ : BoundedContinuousFunction C(Icc 0 T, S.V) ℝ,
          Tendsto (fun k => ∫ y, Φ y ∂S.pathLaw k T (z k)) atTop (𝓝 (∫ y, Φ y ∂Q))

/-- Theorem C, eigenvalues: every fixed index exists for large `L` and its entry converges. -/
def EigenvalueLimit (β : ℕ → ℝ) : Prop :=
  ∀ i, (∀ᶠ k in atTop, i < F.card k) ∧ Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 (β i))

/-- Theorem C, projections: for an interval with endpoints off the spectrum, the kernels of the
projections onto the whole cluster converge uniformly in both endpoints. -/
def ClusterLimit (β : ℕ → ℝ) (u : ℕ → S.V → ℝ) : Prop :=
  ∀ a b, (∀ i, β i ≠ a ∧ β i ≠ b) → ∀ ε > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
    |F.clusterKernel k a b z w - Body.clusterKernel β u a b (S.pos k z) (S.pos k w)| < ε

/-- Theorem C, spectral part. -/
def SpectralLimit (C : S.V →L[ℝ] S.V) : Prop :=
  (∃ β u, Body.IsSpectrum S.body C β u) ∧ ∀ β u, Body.IsSpectrum S.body C β u →
    β 0 = 0 ∧ EigenvalueLimit (F := F) β ∧ ClusterLimit S β u

/-- **Theorem C.** The existence of `q` is part of Theorem B. -/
def TheoremC (Λ : BoundedLabels F) : Prop :=
  ∀ C, IsEffective S Λ C → SpectralLimit S C ∧
    ∀ q, Body.IsHeatKernel S.body C q → PathLimit S q

end Statements

/-- Theorems A, B and C, quantified over all data of Chapter 4. The family `F` is already the
subsequence of Theorem A when `Λ` is given. -/
def MainTheorem : Prop :=
  ∀ {m n : ℕ} (D : MoveData m n) (F : FiberFamily D) (S : ScalingLimit F),
    SubsequenceExists F ∧ ∀ Λ : BoundedLabels F, TheoremA S Λ ∧ TheoremB S Λ ∧ TheoremC S Λ

/-! ### Intermediate statements

These propositions describe intermediate results.
Lemmas may take them as explicit hypotheses.
The individual proofs are given in the corresponding modules. -/

namespace Contract

section Fibers

variable {m n : ℕ} (D : MoveData m n)

/-- Geometry, `le:replace`. The bound does not depend on the fiber, which need not be connected. -/
def LocalReplacement : Prop :=
  ∀ J : ℕ, ∃ T : ℕ, ∀ (b : Fin m → ℤ) (x y : D.fiber b), ‖x.1 - y.1‖ ≤ J →
    (D.fiberGraph b).Reachable x y →
      ∃ w : (D.fiberGraph b).Walk x y, w.length ≤ T ∧ ∀ u ∈ w.support, ‖x.1 - u.1‖ ≤ T

/-- The closed ball of real radius `r` in the graph distance. -/
noncomputable def ball {F : FiberFamily D} {k : ℕ} (x : F.State k) (r : ℝ) :
    Finset (F.State k) :=
  open Classical in Finset.univ.filter fun y => ((F.graph k).dist x y : ℝ) ≤ r

variable {D} in
/-- The average of `f` over a finite set. -/
noncomputable def avg {F : FiberFamily D} {k : ℕ} (B : Finset (F.State k)) (f : F.State k → ℝ) :
    ℝ := (B.card : ℝ)⁻¹ * ∑ y ∈ B, f y

/-- Geometry, `th:geo`: metric comparison, volume doubling and the local Poincaré inequality with
constants depending on `A` and the moves only. -/
def UniformGeometry : Prop :=
  ∃ H CV CP : ℝ, 0 < H ∧ 0 < CV ∧ 0 < CP ∧ ∀ (F : FiberFamily D) (k : ℕ),
    (∀ x y : F.State k, ‖x.1 - y.1‖ ≤ H * (F.graph k).dist x y ∧
      ((F.graph k).dist x y : ℝ) ≤ H * ‖x.1 - y.1‖) ∧
    ∀ (x : F.State k) (r : ℝ), 0 < r →
      ((ball D x (2 * r)).card : ℝ) ≤ CV * (ball D x r).card ∧
      ∀ f : F.State k → ℝ, ∑ y ∈ ball D x r, (f y - avg (ball D x r) f) ^ 2 ≤
        CP * r ^ 2 * (1 / 2 * ∑ y ∈ ball D x (2 * r), ∑ w ∈ ball D x (2 * r),
          F.P k y w * (f y - f w) ^ 2)

/-- Gaussian, `co:heat`: two-sided Gaussian bounds, multiplied by the volume of the ball. -/
def GaussianBounds : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : FiberFamily D) (k : ℕ) (x y : F.State k) (t : ℕ),
    max 1 ((F.graph k).dist x y) ≤ t →
    c * Real.exp (-C * ((F.graph k).dist x y : ℝ) ^ 2 / t) ≤
        (ball D x √t).card * (F.P k ^ t) x y ∧
      (ball D x √t).card * (F.P k ^ t) x y ≤
        C * Real.exp (-c * ((F.graph k).dist x y : ℝ) ^ 2 / t)

/-- Gaussian: moments of the graph distance, for every order. -/
def MomentBounds : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, ∀ (F : FiberFamily D) (k t : ℕ) (x : F.State k),
    ∑ y, (F.P k ^ t) x y * ((F.graph k).dist x y : ℝ) ^ r ≤ C * √t ^ r

end Fibers

section Limits

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- Gaussian: at times comparable to `L²` the density is bounded above and below. The upper bound
has no upper limit on the time. -/
def DensityBounds : Prop :=
  ∀ a b, 0 < a → a < b → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ (t : ℕ) (z w : F.State k),
    a * (F.scale k : ℝ) ^ 2 ≤ t →
      F.density k t z w ≤ C ∧ (t ≤ b * (F.scale k : ℝ) ^ 2 → c ≤ F.density k t z w)

/-- Gaussian: laws started at distance `o(L)` merge before any positive macroscopic time. -/
def NearbyStarts : Prop :=
  ∀ z w : ∀ k, F.State k,
    Tendsto (fun k => ((F.graph k).dist (z k) (w k) : ℝ) / F.scale k) atTop (𝓝 0) →
    ∀ a > 0, Tendsto (fun k => ∑ y, |(F.P k ^ F.clock k a) (z k) y - (F.P k ^ F.clock k a) (w k) y|)
      atTop (𝓝 0)

/-- Columns: `K` is a convex polytope with nonempty interior in `V`. -/
def Polytope : Prop :=
  (∃ s : Finset (E n), S.K = convexHull ℝ (s : Set (E n))) ∧ (interior S.body).Nonempty

/-- Columns: the law of `X_L` under `μ_L` converges to `ν`. -/
def MeasureLimit : Prop :=
  ∀ g : S.V → ℝ, Continuous g → Tendsto (fun k => (F.card k : ℝ)⁻¹ * ∑ z, g (S.pos k z)) atTop
    (𝓝 (∫ x, g x ∂Body.vol S.body))

/-- Columns (the upper bound uses 06): the graph distance is comparable to the limit distance. -/
def MetricLimit : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ δ > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
    c * dist (S.pos k z) (S.pos k w) - δ ≤ (F.graph k).dist z w / F.scale k ∧
      (F.graph k).dist z w / F.scale k ≤ C * dist (S.pos k z) (S.pos k w) + δ

/-- Compact: a sequence with bounded norms and energies has a strongly convergent subsequence. -/
def EnergyCompact : Prop :=
  ∀ f : ∀ k, F.State k → ℝ, (∃ B, ∀ k, F.inner k (f k) (f k) + F.energy k (f k) ≤ B) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : S.V → ℝ),
      (S.subseq φ hφ).Strong (fun k => f (φ k)) u

variable (C : S.V →L[ℝ] S.V)

/-- Energy, lower bound. If the energies are at most `J` for infinitely many `L`, so is the limit
energy. This is `E(u) ≤ liminf E_L(f_L)`, with `u ∈ H¹(K)` when the right side is finite. -/
def EnergyLower : Prop :=
  ∀ (f : ∀ k, F.State k → ℝ) (u : S.V → ℝ), S.Weak f u →
    ∀ J, (∃ᶠ k in atTop, F.energy k (f k) ≤ J) →
      ∃ G, Body.HasWeakGrad S.body u G ∧ Body.form S.body C G G ≤ J

/-- Energy, recovery sequences. -/
def EnergyUpper : Prop :=
  ∀ (u : S.V → ℝ) (G : S.V → S.V), Body.HasWeakGrad S.body u G → ∃ f, S.Strong f u ∧
    Tendsto (fun k => F.energy k (f k)) atTop (𝓝 (Body.form S.body C G G))

/-- Operators: strong convergence of the resolvents. -/
def ResolventLimit : Prop :=
  ∀ α > 0, ∀ (g f : ∀ k, F.State k → ℝ) (v : S.V → ℝ), S.Strong g v →
    (∀ k, α • f k + (F.scale k : ℝ) ^ 2 • (f k - (F.P k).mulVec (f k)) = g k) →
    ∀ (u : S.V → ℝ) (G : S.V → S.V), Body.HasWeakGrad S.body u G →
      (∀ h Gh, Body.HasWeakGrad S.body h Gh → Body.form S.body C G Gh +
        α * ∫ x, u x * h x ∂Body.vol S.body = ∫ x, v x * h x ∂Body.vol S.body) →
      S.Strong f u

variable (q : ℝ → S.V → S.V → ℝ)

/-- Operators: strong convergence of the semigroups in the original discrete clock. -/
def SemigroupLimit : Prop :=
  ∀ (f : ∀ k, F.State k → ℝ) (u : S.V → ℝ), S.Strong f u → ∀ t > 0,
    S.Strong (fun k => (F.P k ^ F.clock k t).mulVec (f k)) (Body.heatOp S.body q t u)

/-- Profile: convergence of the worst distance, uniformly over all `t > 0`. -/
def ProfileLimit : Prop :=
  ∀ ε > 0, ∀ᶠ k in atTop, ∀ t > 0,
    |F.worstTV k (F.clock k t) - Body.worstTV S.body q t| < ε

/-- Profile: relative convergence of the mixing times on compact accuracy intervals. The index may
depend on `δ`; the uniformity down to accuracy zero is `PrecisionLimit`. -/
def FixedPrecision : Prop :=
  ∀ δ ε₀, 0 < δ → δ ≤ ε₀ → ε₀ < 1 → ∀ η > 0, ∀ᶠ k in atTop, ∀ ε, δ ≤ ε → ε ≤ ε₀ →
    |(F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * Body.mixTime S.body q ε) - 1| < η

/-- Precision: the exponential rate `ρ_L = -L² log (1 - λ_{L,1} / L²)` of the discrete walk. -/
noncomputable def rate (F : FiberFamily D) (k : ℕ) : ℝ :=
  -(F.scale k : ℝ) ^ 2 * Real.log (1 - F.eigenvalue k 1 / (F.scale k : ℝ) ^ 2)

/-- Precision: `ρ_L` tends to the first positive eigenvalue, and both mixing times are
`log (1 / ε)` up to a bounded error, uniformly in `ε`. -/
def LogMixing (β₁ : ℝ) : Prop :=
  0 < β₁ ∧ Tendsto (rate F) atTop (𝓝 β₁) ∧ ∃ C',
    (∀ ε, 0 < ε → ε < 1 → |β₁ * Body.mixTime S.body q ε - Real.log (1 / ε)| ≤ C') ∧
    ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε < 1 →
      |rate F k * F.mixTime k ε / (F.scale k : ℝ) ^ 2 - Real.log (1 / ε)| ≤ C'

/-- Paths: fourth moments of the increments of the interpolated path. -/
def PathMoments : Prop :=
  ∀ T > 0, ∃ C, ∀ (k : ℕ) (z : F.State k) (s t : Icc 0 T),
    ∫ y, dist (y s) (y t) ^ 4 ∂S.pathLaw k T z ≤ C * |(s : ℝ) - t| ^ 2

end Limits

/-! #### The continuous problem -/

section Continuous

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (K : Set V) (C : V →L[ℝ] V)

/-- Neumann: the weak conormal problem is solvable. -/
def ResolventExists : Prop :=
  ∀ α > 0, ∀ g, MemLp g 2 (Body.vol K) → ∃ u G, Body.HasWeakGrad K u G ∧
    ∀ v Gv, Body.HasWeakGrad K v Gv →
      Body.form K C G Gv + α * ∫ x, u x * v x ∂Body.vol K = ∫ x, g x * v x ∂Body.vol K

/-- Neumann: the embedding `H¹(K) → L²(ν)` is compact. -/
def SobolevCompact : Prop :=
  ∀ (f : ℕ → V → ℝ) (G : ℕ → V → V), (∀ i, Body.HasWeakGrad K (f i) (G i)) →
    (∃ B, ∀ i, ∫ x, f i x ^ 2 ∂Body.vol K + ∫ x, ‖G i x‖ ^ 2 ∂Body.vol K ≤ B) →
    ∃ (φ : ℕ → ℕ) (u : V → ℝ), StrictMono φ ∧ MemLp u 2 (Body.vol K) ∧
      Tendsto (fun i => ∫ x, (f (φ i) x - u x) ^ 2 ∂Body.vol K) atTop (𝓝 0)

open scoped ContDiff in
/-- Neumann, used in 12: functions smooth on `V` are dense in `H¹(K)`. No boundary condition is
imposed on the approximants. -/
def SmoothDense : Prop :=
  ∀ f G, Body.HasWeakGrad K f G → ∀ ε > 0, ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧
    ∫ x, (g x - f x) ^ 2 ∂Body.vol K + ∫ x, ‖gradient g x - G x‖ ^ 2 ∂Body.vol K < ε

/-- Consequences of `Body.IsHeatKernel` used in later proofs. -/
structure KernelProperties (q : ℝ → V → V → ℝ) : Prop where
  symm : ∀ t > 0, ∀ x ∈ K, ∀ y ∈ K, q t x y = q t y x
  pos : ∀ t > 0, ∀ x ∈ K, ∀ y ∈ K, 0 < q t x y
  mass : ∀ t > 0, ∀ x ∈ K, ∫ y, q t x y ∂Body.vol K = 1
  comp : ∀ s > 0, ∀ t > 0, ∀ x ∈ K, ∀ y ∈ K,
    ∫ w, q s x w * q t w y ∂Body.vol K = q (s + t) x y

/-- The theory of the limiting problem on a general body of positive dimension: compactness,
density, resolvent, spectrum and the kernel. -/
def NeumannTheory : Prop :=
  Nontrivial V → IsCompact K → Convex ℝ K → (interior K).Nonempty → Body.IsPosDef C →
    SobolevCompact K ∧ SmoothDense K ∧ ResolventExists K C ∧ (∃ β u, Body.IsSpectrum K C β u) ∧
      ∃ q, Body.IsHeatKernel K C q ∧ KernelProperties K q

/-- Profile: the limiting profile decreases strictly from one to zero. -/
def StrictProfile (q : ℝ → V → V → ℝ) : Prop :=
  StrictAntiOn (Body.worstTV K q) (Ioi 0) ∧ Tendsto (Body.worstTV K q) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (Body.worstTV K q) atTop (𝓝 0)

end Continuous

/-! #### Consequences drawn in Chapter 6

These statements are outside the scope of this development. -/

section Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- "The nondegenerate formula", first case: `V = ker A`. -/
def NondegenerateFormula (Λ : BoundedLabels F) : Prop :=
  (∀ v : E n, v ∈ S.V ↔ ∀ i, ∑ j, (D.A i j : ℝ) * v j = 0) → ∀ C, IsEffective S Λ C →
    ∀ v w : S.V, ⟪C v, w⟫ = D.prob * ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫

/-- "The nondegenerate formula", second case: the coordinates in `J` vanish on every fiber, all
others have diverging maximum and `V` is the corresponding face space. The factor `p` keeps the
number of all moves in its denominator. -/
def FaceFormula (Λ : BoundedLabels F) : Prop :=
  ∀ J : Finset (Fin n), (∀ i ∈ J, ∀ k (z : F.State k), z.1 i = 0) →
    (∀ i ∉ J, Tendsto (fun k => F.coordMax k i) atTop atTop) →
    (∀ v : E n, v ∈ S.V ↔ (∀ i, ∑ j, (D.A i j : ℝ) * v j = 0) ∧ ∀ i ∈ J, v i = 0) →
    ∀ C, IsEffective S Λ C → ∀ v w : S.V, ⟪C v, w⟫ =
      D.prob * ∑ g ∈ D.moves with ∀ i ∈ J, g i = 0, ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫

/-- The relaxation time `1 / (1 - λ₂)`, in proposals. -/
noncomputable def relaxTime (F : FiberFamily D) (k : ℕ) : ℝ :=
  (F.scale k : ℝ) ^ 2 / F.eigenvalue k 1

/-- `t_rel ~ L² / β`. -/
def RelaxationLimit (β₁ : ℝ) : Prop :=
  0 < β₁ ∧ Tendsto (fun k => relaxTime F k / ((F.scale k : ℝ) ^ 2 / β₁)) atTop (𝓝 1)

/-- `T_L(ε_L) ~ (L² / β) log (1 / ε_L)` whenever `ε_L ↓ 0`, at any speed. -/
def VanishingPrecision (β₁ : ℝ) : Prop :=
  0 < β₁ ∧ ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun k => (F.mixTime k (ε k) : ℝ) /
      ((F.scale k : ℝ) ^ 2 / β₁ * Real.log (1 / ε k))) atTop (𝓝 1)

/-- No worst-case cutoff: the ratio at two fixed accuracies tends to a ratio of distinct positive
numbers. -/
def NoCutoff (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ ε ε', 0 < ε → ε < ε' → ε' < 1 →
    0 < Body.mixTime S.body q ε' ∧ Body.mixTime S.body q ε' < Body.mixTime S.body q ε ∧
    Tendsto (fun k => (F.mixTime k ε : ℝ) / F.mixTime k ε') atTop
      (𝓝 (Body.mixTime S.body q ε / Body.mixTime S.body q ε'))

/-- For a prescribed start, convergence holds at every fixed accuracy. -/
def PrescribedStart (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ (z : ∀ k, F.State k) (x : S.V), Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x) →
    ∀ ε, 0 < ε → ε < 1 → Tendsto (fun k => (F.mixTimeFrom k (z k) ε : ℝ) / (F.scale k : ℝ) ^ 2)
      atTop (𝓝 (Body.mixTimeFrom S.body q x ε))

/-- Collapse to a point, where `ScalingLimit` does not apply: `T_L(ε) = o(L²)` at every fixed
positive accuracy. -/
def PointCollapse (F : FiberFamily D) : Prop :=
  (∃ base : ∀ k, F.State k, ∀ δ > 0, ∀ᶠ k in atTop, ∀ z : F.State k,
      ‖toE z.1 - toE (base k).1‖ ≤ δ * F.scale k) →
    ∀ ε > 0, Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop (𝓝 0)

open scoped Pointwise in
/-- "Which scale should be used?", for the limiting problem: replacing `L` by `a L` replaces `K` by
`a⁻¹ K`, keeps `C`, divides times by `a²` and multiplies eigenvalues by `a²`. -/
def BodyScaling {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V) (C : V →L[ℝ] V) : Prop :=
  ∀ a : ℝ, 0 < a →
    (∀ q q', Body.IsHeatKernel K C q → Body.IsHeatKernel (a⁻¹ • K) C q' →
      ∀ ε, 0 < ε → ε < 1 → Body.mixTime (a⁻¹ • K) q' ε = Body.mixTime K q ε / a ^ 2) ∧
    ∀ β u, Body.IsSpectrum K C β u →
      Body.IsSpectrum (a⁻¹ • K) C (fun i => a ^ 2 * β i) fun i x => u i (a • x)

/-- The same fibers with another scale. -/
def rescale (F : FiberFamily D) (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) :
    FiberFamily D where
  scale := s
  scale_pos := hs
  tendsto_scale := ht
  rhs := F.rhs
  finite := F.finite
  nonempty := F.nonempty
  preconnected := F.preconnected

open scoped Pointwise in
/-- "Which scale should be used?", for the fibers: an asymptotically proportional scale may be used
with the same base points. -/
def ScaleChange : Prop :=
  ∀ (s : ℕ → ℕ) (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) (a : ℝ), 0 < a →
    Tendsto (fun k => (s k : ℝ) / F.scale k) atTop (𝓝 a) →
      ∃ S' : ScalingLimit (rescale F s hs ht), (∀ k, (S'.base k).1 = (S.base k).1) ∧
        S'.K = a⁻¹ • S.K ∧ S'.V = S.V

/-- The largest coordinate range as the scale. Every accumulation value of the normalized worst
mixing time at a fixed accuracy is the mixing time of a limiting problem of Theorem A. -/
def AccumulationValues (F : FiberFamily D) : Prop :=
  (∀ k, (∀ i, ∀ z w : F.State k, z.1 i - w.1 i ≤ F.scale k) ∧
      ∃ i, ∃ z w : F.State k, z.1 i - w.1 i = F.scale k) →
    ∀ ε τ, 0 < ε → ε < 1 →
      MapClusterPt τ atTop (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) →
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (S : ScalingLimit (F.subseq φ hφ))
        (Λ : BoundedLabels (F.subseq φ hφ)) (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ),
        IsEffective S Λ C ∧ Body.IsHeatKernel S.body C q ∧ τ = Body.mixTime S.body q ε

/-- The slope body `{x ≥ 0 : A x = b}`. -/
def slopeBody (D : MoveData m n) (b : Fin m → ℤ) : Set (E n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, ∑ j, (D.A i j : ℝ) * x j = b i}

/-- The fibers with right-hand side `L b + c`, for all `L ≥ L₀`. -/
structure IsAffine (F : FiberFamily D) (b c : Fin m → ℤ) (L₀ : ℕ) : Prop where
  scale_eq : ∀ k, F.scale k = k + L₀
  rhs_eq : ∀ k i, F.rhs k i = F.scale k * b i + c i

/-- The coefficient `τ L` describes the mixing time at the accuracy `ε` up to `o(1)`. -/
def HasCoefficient (F : FiberFamily D) (ε : ℝ) (τ : ℕ → ℝ) : Prop :=
  Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2 - τ (F.scale k)) atTop (𝓝 0)

/-- "Affine right hand sides": a common denominator of the vertices of the slope body is a period
of the coefficient, and for a totally unimodular matrix there is a single limit. -/
def AffinePeriod (F : FiberFamily D) : Prop :=
  ∀ b c L₀, IsAffine F b c L₀ → Bornology.IsBounded (slopeBody D b) → (slopeBody D b).Nontrivial →
    ∀ ε, 0 < ε → ε < 1 →
      (∀ N : ℕ, 0 < N → (∀ v ∈ extremePoints ℝ (slopeBody D b), ∀ i, ∃ z : ℤ, N * v i = z) →
        ∃ τ, HasCoefficient F ε τ ∧ (∀ L, 0 < τ L) ∧ ∀ L, τ (L + N) = τ L) ∧
      (D.A.IsTotallyUnimodular → ∃ τ, 0 < τ ∧ HasCoefficient F ε fun _ => τ)

/-- "Affine right hand sides", converse: four variables realize every minimal period with two
different coefficients. -/
def PeriodRealized : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (m : ℕ) (D : MoveData m 4) (F : FiberFamily D) (b c : Fin m → ℤ) (L₀ : ℕ),
    IsAffine F b c L₀ ∧ ∀ ε, 0 < ε → ε < 1 → ∃ τ, HasCoefficient F ε τ ∧
      (∀ N, (∀ L, τ (L + N) = τ L) ↔ d ∣ N) ∧ (range τ).ncard = 2

end Consequences

end Contract

end ReflectedFiber
