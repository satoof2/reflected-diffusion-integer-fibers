module

public import ReflectedFiber.Contracts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.ConditionalProbability

/-!
# Reflected heat flow on a convex body

The continuous problem of `paper/forms.tex` ("The proposed closed form") and `paper/kernels.tex`
("Resolvent minimizers"): the form `∫_K ⟪C ∇u, ∇v⟫ dν` on `H¹(K)`, its resolvents and semigroup, and
the reduction of a positive definite coefficient to the Laplacian. `K` is any convex body in a
finite-dimensional real inner product space `V` and `C` any symmetric positive definite map.

## Proved here

* `exists_sqrt`, `exists_elliptic`: the square root of `C` and uniform ellipticity.
* `map_cond_volume`, `weakGrad_comp_chart`, `form_comp_chart`: normalized volume, weak gradients and
  energies under `x ↦ a + e x`, with coefficients related by `C = e C' eᵀ`. The two spaces may
  differ, so this also covers lattice coordinates `C = B T Bᵀ`.
* `sobolev K`: `H¹(K)` as a Hilbert space of pairs `(f, ∇f)`; uniqueness of weak gradients.
* `ClosedForm`: resolvents of an abstract closed form (existence, uniqueness, symmetry, resolvent
  identity, minimization) and the semigroup `heat` as the limit of Yosida approximations
  (contraction, semigroup law, symmetry, strong continuity, smoothing, weak heat equation).
* `reflectedForm`, `exists_reflected_flow`, `heat_one`, `integral_heat`: the reflected `L²` flow,
  its weak equation against all of `H¹(K)`, preservation of constants and of normalized volume.
* `isHeatKernel_comp_chart`, `isSpectrum_comp_chart`, `exists_isotropic`: transport of the
  predicates of `Contracts`; `resolventExists`: the statement `Contract.ResolventExists`.

## Not proved here

`Contract.NeumannTheory` is open. Missing are `Contract.SmoothDense`, `Contract.SobolevCompact`, the
existence of the spectrum and of a continuous heat kernel, and positivity. No result below assumes
any of these silently: `ClosedForm.isCompactOperator_res` and `ClosedForm.heat_mem_of_res_mem` have
the compact embedding and the invariance under resolvents as explicit hypotheses, and
`exists_isotropic` reduces existence for `C` to existence for the Laplacian.

Only the last two sections use `ReflectedFiber.Contracts`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Neumann

/-! ### The coefficient -/

section Coefficient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric positive definite coefficient has a symmetric positive definite invertible square
root. -/
theorem exists_sqrt {C : V →L[ℝ] V} (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫) :
    ∃ e : V ≃L[ℝ] V, (∀ v w, ⟪e v, w⟫ = ⟪v, e w⟫) ∧ (∀ v, v ≠ 0 → 0 < ⟪e v, v⟫) ∧
      ∀ v, e (e v) = C v := by
  have hT : (C : V →ₗ[ℝ] V).IsSymmetric := hs
  set b := hT.eigenvectorBasis rfl
  set l := hT.eigenvalues rfl
  have hb (i) : C (b i) = l i • b i := hT.apply_eigenvectorBasis rfl i
  have hl (i) : 0 < l i := by
    have := hp (b i) (b.orthonormal.ne_zero i)
    rwa [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      mul_one] at this
  let T : V →ₗ[ℝ] V := b.toBasis.constr ℝ fun i => √(l i) • b i
  have hTb (i) : T (b i) = √(l i) • b i := by
    have := b.toBasis.constr_basis ℝ (fun i => √(l i) • b i) i
    rwa [b.coe_toBasis] at this
  have hin (v i) : ⟪T v, b i⟫ = √(l i) * ⟪v, b i⟫ := by
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    simp [hTb, sum_inner, real_inner_smul_left, orthonormal_iff_ite.1 b.orthonormal, mul_comm]
  have hsymm (v w) : ⟪T v, w⟫ = ⟪v, T w⟫ := by
    rw [← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner v (T w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hin, real_inner_comm (T w), hin, real_inner_comm w]
    ring
  have hsq (v) : T (T v) = C v := by
    have : T ∘ₗ T = (C : V →ₗ[ℝ] V) := b.toBasis.ext fun i => by
      simp [hTb, hb, smul_smul, Real.mul_self_sqrt (hl i).le]
    exact LinearMap.congr_fun this v
  have hpos (v) (hv : v ≠ 0) : 0 < ⟪T v, v⟫ := by
    rw [← b.sum_inner_mul_inner]
    have h (i) : ⟪T v, b i⟫ * ⟪b i, v⟫ = √(l i) * ⟪v, b i⟫ ^ 2 := by
      rw [hin, real_inner_comm v]; ring
    simp_rw [h]
    refine Finset.sum_pos' (fun i _ => by positivity) ?_
    by_contra! hc
    refine hv (b.repr.map_eq_zero_iff.1 (PiLp.ext fun i => ?_))
    have h1 := hc i (Finset.mem_univ i)
    have h2 := Real.sqrt_pos.2 (hl i)
    have h3 : ⟪v, b i⟫ ^ 2 = 0 := by nlinarith [sq_nonneg ⟪v, b i⟫]
    rw [b.repr_apply_apply, real_inner_comm]; exact pow_eq_zero_iff two_ne_zero |>.1 h3
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    by_contra h
    simpa [hv] using hpos v h
  exact ⟨(LinearEquiv.ofInjectiveEndo T hinj).toContinuousLinearEquiv, hsymm, hpos, hsq⟩

/-- Uniform ellipticity of a positive definite coefficient. -/
theorem exists_elliptic {C : V →L[ℝ] V} (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪C v, v⟫ := by
  obtain ⟨e, he, -, hsq⟩ := exists_sqrt hs hp
  set M := ‖(e.symm : V →L[ℝ] V)‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨(M ^ 2)⁻¹, by positivity, fun v => ?_⟩
  have h1 : ‖v‖ ≤ M * ‖e v‖ := by
    calc ‖v‖ = ‖(e.symm : V →L[ℝ] V) (e v)‖ := by simp
      _ ≤ ‖(e.symm : V →L[ℝ] V)‖ * ‖e v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * ‖e v‖ := by gcongr; simp [M]
  rw [← hsq, he, real_inner_self_eq_norm_sq, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  gcongr

end Coefficient

/-! ### Weak gradients and `H¹(K)` -/

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Smooth functions with compact support in the open set `U`. -/
structure IsTest (U : Set V) (φ : V → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  hasCompactSupport : HasCompactSupport φ
  tsupport_subset : tsupport φ ⊆ U

omit [FiniteDimensional ℝ V] in
theorem IsTest.memLp {U : Set V} {φ : V → ℝ} (h : IsTest U φ) (μ : Measure V)
    [IsFiniteMeasureOnCompacts μ] : MemLp φ 2 μ :=
  h.contDiff.continuous.memLp_of_hasCompactSupport h.hasCompactSupport

omit [FiniteDimensional ℝ V] in
theorem IsTest.memLp_fderiv {U : Set V} {φ : V → ℝ} (h : IsTest U φ) (w : V) (μ : Measure V)
    [IsFiniteMeasureOnCompacts μ] : MemLp (fun x => fderiv ℝ φ x w) 2 μ :=
  ((h.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (h.hasCompactSupport.fderiv_apply ℝ w)

omit [FiniteDimensional ℝ V] in
theorem IsTest.memLp_smul {U : Set V} {φ : V → ℝ} (h : IsTest U φ) (w : V) (μ : Measure V)
    [IsFiniteMeasureOnCompacts μ] : MemLp (fun x => φ x • w) 2 μ :=
  (h.contDiff.continuous.smul continuous_const).memLp_of_hasCompactSupport
    h.hasCompactSupport.smul_right

variable (K : Set V)

/-- Normalized volume on a convex body does not charge the boundary. -/
theorem ae_mem_interior (hK : Convex ℝ K) (hm : MeasurableSet K) :
    ∀ᵐ x ∂ProbabilityTheory.cond volume K, x ∈ interior K := by
  have h1 : ∀ᵐ x ∂ProbabilityTheory.cond volume K, x ∈ K := ProbabilityTheory.ae_cond_mem hm
  have h2 : ∀ᵐ x ∂ProbabilityTheory.cond volume K, x ∉ frontier K :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (measure_eq_zero_iff_ae_notMem.1 (hK.addHaar_frontier volume))
  filter_upwards [h1, h2] with x hx hx'
  rw [frontier, Set.mem_sdiff, not_and_not_right] at hx'
  exact hx' (subset_closure hx)

variable {K}

/-- An `L²` function on a convex body orthogonal to all test functions vanishes. -/
theorem ae_eq_zero_of_test (hK : Convex ℝ K) (hm : MeasurableSet K) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {g : V → G}
    (hg : MemLp g 2 (ProbabilityTheory.cond volume K))
    (h : ∀ φ, IsTest (interior K) φ → ∫ x, φ x • g x ∂ProbabilityTheory.cond volume K = 0) :
    g =ᵐ[ProbabilityTheory.cond volume K] 0 := by
  have := isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hg.integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn _)
    fun φ h1 h2 h3 => h φ ⟨h1, h2, h3⟩
  filter_upwards [this, ae_mem_interior K hK hm] with x h1 h2 using h1 h2

/-- The weak gradient on a convex body is unique almost everywhere. -/
theorem weakGrad_unique (hK : Convex ℝ K) (hm : MeasurableSet K) {f : V → ℝ} {G G' : V → V}
    (hG : MemLp G 2 (ProbabilityTheory.cond volume K))
    (hG' : MemLp G' 2 (ProbabilityTheory.cond volume K))
    (h : ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
        -∫ x, φ x * ⟪G x, w⟫ ∂ProbabilityTheory.cond volume K)
    (h' : ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
        -∫ x, φ x * ⟪G' x, w⟫ ∂ProbabilityTheory.cond volume K) :
    G =ᵐ[ProbabilityTheory.cond volume K] G' := by
  have key : (G - G') =ᵐ[ProbabilityTheory.cond volume K] 0 := by
    refine ae_eq_zero_of_test hK hm (hG.sub hG') fun φ hφ => ?_
    have hi {F : V → V} (hF : MemLp F 2 (ProbabilityTheory.cond volume K)) :
        Integrable (fun x => φ x • F x) (ProbabilityTheory.cond volume K) :=
      memLp_one_iff_integrable.1 (MemLp.smul (p := 2) (q := 2) (hφ.memLp _) hF)
    have hin {F : V → V} (hF : MemLp F 2 (ProbabilityTheory.cond volume K)) (w : V) :
        ⟪∫ x, φ x • F x ∂ProbabilityTheory.cond volume K, w⟫ =
          ∫ x, φ x * ⟪F x, w⟫ ∂ProbabilityTheory.cond volume K := by
      rw [real_inner_comm, ← integral_inner (hi hF)]
      simp [inner_smul_right, real_inner_comm]
    refine ext_inner_right ℝ fun w => ?_
    rw [hin (hG.sub hG'), inner_zero_left]
    have h1 := (h φ hφ w).symm.trans (h' φ hφ w)
    rw [neg_inj, ← hin hG, ← hin hG', ← sub_eq_zero, ← inner_sub_left,
      ← integral_sub (hi hG) (hi hG')] at h1
    rw [← hin (hG.sub hG'), ← h1]
    simp [smul_sub]
  filter_upwards [key] with x hx using sub_eq_zero.1 hx

variable (K)

/-- `L²` functions on `K`. -/
noncomputable abbrev L2 := Lp ℝ 2 (ProbabilityTheory.cond volume K)

/-- `L²` vector fields on `K`. -/
noncomputable abbrev L2V := Lp V 2 (ProbabilityTheory.cond volume K)

/-- `H¹(K)` as the space of pairs `(f, ∇f)`: the orthogonal complement in `L² × L²` of the vectors
`(∂_w φ, φ w)`. This makes it a Hilbert space; see `mem_sobolev` for the usual description. No
condition is imposed at the boundary. -/
noncomputable def sobolev : Submodule ℝ (WithLp 2 (L2 K × L2V K)) :=
  (Submodule.span ℝ {p | ∃ (φ : V → ℝ) (hφ : IsTest (interior K) φ) (w : V),
    p = WithLp.toLp 2 ((hφ.memLp_fderiv w _).toLp, (hφ.memLp_smul w _).toLp)})ᗮ

instance : CompleteSpace (sobolev K) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

variable {K}

theorem mem_sobolev {p : WithLp 2 (L2 K × L2V K)} :
    p ∈ sobolev K ↔ ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ x, p.fst x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
        -∫ x, φ x * ⟪p.snd x, w⟫ ∂ProbabilityTheory.cond volume K := by
  have key (φ) (hφ : IsTest (interior K) φ) (w : V) :
      ⟪WithLp.toLp 2 ((hφ.memLp_fderiv w _).toLp, (hφ.memLp_smul w _).toLp), p⟫ =
        ∫ x, p.fst x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K +
          ∫ x, φ x * ⟪p.snd x, w⟫ ∂ProbabilityTheory.cond volume K := by
    rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [(hφ.memLp_fderiv w (ProbabilityTheory.cond volume K)).coeFn_toLp] with x hx
      simp only [hx]
      simp
    · refine integral_congr_ae ?_
      filter_upwards [(hφ.memLp_smul w (ProbabilityTheory.cond volume K)).coeFn_toLp] with x hx
      simp only [hx]
      rw [real_inner_smul_left, real_inner_comm]
      rfl
  rw [sobolev, Submodule.mem_orthogonal]
  constructor
  · intro h φ hφ w
    rw [eq_neg_iff_add_eq_zero, ← key φ hφ w]
    exact h _ (Submodule.subset_span ⟨φ, hφ, w, rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨φ, hφ, w, rfl⟩ := hu
      rw [key φ hφ, h φ hφ w, neg_add_cancel]
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

/-- A function with an `L²` weak gradient defines an element of `H¹`. -/
theorem toLp_mem_sobolev {f : V → ℝ} {G : V → V} (hf : MemLp f 2 (ProbabilityTheory.cond volume K))
    (hG : MemLp G 2 (ProbabilityTheory.cond volume K))
    (h : ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
        -∫ x, φ x * ⟪G x, w⟫ ∂ProbabilityTheory.cond volume K) :
    WithLp.toLp 2 (hf.toLp, hG.toLp) ∈ sobolev K := by
  refine mem_sobolev.2 fun φ hφ w => ?_
  have h1 : ∫ x, hf.toLp f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
      ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K :=
    integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp only [hx])
  have h2 : ∫ x, φ x * ⟪hG.toLp G x, w⟫ ∂ProbabilityTheory.cond volume K =
      ∫ x, φ x * ⟪G x, w⟫ ∂ProbabilityTheory.cond volume K :=
    integral_congr_ae (hG.coeFn_toLp.mono fun x hx => by simp only [hx])
  exact h1.trans ((h φ hφ w).trans (congrArg _ h2.symm))

/-- Classical derivatives are weak derivatives: a `C¹` function on `V` restricts to `H¹(K)`. -/
theorem weakGrad_of_contDiff {f : V → ℝ} (hf : ContDiff ℝ 1 f) (φ : V → ℝ)
    (hφ : IsTest (interior K) φ) (w : V) :
    ∫ x, f x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
      -∫ x, φ x * ⟪(InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x), w⟫
        ∂ProbabilityTheory.cond volume K := by
  have h0 (g : V → ℝ) (hg : ∀ x ∉ interior K, g x = 0) :
      ∫ x, g x ∂ProbabilityTheory.cond volume K = (volume K)⁻¹.toReal * ∫ x, g x := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hg x fun h => hx (interior_subset h)
  have hz (x) (hx : x ∉ interior K) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset h)
  have hz' (x) (hx : x ∉ interior K) : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.tsupport_subset (tsupport_fderiv_subset ℝ h))
  simp only [InnerProductSpace.toDual_symm_apply]
  rw [h0 _ fun x hx => by simp [hz' x hx], h0 _ fun x hx => by simp [hz x hx], ← mul_neg]
  congr 1
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  have hc1 : Continuous fun x => fderiv ℝ φ x w :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : Continuous fun x => fderiv ℝ f x w :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [_root_.integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hc2.mul hφ1.continuous).integrable_of_hasCompactSupport hφ.hasCompactSupport.mul_left)
    ((hf.continuous.mul hc1).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport.fderiv_apply ℝ w).mul_left)
    ((hf.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport
      hφ.hasCompactSupport.mul_left)
    (fun x _ => hf.differentiable one_ne_zero x) fun x _ => hφ1.differentiable one_ne_zero x]
  simp [mul_comm]

end Sobolev

/-! ### Affine changes of variables -/

section Transport

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The affine change of variables `x ↦ a + e x`. -/
def chart (e : V ≃L[ℝ] W) (a : W) : V ≃ₜ W := e.toHomeomorph.trans (Homeomorph.addLeft a)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
@[simp] theorem chart_apply (e : V ≃L[ℝ] W) (a : W) (x : V) : chart e a x = a + e x := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
@[simp] theorem chart_symm_apply (e : V ≃L[ℝ] W) (a y : W) :
    (chart e a).symm y = e.symm (y - a) := by
  rw [Homeomorph.symm_apply_eq]; simp

variable (e : V ≃L[ℝ] W) (a : W) (K : Set W)

/-- Normalized volume is preserved by affine changes of variables; the Jacobian cancels. -/
theorem map_cond_volume :
    (ProbabilityTheory.cond volume (chart e a ⁻¹' K)).map (chart e a) =
      ProbabilityTheory.cond volume K := by
  have hm := (chart e a).measurableEmbedding
  obtain ⟨c, h0, htop, hc⟩ : ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      (volume : Measure V).map (chart e a) = c • (volume : Measure W) := by
    have hc := Measure.isAddLeftInvariant_eq_smul ((volume : Measure V).map e) (volume : Measure W)
    set c := Measure.addHaarScalarFactor ((volume : Measure V).map e) (volume : Measure W)
    have h0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
    refine ⟨c, by simpa using h0.ne', ENNReal.coe_ne_top, ?_⟩
    have : (chart e a : V → W) = (a + ·) ∘ e := rfl
    rw [this, ← Measure.map_map (measurable_const_add a) e.continuous.measurable, hc,
      Measure.map_smul _ (measurable_const_add a).aemeasurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
    rfl
  have hK : volume (chart e a ⁻¹' K) = c * volume K := by
    rw [← hm.map_apply, hc]; rfl
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
    Measure.map_smul _ hm.measurable.aemeasurable, ← hm.restrict_map, hc, hK,
    Measure.restrict_smul, smul_smul, ENNReal.mul_inv (.inl h0) (.inl htop), mul_right_comm,
    ENNReal.inv_mul_cancel h0 htop, one_mul]

theorem measurePreserving_chart :
    MeasurePreserving (chart e a) (ProbabilityTheory.cond volume (chart e a ⁻¹' K))
      (ProbabilityTheory.cond volume K) :=
  ⟨(chart e a).measurable, map_cond_volume e a K⟩

theorem integral_comp_chart {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : W → G) :
    ∫ x, f (chart e a x) ∂ProbabilityTheory.cond volume (chart e a ⁻¹' K) =
      ∫ y, f y ∂ProbabilityTheory.cond volume K :=
  (measurePreserving_chart e a K).integral_comp (chart e a).measurableEmbedding f

theorem memLp_comp_chart {G : Type*} [NormedAddCommGroup G] {p : ENNReal} {f : W → G} :
    MemLp (fun x => f (chart e a x)) p (ProbabilityTheory.cond volume (chart e a ⁻¹' K)) ↔
      MemLp f p (ProbabilityTheory.cond volume K) := by
  rw [← map_cond_volume e a K, (chart e a).measurableEmbedding.memLp_map_measure_iff]
  rfl

variable {K}

/-- Weak gradients pull back by `∇(f ∘ T) = eᵀ (∇f ∘ T)` for `T x = a + e x`. -/
theorem weakGrad_comp_chart {f : W → ℝ} {G : W → W}
    (h : ∀ φ, IsTest (interior K) φ → ∀ w,
      ∫ y, f y * fderiv ℝ φ y w ∂ProbabilityTheory.cond volume K =
        -∫ y, φ y * ⟪G y, w⟫ ∂ProbabilityTheory.cond volume K)
    {φ : V → ℝ} (hφ : IsTest (interior (chart e a ⁻¹' K)) φ) (w : V) :
    ∫ x, f (chart e a x) * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume (chart e a ⁻¹' K) =
      -∫ x, φ x * ⟪(e : V →L[ℝ] W).adjoint (G (chart e a x)), w⟫
        ∂ProbabilityTheory.cond volume (chart e a ⁻¹' K) := by
  set T := chart e a
  let ψ : W → ℝ := φ ∘ T.symm
  have hψ (x) : ψ (T x) = φ x := by simp [ψ]
  have hTsymm : ContDiff ℝ ∞ (T.symm : W → V) := by
    have : (T.symm : W → V) = fun y => e.symm (y - a) := funext (chart_symm_apply e a)
    rw [this]; fun_prop
  have hψs : ContDiff ℝ ∞ ψ := hφ.contDiff.comp hTsymm
  have hd (x) : fderiv ℝ φ x w = fderiv ℝ ψ (T x) (e w) := by
    have h1 : φ = ψ ∘ T := funext fun x => (hψ x).symm
    have h2 : HasFDerivAt T (e : V →L[ℝ] W) x := e.hasFDerivAt.const_add a
    conv_lhs => rw [h1]
    rw [((hψs.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x h2).fderiv]
    rfl
  have hts : tsupport ψ ⊆ interior K := by
    have : tsupport ψ ⊆ T.symm ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ T.symm.continuous
    intro y hy
    have h3 := hφ.tsupport_subset (this hy)
    rw [← T.preimage_interior] at h3
    simpa using h3
  have key := h ψ ⟨hψs, hφ.hasCompactSupport.comp_homeomorph T.symm, hts⟩ (e w)
  rw [← integral_comp_chart e a K, ← integral_comp_chart e a K] at key
  simp_rw [hd]
  rw [key]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ψ (T x) * _ = φ x * ⟪(e : V →L[ℝ] W).adjoint _, w⟫
  rw [hψ, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The energy is transported when `C = e C' eᵀ`. In particular `C' = 1` for the square root. -/
theorem form_comp_chart {C : W →L[ℝ] W} {C' : V →L[ℝ] V}
    (hC : ∀ w, C w = e (C' ((e : V →L[ℝ] W).adjoint w))) (G H : W → W) :
    ∫ x, ⟪C' ((e : V →L[ℝ] W).adjoint (G (chart e a x))),
        (e : V →L[ℝ] W).adjoint (H (chart e a x))⟫
        ∂ProbabilityTheory.cond volume (chart e a ⁻¹' K) =
      ∫ y, ⟪C (G y), H y⟫ ∂ProbabilityTheory.cond volume K := by
  rw [← integral_comp_chart e a K]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.adjoint_inner_right, hC]
  rfl

end Transport

/-! ### Exponentials of bounded operators -/

section Yosida

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem hasDerivAt_exp_neg (A : H →L[ℝ] H) (f : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • A) f)
      (-(NormedSpace.exp ((-t) • A) (A f))) t := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • A))
      ((-1 : ℝ) • (NormedSpace.exp ((-t) • A) * A)) t :=
    (hasDerivAt_exp_smul_const A (-t)).scomp t (hasDerivAt_neg t)
  have h2 := h1.clm_apply (hasDerivAt_const t f)
  simpa using h2

omit [CompleteSpace H] in
theorem commute_exp {A B : H →L[ℝ] H} (h : Commute A B) (s t : ℝ) :
    Commute (NormedSpace.exp (s • A)) (NormedSpace.exp (t • B)) :=
  ((h.smul_left s).smul_right t).exp

theorem norm_exp_le (A : H →L[ℝ] H) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine h1.norm_le_of_bounded h2 fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  gcongr
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' A hn

/-- Two commuting contraction semigroups differ by at most `t` times the difference of the
generators. -/
theorem norm_exp_sub_exp_le {A B : H →L[ℝ] H} (h : Commute A B)
    (hA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t) • A)‖ ≤ 1)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((-t) • B)‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖NormedSpace.exp ((-t) • A) f - NormedSpace.exp ((-t) • B) f‖ ≤ t * ‖A f - B f‖ := by
  let φ : ℝ → H := fun s => NormedSpace.exp ((-s) • A) (NormedSpace.exp ((-(t - s)) • B) f)
  have hd (s : ℝ) : HasDerivAt φ
      (NormedSpace.exp ((-s) • A) (NormedSpace.exp ((-(t - s)) • B) (B f - A f))) s := by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • A))
        ((-1 : ℝ) • (NormedSpace.exp ((-s) • A) * A)) s :=
      (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-(t - s)) • B) f)
        ((-1 : ℝ) • -(NormedSpace.exp ((-(t - s)) • B) (B f))) s :=
      (hasDerivAt_exp_neg B f (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    have h3 := h1.clm_apply h2
    have h4 : A (NormedSpace.exp ((-(t - s)) • B) f) = NormedSpace.exp ((-(t - s)) • B) (A f) :=
      DFunLike.congr_fun ((h.smul_right (-(t - s))).exp_right).eq f
    refine h3.congr_deriv ?_
    rw [_root_.smul_apply, _root_.mul_apply_eq_comp, h4, map_sub, map_sub, map_smul, map_neg]
    module
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := ‖A f - B f‖)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => ?_) t (right_mem_Icc.2 ht)
  · simpa [φ, mul_comm] using key
  · calc _ ≤ 1 * (1 * ‖B f - A f‖) := by
          refine (ContinuousLinearMap.le_of_opNorm_le _ (hA s hs.1) _).trans ?_
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (hB _ (sub_nonneg.2 hs.2.le)) _
      _ = _ := by rw [one_mul, one_mul, norm_sub_rev]

/-- Smoothing for a bounded nonnegative symmetric generator, with a constant independent of its
norm. -/
theorem norm_generator_exp_le {A : H →L[ℝ] H} (hs : ∀ f g, ⟪A f, g⟫ = ⟪f, A g⟫)
    (hp : ∀ f, 0 ≤ ⟪A f, f⟫) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    t * ‖NormedSpace.exp ((-t) • A) (A f)‖ ≤ ‖f‖ := by
  let x : ℝ → H → H := fun s g => NormedSpace.exp ((-s) • A) g
  have hd (g) (s) : HasDerivAt (fun s => x s g) (-(x s (A g))) s := hasDerivAt_exp_neg A g s
  have hc (s g) : A (x s g) = x s (A g) :=
    DFunLike.congr_fun (((Commute.refl A).smul_right (-s)).exp_right).eq g
  let Φ : ℝ → ℝ := fun s => ⟪x s f, x s f⟫ + 2 * s * ⟪x s (A f), x s f⟫ +
    2 * s ^ 2 * ⟪x s (A f), x s (A f)⟫
  have hΦ (s : ℝ) : HasDerivAt Φ (-(4 * s ^ 2 * ⟪A (x s (A f)), x s (A f)⟫)) s := by
    have h0 := hd f s
    have h1 := hd (A f) s
    have h2 := ((h0.inner ℝ h0).add
      (((hasDerivAt_id s).const_mul 2).mul (h1.inner ℝ h0))).add
      (((hasDerivAt_pow 2 s).const_mul 2).mul (h1.inner ℝ h1))
    refine h2.congr_deriv ?_
    have h3 : ⟪x s (A (A f)), x s f⟫ = ⟪x s (A f), x s (A f)⟫ := by rw [← hc, hs, hc]
    have h4 := real_inner_comm (x s f) (x s (A f))
    have h5 := real_inner_comm (x s (A f)) (x s (A (A f)))
    simp only [inner_neg_left, inner_neg_right, h3, hc, id]
    push_cast
    linear_combination h4 + 2 * s ^ 2 * h5
  have hanti : AntitoneOn Φ (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s _ => (hΦ s).continuousAt.continuousWithinAt)
    (fun s _ => (hΦ s).differentiableAt.differentiableWithinAt) fun s _ => by
      rw [(hΦ s).deriv]
      have := hp (x s (A f))
      rw [neg_nonpos]; positivity
  have h1 := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have h2 : 0 ≤ ⟪x t (A f), x t f⟫ := by rw [← hc]; exact hp _
  have h3 : Φ 0 = ‖f‖ ^ 2 := by simp [Φ, x]
  have h4 : 0 ≤ ⟪x t f, x t f⟫ := real_inner_self_nonneg
  rw [h3] at h1
  simp only [Φ, real_inner_self_eq_norm_sq (x t (A f))] at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  change (t * ‖x t (A f)‖) ^ 2 ≤ _
  have h5 : 0 ≤ t * ⟪x t (A f), x t f⟫ := mul_nonneg ht h2
  nlinarith [sq_nonneg (t * ‖x t (A f)‖)]

end Yosida

/-! ### Closed forms, resolvents and semigroups -/

/-- A closed nonnegative symmetric form on the Hilbert space `H`, given by its form domain `D` as a
Hilbert space, the inclusion `ι : D → H` and the form `a` on `D`. Closedness is the completeness of
`D` together with `coercive`. -/
structure ClosedForm (H D : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] where
  ι : D →L[ℝ] H
  a : D →L[ℝ] D →L[ℝ] ℝ
  symm : ∀ u v, a u v = a v u
  nonneg : ∀ u, 0 ≤ a u u
  coercive : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ a u u + ‖ι u‖ ^ 2

namespace ClosedForm

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] (Q : ClosedForm H D)

/-- The shifted form `a + α ⟪·, ·⟫`. -/
noncomputable def shift (α : ℝ) : D →L[ℝ] D →L[ℝ] ℝ :=
  let i : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  Q.a + α • i.bilinearComp Q.ι Q.ι

omit [CompleteSpace H] [CompleteSpace D] in
@[simp] theorem shift_apply (α : ℝ) (u v : D) :
    Q.shift α u v = Q.a u v + α * ⟪Q.ι u, Q.ι v⟫ := by
  rfl

omit [CompleteSpace H] [CompleteSpace D] in
theorem isCoercive_shift {α : ℝ} (hα : 0 < α) : IsCoercive (Q.shift α) := by
  obtain ⟨c, hc, h⟩ := Q.coercive
  refine ⟨min 1 α * c, by positivity, fun u => ?_⟩
  have h1 := Q.nonneg u
  have h2 := h u
  rw [shift_apply, real_inner_self_eq_norm_sq, mul_assoc, mul_assoc, ← sq]
  calc min 1 α * (c * ‖u‖ ^ 2) ≤ min 1 α * (Q.a u u + ‖Q.ι u‖ ^ 2) := by gcongr
    _ = min 1 α * Q.a u u + min 1 α * ‖Q.ι u‖ ^ 2 := by ring
    _ ≤ 1 * Q.a u u + α * ‖Q.ι u‖ ^ 2 := by
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ = _ := by rw [one_mul]

open Classical in
/-- The solution operator `g ↦ u` of `a u v + α ⟪u, v⟫ = ⟪g, v⟫` (zero if `α ≤ 0`). -/
noncomputable def sol (α : ℝ) : H →L[ℝ] D :=
  if hα : 0 < α then
    ((Q.isCoercive_shift hα).continuousLinearEquivOfBilin.symm : D →L[ℝ] D) ∘L Q.ι.adjoint
  else 0

/-- The resolvent `(α + A)⁻¹`. -/
noncomputable def res (α : ℝ) : H →L[ℝ] H := Q.ι ∘L Q.sol α

theorem res_apply (α : ℝ) (g : H) : Q.res α g = Q.ι (Q.sol α g) := rfl

variable {Q} {α β : ℝ}

/-- The weak equation of the resolvent. -/
theorem sol_spec (hα : 0 < α) (g : H) (v : D) :
    Q.a (Q.sol α g) v + α * ⟪Q.res α g, Q.ι v⟫ = ⟪g, Q.ι v⟫ := by
  have h := (Q.isCoercive_shift hα).continuousLinearEquivOfBilin_apply (Q.sol α g) v
  rw [shift_apply] at h
  rw [res_apply, ← h, sol, dite_eq_left hα]
  simp [ContinuousLinearMap.adjoint_inner_left]

theorem eq_sol (hα : 0 < α) {g : H} {u : D}
    (h : ∀ v, Q.a u v + α * ⟪Q.ι u, Q.ι v⟫ = ⟪g, Q.ι v⟫) : u = Q.sol α g := by
  obtain ⟨c, hc, hcoer⟩ := Q.isCoercive_shift hα
  have h0 : Q.shift α (u - Q.sol α g) (u - Q.sol α g) = 0 := by
    have (v : D) : Q.shift α (u - Q.sol α g) v = 0 := by
      have := sol_spec hα (Q := Q) g v
      rw [res_apply] at this
      rw [map_sub, _root_.sub_apply, shift_apply, shift_apply, h, this, sub_self]
    exact this _
  have h1 := hcoer (u - Q.sol α g)
  rw [h0, mul_assoc] at h1
  have h2 : ‖u - Q.sol α g‖ * ‖u - Q.sol α g‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  exact sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 (h2.antisymm (mul_self_nonneg _))))

/-- Existence and uniqueness for the weak resolvent equation. -/
theorem existsUnique_sol (hα : 0 < α) (g : H) :
    ∃! u : D, ∀ v, Q.a u v + α * ⟪Q.ι u, Q.ι v⟫ = ⟪g, Q.ι v⟫ :=
  ⟨Q.sol α g, sol_spec hα g, fun _ h => eq_sol hα h⟩

theorem res_energy (hα : 0 < α) (g : H) :
    Q.a (Q.sol α g) (Q.sol α g) + α * ‖Q.res α g‖ ^ 2 = ⟪g, Q.res α g⟫ := by
  rw [← real_inner_self_eq_norm_sq]; exact sol_spec hα g (Q.sol α g)

theorem norm_res_apply_le (hα : 0 < α) (g : H) : α * ‖Q.res α g‖ ≤ ‖g‖ := by
  rcases (norm_nonneg (Q.res α g)).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg g
  have h1 := res_energy hα (Q := Q) g
  have h2 := Q.nonneg (Q.sol α g)
  have h3 := real_inner_le_norm g (Q.res α g)
  refine le_of_mul_le_mul_right ?_ h
  nlinarith

theorem energy_sol_le (hα : 0 < α) (g : H) :
    α * Q.a (Q.sol α g) (Q.sol α g) ≤ ‖g‖ ^ 2 := by
  have h1 := res_energy hα (Q := Q) g
  have h3 := real_inner_le_norm g (Q.res α g)
  have h4 := norm_res_apply_le hα (Q := Q) g
  have h5 : α * Q.a (Q.sol α g) (Q.sol α g) ≤ ‖g‖ * (α * ‖Q.res α g‖) := by
    nlinarith [sq_nonneg (α * ‖Q.res α g‖)]
  exact h5.trans (by rw [sq]; gcongr)

theorem res_symm (hα : 0 < α) (g h : H) : ⟪Q.res α g, h⟫ = ⟪g, Q.res α h⟫ := by
  have h1 := sol_spec hα (Q := Q) g (Q.sol α h)
  have h2 := sol_spec hα (Q := Q) h (Q.sol α g)
  rw [← res_apply] at h1 h2
  rw [real_inner_comm, ← h1, ← h2, Q.symm, real_inner_comm (Q.res α g)]

theorem res_nonneg (hα : 0 < α) (g : H) : 0 ≤ ⟪g, Q.res α g⟫ := by
  rw [← res_energy hα]
  have := Q.nonneg (Q.sol α g)
  positivity

/-- The resolvent identity, already in the form domain. -/
theorem sol_sub_sol (hα : 0 < α) (hβ : 0 < β) (g : H) :
    Q.sol α g - Q.sol β g = (β - α) • Q.sol α (Q.res β g) := by
  have h : Q.sol β g + (β - α) • Q.sol α (Q.res β g) = Q.sol α g := eq_sol hα fun v => by
    have h1 := sol_spec hβ (Q := Q) g v
    have h2 := sol_spec hα (Q := Q) (Q.res β g) v
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, inner_add_left, real_inner_smul_left, ← res_apply]
    linear_combination h1 + (β - α) * h2
  rw [← h, add_sub_cancel_left]

theorem res_sub_res (hα : 0 < α) (hβ : 0 < β) (g : H) :
    Q.res α g - Q.res β g = (β - α) • Q.res α (Q.res β g) := by
  simp only [res_apply, ← map_sub, ← map_smul, sol_sub_sol hα hβ]

theorem res_comm (hα : 0 < α) (hβ : 0 < β) : Commute (Q.res α) (Q.res β) := by
  rcases eq_or_ne α β with rfl | hne
  · exact Commute.refl _
  ext g
  have h1 := res_sub_res hα hβ (Q := Q) g
  have h2 := res_sub_res hβ hα (Q := Q) g
  rw [← neg_sub, h1, ← neg_smul, neg_sub] at h2
  exact (smul_right_injective H (sub_ne_zero.2 hne)) h2

/-- The resolvent determines its argument when the form is densely defined. -/
theorem res_injective (hd : DenseRange Q.ι) (hα : 0 < α) : Function.Injective (Q.res α) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  have h0 : Q.a (Q.sol α g) (Q.sol α g) = 0 := by
    have := res_energy hα (Q := Q) g
    simpa [hg] using this
  have h1 : Q.sol α g = 0 := by
    obtain ⟨c, hc, h⟩ := Q.coercive
    have h2 := h (Q.sol α g)
    rw [h0, ← res_apply, hg, norm_zero] at h2
    have h3 : ‖Q.sol α g‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by simpa using h2) hc
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3.antisymm (sq_nonneg _)))
  refine hd.eq_zero_of_inner_left ℝ fun v => ?_
  have := sol_spec hα (Q := Q) g v
  simpa [h1, hg] using this.symm

/-- `R_α g` is the unique minimizer of `a u u + α ‖u‖² - 2 ⟪g, u⟫`. -/
theorem functional_eq (hα : 0 < α) (g : H) (u : D) :
    Q.a u u + α * ‖Q.ι u‖ ^ 2 - 2 * ⟪g, Q.ι u⟫ =
      (Q.a (Q.sol α g) (Q.sol α g) + α * ‖Q.res α g‖ ^ 2 - 2 * ⟪g, Q.res α g⟫) +
        (Q.a (u - Q.sol α g) (u - Q.sol α g) + α * ‖Q.ι u - Q.res α g‖ ^ 2) := by
  have h1 := sol_spec hα (Q := Q) g u
  have h2 := res_energy hα (Q := Q) g
  have h3 := norm_sub_sq_real (Q.ι u) (Q.res α g)
  have h4 : Q.a (u - Q.sol α g) (u - Q.sol α g) =
      Q.a u u - 2 * Q.a (Q.sol α g) u + Q.a (Q.sol α g) (Q.sol α g) := by
    simp only [map_sub, _root_.sub_apply, Q.symm u (Q.sol α g)]
    ring
  rw [real_inner_comm] at h3
  rw [h3, h4]
  linear_combination 2 * h1 - 2 * h2

/-- A compact embedding of the form domain gives compact resolvents. -/
theorem isCompactOperator_res (h : IsCompactOperator Q.ι) (α : ℝ) :
    IsCompactOperator (Q.res α) := h.comp_clm (Q.sol α)

/-- Vectors of zero energy are eigenvectors of the resolvent with eigenvalue `1 / α`. -/
theorem res_of_energy_eq_zero (hα : 0 < α) {u : D} (hu : ∀ v, Q.a u v = 0) :
    Q.res α (Q.ι u) = α⁻¹ • Q.ι u := by
  have : α⁻¹ • u = Q.sol α (Q.ι u) := eq_sol hα fun v => by
    simp [hu, real_inner_smul_left, hα.ne']
  rw [res_apply, ← this, map_smul]

theorem norm_smul_res_sub_le (hα : 0 < α) (v : D) :
    ‖α • Q.res α (Q.ι v) - Q.ι v‖ ^ 2 ≤ Q.a v v / (4 * α) := by
  set w := α • Q.sol α (Q.ι v) - v with hw
  have hwι : Q.ι w = α • Q.res α (Q.ι v) - Q.ι v := by simp [w, res_apply]
  have h1 : Q.a w w + α * ‖Q.ι w‖ ^ 2 = -Q.a v w := by
    have := sol_spec hα (Q := Q) (Q.ι v) w
    rw [← real_inner_self_eq_norm_sq]
    have e1 : Q.a w w = Q.a (α • Q.sol α (Q.ι v) - v) w := rfl
    have e2 : ⟪Q.ι w, Q.ι w⟫ = ⟪α • Q.res α (Q.ι v) - Q.ι v, Q.ι w⟫ := by rw [← hwι]
    rw [e1, e2]
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, inner_sub_left, real_inner_smul_left]
    linear_combination α * this
  have h2 : 0 ≤ Q.a w w + Q.a v w + Q.a v v / 4 := by
    have := Q.nonneg (w + (1 / 2 : ℝ) • v)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, Q.symm w v] at this
    linarith
  rw [← hwι, le_div_iff₀ (by positivity)]
  linarith

theorem norm_smul_res_le (hα : 0 < α) (g : H) : ‖α • Q.res α g‖ ≤ ‖g‖ := by
  rw [norm_smul, Real.norm_of_nonneg hα.le]; exact norm_res_apply_le hα g

/-- `α R_α → 1` strongly as `α → ∞`. -/
theorem tendsto_smul_res (hd : DenseRange Q.ι) (g : H) :
    Tendsto (fun α : ℝ => α • Q.res α g) atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv⟩ := hd.exists_dist_lt g (show 0 < ε / 3 by positivity)
  rw [dist_eq_norm] at hv
  have h1 : Tendsto (fun α : ℝ => Q.a v v / (4 * α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [h1.eventually_lt_const (show 0 < (ε / 3) ^ 2 by positivity),
    eventually_gt_atTop 0] with α h2 hα
  have h3 : ‖α • Q.res α (Q.ι v) - Q.ι v‖ < ε / 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) ((norm_smul_res_sub_le hα v).trans_lt h2)
  have h4 : ‖α • Q.res α (g - Q.ι v)‖ < ε / 3 := (norm_smul_res_le hα _).trans_lt hv
  rw [dist_eq_norm]
  calc ‖α • Q.res α g - g‖
      = ‖α • Q.res α (g - Q.ι v) + (α • Q.res α (Q.ι v) - Q.ι v) - (g - Q.ι v)‖ := by
        congr 1; rw [map_sub, smul_sub]; abel
    _ ≤ ‖α • Q.res α (g - Q.ι v)‖ + ‖α • Q.res α (Q.ι v) - Q.ι v‖ + ‖g - Q.ι v‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

end ClosedForm

namespace ClosedForm

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] (Q : ClosedForm H D)

/-- The Yosida approximation `l (1 - l R_l)` of the generator. -/
noncomputable def yosida (l : ℝ) : H →L[ℝ] H := l • (1 - l • Q.res l)

/-- The semigroup of the Yosida approximation. -/
noncomputable def approx (l t : ℝ) : H →L[ℝ] H := NormedSpace.exp ((-t) • Q.yosida l)

variable {Q}

theorem yosida_apply (l : ℝ) (f : H) : Q.yosida l f = l • (f - l • Q.res l f) := rfl

theorem yosida_symm {l : ℝ} (hl : 0 < l) (f g : H) :
    ⟪Q.yosida l f, g⟫ = ⟪f, Q.yosida l g⟫ := by
  simp only [yosida_apply, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, res_symm hl]

theorem yosida_nonneg {l : ℝ} (hl : 0 < l) (f : H) : 0 ≤ ⟪Q.yosida l f, f⟫ := by
  have h1 := real_inner_le_norm (l • Q.res l f) f
  have h2 := norm_smul_res_le hl (Q := Q) f
  rw [yosida_apply, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  refine mul_nonneg hl.le (sub_nonneg.2 (h1.trans ?_))
  rw [sq]; gcongr

theorem yosida_comm {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : Commute (Q.yosida l) (Q.yosida m) :=
  (((Commute.one_left _).sub_left (((Commute.one_right _).sub_right
    ((res_comm hl hm).smul_right m)).smul_left l)).smul_left l).smul_right m

theorem yosida_comm_res {l m : ℝ} (hl : 0 < l) (hm : 0 < m) : Commute (Q.yosida l) (Q.res m) :=
  ((Commute.one_left _).sub_left ((res_comm hl hm).smul_left l)).smul_left l

/-- On the range of the resolvent the approximations are `l R_l` applied to the generator. -/
theorem yosida_res {l : ℝ} (hl : 0 < l) (g : H) :
    Q.yosida l (Q.res 1 g) = l • Q.res l (g - Q.res 1 g) := by
  have h := res_sub_res hl one_pos (Q := Q) g
  rw [yosida_apply, map_sub, eq_add_of_sub_eq h]
  module

theorem approx_eq (l t : ℝ) :
    Q.approx l t = Real.exp (-(t * l)) • NormedSpace.exp ((t * l ^ 2) • Q.res l) := by
  have h : (-t) • Q.yosida l = (-(t * l)) • (1 : H →L[ℝ] H) + (t * l ^ 2) • Q.res l := by
    rw [yosida]; module
  have h1 : NormedSpace.exp ((-(t * l)) • (1 : H →L[ℝ] H)) = Real.exp (-(t * l)) • 1 := by
    have := (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := H →L[ℝ] H) (-(t * l))).symm
    rwa [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← Real.exp_eq_exp_ℝ] at this
  let : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [approx, h, NormedSpace.exp_add_of_commute ((Commute.one_left _).smul_left _), h1,
    smul_mul_assoc, one_mul]

theorem norm_approx_le {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) : ‖Q.approx l t‖ ≤ 1 := by
  have h1 : ‖(t * l ^ 2) • Q.res l‖ ≤ t * l := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have := norm_res_apply_le hl (Q := Q) g
    rw [_root_.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc t * l ^ 2 * ‖Q.res l g‖ = t * l * (l * ‖Q.res l g‖) := by ring
      _ ≤ t * l * ‖g‖ := by gcongr
  rw [approx_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-(t * l)) * Real.exp (t * l) := by
        gcongr
        exact (norm_exp_le _).trans (Real.exp_le_exp.2 h1)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem norm_approx_apply_le {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (f : H) :
    ‖Q.approx l t f‖ ≤ ‖f‖ := by
  simpa using ContinuousLinearMap.le_of_opNorm_le _ (norm_approx_le hl ht) f

theorem norm_approx_sub_le {l m t : ℝ} (hl : 0 < l) (hm : 0 < m) (ht : 0 ≤ t) (f : H) :
    ‖Q.approx l t f - Q.approx m t f‖ ≤ t * ‖Q.yosida l f - Q.yosida m f‖ :=
  norm_exp_sub_exp_le (yosida_comm hl hm) (fun _ h => norm_approx_le hl h)
    (fun _ h => norm_approx_le hm h) ht f

theorem norm_approx_sub_self_le {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (f : H) :
    ‖Q.approx l t f - f‖ ≤ t * ‖Q.yosida l f‖ := by
  simpa [approx] using norm_exp_sub_exp_le (Commute.zero_right (Q.yosida l))
    (fun _ h => norm_approx_le hl h) (fun s _ => by
      rw [smul_zero, NormedSpace.exp_zero]; exact ContinuousLinearMap.norm_id_le) ht f

theorem denseRange_res (hd : DenseRange Q.ι) : DenseRange (Q.res 1) := fun g => by
  refine mem_closure_of_tendsto (tendsto_smul_res hd g) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h := res_sub_res one_pos hl (Q := Q) g
  refine ⟨l • (g - (l - 1) • Q.res l g), ?_⟩
  rw [map_smul, map_sub, map_smul, ← h, sub_sub_cancel]

theorem tendsto_yosida_res (hd : DenseRange Q.ι) (g : H) :
    Tendsto (fun l => Q.yosida l (Q.res 1 g)) atTop (𝓝 (g - Q.res 1 g)) :=
  (tendsto_smul_res hd _).congr' <| by
    filter_upwards [eventually_gt_atTop 0] with l hl using (yosida_res hl g).symm

theorem exists_tendsto_approx (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ∃ g, Tendsto (fun l => Q.approx l t f) atTop (𝓝 g) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨g, hg⟩ := (denseRange_res hd).exists_dist_lt f (show 0 < ε / 4 by positivity)
  rw [dist_eq_norm] at hg
  set p := Q.res 1 g
  have hη : 0 < ε / (4 * (t + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((Metric.tendsto_nhds.1 (tendsto_yosida_res hd g)) _ hη).and
    (eventually_gt_atTop 0))
  refine ⟨N, fun l hl => ?_⟩
  obtain ⟨h1, hl0⟩ := hN l hl
  obtain ⟨h2, hN0⟩ := hN N le_rfl
  rw [dist_eq_norm] at h1 h2 ⊢
  have h3 : ‖Q.approx l t p - Q.approx N t p‖ < ε / 2 := by
    calc _ ≤ t * ‖Q.yosida l p - Q.yosida N p‖ := norm_approx_sub_le hl0 hN0 ht p
      _ ≤ t * (ε / (4 * (t + 1)) + ε / (4 * (t + 1))) := by
        gcongr
        rw [← sub_sub_sub_cancel_right _ _ (g - Q.res 1 g)]
        exact (norm_sub_le _ _).trans (add_le_add h1.le h2.le)
      _ = ε / 2 * (t / (t + 1)) := by field_simp; ring
      _ < ε / 2 * 1 := by gcongr; rw [div_lt_one (by positivity)]; linarith
      _ = ε / 2 := mul_one _
  calc ‖Q.approx l t f - Q.approx N t f‖
      = ‖Q.approx l t (f - p) + (Q.approx l t p - Q.approx N t p) - Q.approx N t (f - p)‖ := by
        congr 1; rw [map_sub, map_sub]; abel
    _ ≤ ‖Q.approx l t (f - p)‖ + ‖Q.approx l t p - Q.approx N t p‖ + ‖Q.approx N t (f - p)‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε / 4 + ε / 2 + ε / 4 := by
        gcongr
        · exact (norm_approx_apply_le hl0 ht _).trans_lt hg
        · exact (norm_approx_apply_le hN0 ht _).trans_lt hg
    _ = ε := by ring

variable (Q) in
open Classical in
/-- The semigroup `exp (-t A)` for `t ≥ 0`, the strong limit of the Yosida approximations. -/
noncomputable def heat (t : ℝ) : H →L[ℝ] H :=
  if h : ∃ T : H →L[ℝ] H, ∀ f, Tendsto (fun l => Q.approx l t f) atTop (𝓝 (T f)) then h.choose
  else 0

theorem tendsto_approx (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    Tendsto (fun l => Q.approx l t f) atTop (𝓝 (Q.heat t f)) := by
  have h : ∃ T : H →L[ℝ] H, ∀ f, Tendsto (fun l => Q.approx l t f) atTop (𝓝 (T f)) := by
    choose T hT using exists_tendsto_approx hd ht (Q := Q)
    refine ⟨LinearMap.mkContinuous
      { toFun := T
        map_add' := fun f g => tendsto_nhds_unique (hT (f + g)) <| by
          simpa using (hT f).add (hT g)
        map_smul' := fun c f => tendsto_nhds_unique (hT (c • f)) <| by
          simpa using (hT f).const_smul c } 1 fun f => ?_, hT⟩
    rw [one_mul]
    refine le_of_tendsto (hT f).norm ?_
    filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_apply_le hl ht f
  rw [heat, dite_eq_left h]
  exact h.choose_spec f

theorem norm_heat_apply_le (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    ‖Q.heat t f‖ ≤ ‖f‖ :=
  le_of_tendsto (tendsto_approx hd ht f).norm <| by
    filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_apply_le hl ht f

theorem heat_zero (hd : DenseRange Q.ι) : Q.heat 0 = 1 := by
  ext f
  refine tendsto_nhds_unique (tendsto_approx hd le_rfl f) ?_
  simp [approx]

/-- The semigroup law. -/
theorem heat_add (hd : DenseRange Q.ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : H) :
    Q.heat (s + t) f = Q.heat s (Q.heat t f) := by
  refine tendsto_nhds_unique (tendsto_approx hd (add_nonneg hs ht) f) ?_
  have h1 : Tendsto (fun l => Q.approx l s (Q.approx l t f - Q.heat t f)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun l => ‖Q.approx l t f - Q.heat t f‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_approx hd ht f))
    filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_apply_le hl hs _
  have h2 := h1.add (tendsto_approx hd hs (Q.heat t f))
  rw [zero_add] at h2
  refine h2.congr fun l => ?_
  let : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h3 : Q.approx l (s + t) = Q.approx l s * Q.approx l t := by
    rw [approx, neg_add, add_smul,
      NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]
    rfl
  rw [h3, _root_.mul_apply_eq_comp, map_sub, sub_add_cancel]

theorem approx_symm {l : ℝ} (hl : 0 < l) (t : ℝ) (f g : H) :
    ⟪Q.approx l t f, g⟫ = ⟪f, Q.approx l t g⟫ := by
  have h : IsSelfAdjoint (Q.approx l t) := by
    have h1 : IsSelfAdjoint (Q.yosida l) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (yosida_symm hl)
    have h2 : IsSelfAdjoint ((-t) • Q.yosida l) := (IsSelfAdjoint.all (-t)).smul h1
    exact h2.exp
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h f g

theorem heat_symm (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f g : H) :
    ⟪Q.heat t f, g⟫ = ⟪f, Q.heat t g⟫ := by
  refine tendsto_nhds_unique ((tendsto_approx hd ht f).inner tendsto_const_nhds) ?_
  refine (tendsto_const_nhds.inner (tendsto_approx hd ht g)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl using (approx_symm hl t f g).symm

theorem heat_res (hd : DenseRange Q.ι) {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) (f : H) :
    Q.heat t (Q.res α f) = Q.res α (Q.heat t f) := by
  refine tendsto_nhds_unique (tendsto_approx hd ht _) ?_
  refine (((Q.res α).continuous.tendsto _).comp (tendsto_approx hd ht f)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h : Commute ((-t) • Q.yosida l) (Q.res α) := (yosida_comm_res hl hα).smul_left (-t)
  have h' : Commute (Q.approx l t) (Q.res α) := h.exp_left
  exact (DFunLike.congr_fun h'.eq f).symm

/-- Vectors of zero energy, in particular constants, are preserved. -/
theorem heat_of_energy_eq_zero (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) {u : D}
    (hu : ∀ v, Q.a u v = 0) : Q.heat t (Q.ι u) = Q.ι u := by
  refine tendsto_nhds_unique (tendsto_approx hd ht _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h := norm_approx_sub_self_le hl ht (Q := Q) (Q.ι u)
  rw [yosida_apply, res_of_energy_eq_zero hl hu, smul_smul, mul_inv_cancel₀ hl.ne', one_smul,
    sub_self, smul_zero, norm_zero, mul_zero] at h
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm

theorem norm_heat_res_sub_le (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (g : H) :
    ‖Q.heat t (Q.res 1 g) - Q.res 1 g‖ ≤ t * ‖g - Q.res 1 g‖ :=
  le_of_tendsto_of_tendsto ((tendsto_approx hd ht _).sub_const _).norm
    ((tendsto_yosida_res hd g).norm.const_mul t) <| by
      filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_sub_self_le hl ht _

/-- Strong continuity at time zero. -/
theorem tendsto_heat_zero (hd : DenseRange Q.ι) (f : H) :
    Tendsto (fun t => Q.heat t f) (𝓝[≥] 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg⟩ := (denseRange_res hd).exists_dist_lt f (show 0 < ε / 3 by positivity)
  rw [dist_eq_norm] at hg
  set p := Q.res 1 g
  have h1 : Tendsto (fun t : ℝ => t * ‖g - p‖) (𝓝[≥] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * ‖g - p‖) (𝓝 0) (𝓝 (0 * ‖g - p‖)) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_lt_const (show 0 < ε / 3 by positivity),
    self_mem_nhdsWithin] with t h2 ht
  rw [dist_eq_norm]
  calc ‖Q.heat t f - f‖ = ‖Q.heat t (f - p) + (Q.heat t p - p) - (f - p)‖ := by
        congr 1; rw [map_sub]; abel
    _ ≤ ‖Q.heat t (f - p)‖ + ‖Q.heat t p - p‖ + ‖f - p‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · exact (norm_heat_apply_le hd ht _).trans_lt hg
        · exact (norm_heat_res_sub_le hd ht g).trans_lt h2
    _ = ε := by ring

theorem norm_heat_sub_heat_le (hd : DenseRange Q.ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : H) :
    ‖Q.heat s f - Q.heat t f‖ ≤ ‖Q.heat |s - t| f - f‖ := by
  wlog h : t ≤ s generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]; exact this ht hs (le_of_not_ge h)
  have h1 : Q.heat s f = Q.heat t (Q.heat (s - t) f) := by
    rw [← heat_add hd ht (sub_nonneg.2 h), add_sub_cancel]
  rw [abs_of_nonneg (sub_nonneg.2 h), h1, ← map_sub]
  exact norm_heat_apply_le hd ht _

/-- Strong continuity on `[0, ∞)`. -/
theorem continuousOn_heat (hd : DenseRange Q.ι) (f : H) :
    ContinuousOn (fun t => Q.heat t f) (Ici 0) := by
  intro t ht
  have h1 : Tendsto (fun s : ℝ => |s - t|) (𝓝[Ici 0] t) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => abs_nonneg _⟩
    have h : Continuous fun s : ℝ => |s - t| := by fun_prop
    simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_heat_zero hd f).comp h1)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h2)
  filter_upwards [self_mem_nhdsWithin] with s hs using norm_heat_sub_heat_le hd hs ht f

end ClosedForm

namespace ClosedForm

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] {Q : ClosedForm H D}

/-- On the domain of the generator the orbit is the integral of its derivative. -/
theorem heat_res_eq_integral (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (g : H) :
    Q.heat t (Q.res 1 g) = Q.res 1 g - ∫ s in (0)..t, Q.heat s (g - Q.res 1 g) := by
  set k := g - Q.res 1 g
  have h1 (l : ℝ) : Q.approx l t (Q.res 1 g) =
      Q.res 1 g - ∫ s in (0)..t, Q.approx l s (Q.yosida l (Q.res 1 g)) := by
    have hder (s : ℝ) : HasDerivAt (fun s => Q.approx l s (Q.res 1 g))
        (-(Q.approx l s (Q.yosida l (Q.res 1 g)))) s := hasDerivAt_exp_neg _ _ s
    have hcont : Continuous fun s => Q.approx l s (Q.yosida l (Q.res 1 g)) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_neg _ _ s).continuousAt
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hder s) (hcont.neg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg] at this
    rw [sub_eq_add_neg, this]
    simp [approx]
  refine tendsto_nhds_unique (tendsto_approx hd ht _) ?_
  simp_rw [h1]
  refine tendsto_const_nhds.sub ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖k‖)
    (.of_forall fun l => ?_) ?_ (by simp) (.of_forall fun s hs => ?_)
  · exact (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_exp_neg (Q.yosida l) _ s).continuousAt).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with l hl
    refine .of_forall fun s hs => ?_
    rw [uIoc_of_le ht] at hs
    refine (norm_approx_apply_le hl hs.1.le _).trans ?_
    rw [yosida_res hl]
    exact norm_smul_res_le hl _
  · rw [uIoc_of_le ht] at hs
    have h2 : Tendsto (fun l => Q.approx l s (Q.yosida l (Q.res 1 g) - k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun l => ‖Q.yosida l (Q.res 1 g) - k‖) ?_
        (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_yosida_res hd g))
      filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_apply_le hl hs.1.le _
    have h3 := h2.add (tendsto_approx hd hs.1.le k)
    rw [zero_add] at h3
    exact h3.congr fun l => by rw [map_sub, sub_add_cancel]

/-- The strong derivative of the orbit on the domain of the generator. -/
theorem hasDerivAt_heat_res (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 < t) (g : H) :
    HasDerivAt (fun s => Q.heat s (Q.res 1 g)) (-(Q.heat t (g - Q.res 1 g))) t := by
  set k := g - Q.res 1 g
  have hc := continuousOn_heat hd k
  have h1 : HasDerivAt (fun u => ∫ s in (0)..u, Q.heat s k) (Q.heat t k) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · exact (hc.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact hc.continuousAt (Ici_mem_nhds ht)
  refine (h1.const_sub (Q.res 1 g)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs using heat_res_eq_integral hd (le_of_lt hs) g

/-- The generator is bounded by `1 / t` after time `t`. -/
theorem norm_heat_generator_le (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (g : H) :
    t * ‖Q.heat t (g - Q.res 1 g)‖ ≤ ‖Q.res 1 g‖ := by
  have h2 : Tendsto (fun l => Q.approx l t (Q.yosida l (Q.res 1 g) - (g - Q.res 1 g))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun l => ‖Q.yosida l (Q.res 1 g) - (g - Q.res 1 g)‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_yosida_res hd g))
    filter_upwards [eventually_gt_atTop 0] with l hl using norm_approx_apply_le hl ht _
  have h3 := h2.add (tendsto_approx hd ht (g - Q.res 1 g))
  rw [zero_add] at h3
  refine le_of_tendsto (h3.norm.const_mul t) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  rw [map_sub, sub_add_cancel]
  exact norm_generator_exp_le (yosida_symm hl) (yosida_nonneg hl) ht _

/-- After a positive time every orbit lies in the domain of the generator, that is, in the range of
the resolvent. -/
theorem exists_heat_eq_res (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 < t) (f : H) :
    ∃ g, Q.heat t f = Q.res 1 g := by
  have hdr := denseRange_res hd
  obtain ⟨p, hp, hpf⟩ := mem_closure_iff_seq_limit.1 (hdr f)
  choose g hg using hp
  have hcau : CauchySeq fun n => Q.heat t (g n - Q.res 1 (g n)) := by
    have h1 := hpf.cauchySeq
    rw [Metric.cauchySeq_iff'] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (t * ε) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := norm_heat_generator_le hd ht.le (Q := Q) (g n - g N)
    have h3 := hN n hn
    rw [dist_eq_norm, ← hg, ← hg, ← map_sub] at h3
    rw [dist_eq_norm, ← map_sub]
    have h4 : g n - Q.res 1 (g n) - (g N - Q.res 1 (g N)) =
        g n - g N - Q.res 1 (g n - g N) := by rw [map_sub]; abel
    rw [h4]
    exact lt_of_mul_lt_mul_left (h2.trans_lt h3) ht.le
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete hcau
  have h1 : Tendsto (fun n => Q.heat t (p n)) atTop (𝓝 (Q.heat t f)) :=
    ((Q.heat t).continuous.tendsto f).comp hpf
  refine ⟨k + Q.heat t f, tendsto_nhds_unique h1 ?_⟩
  refine (((Q.res 1).continuous.tendsto _).comp (hk.add h1)).congr fun n => ?_
  simp only [Function.comp, ← hg]
  rw [← map_add, sub_add_cancel, heat_res hd ht.le one_pos]

/-- The semigroup solves the weak heat equation: for `t > 0` and every initial vector the orbit
lies in the form domain and `d/dt ⟪u, v⟫ = -a u v` for all `v` in the form domain. -/
theorem heat_weak (hd : DenseRange Q.ι) (f : H) {t : ℝ} (ht : 0 < t) :
    ∃ u : D, Q.ι u = Q.heat t f ∧
      ∀ v, HasDerivAt (fun s => ⟪Q.heat s f, Q.ι v⟫) (-(Q.a u v)) t := by
  have hr : 0 < t / 2 := by positivity
  obtain ⟨g, hg⟩ := exists_heat_eq_res hd hr f
  have h1 {s : ℝ} (hs : t / 2 < s) : Q.heat s f = Q.heat (s - t / 2) (Q.res 1 g) := by
    rw [← hg, ← heat_add hd (sub_nonneg.2 hs.le) hr.le, sub_add_cancel]
  have ht2 : 0 < t - t / 2 := by linarith
  refine ⟨Q.sol 1 (Q.heat (t - t / 2) g), ?_, fun v => ?_⟩
  · rw [← res_apply, ← heat_res hd ht2.le one_pos, h1 (by linarith)]
  have h2 : HasDerivAt (fun s => Q.heat s f) (-(Q.heat (t - t / 2) (g - Q.res 1 g))) t := by
    have h3 := (hasDerivAt_heat_res hd ht2 g).scomp t ((hasDerivAt_id t).sub_const (t / 2))
    rw [one_smul] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs using h1 hs
  have h3 := h2.inner ℝ (hasDerivAt_const t (Q.ι v))
  refine h3.congr_deriv ?_
  have h4 := sol_spec one_pos (Q := Q) (Q.heat (t - t / 2) g) v
  rw [map_sub, heat_res hd ht2.le one_pos, inner_neg_left, inner_sub_left, inner_zero_right,
    zero_add]
  linarith

theorem heat_nonneg (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    0 ≤ ⟪Q.heat t f, f⟫ := by
  have h : Q.heat t f = Q.heat (t / 2) (Q.heat (t / 2) f) := by
    rw [← heat_add hd (by positivity) (by positivity), add_halves]
  rw [h, heat_symm hd (by positivity)]
  exact real_inner_self_nonneg

/-- A closed convex set preserved by `T` is preserved by `exp (-c) exp (c T)`. -/
theorem exp_mem_of_convex {S : Set H} (hS : IsClosed S) (hc : Convex ℝ S) {T : H →L[ℝ] H}
    (hT : ∀ f ∈ S, T f ∈ S) {c : ℝ} (h0 : 0 ≤ c) {f : H} (hf : f ∈ S) :
    Real.exp (-c) • NormedSpace.exp (c • T) f ∈ S := by
  have hpow (n : ℕ) : (T ^ n) f ∈ S := by
    induction n with
    | zero => simpa using hf
    | succ n ih => rw [pow_succ']; exact hT _ ih
  let w : ℕ → ℝ := fun n => (n.factorial : ℝ)⁻¹ * c ^ n
  have hw (n) : 0 ≤ w n := by positivity
  have h1 : HasSum w (Real.exp c) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h2 : HasSum (fun n => w n • (T ^ n) f) (NormedSpace.exp (c • T) f) := by
    have := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • T)).mapL
      (ContinuousLinearMap.apply ℝ H f)
    refine this.congr_fun fun n => ?_
    simp [w, smul_pow, smul_smul]
  have h3 := (h1.tendsto_sum_nat.inv₀ (Real.exp_pos c).ne').smul h2.tendsto_sum_nat
  rw [Real.exp_neg]
  refine hS.mem_of_tendsto h3 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine hc.centerMass_mem (t := Finset.range n) (w := w) (z := fun n => (T ^ n) f)
    (fun i _ => hw i) ?_ fun i _ => hpow i
  exact (show (0 : ℝ) < w 0 by simp [w]).trans_le
    (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_range.2 hn))

/-- A closed convex set preserved by all `l R_l` is preserved by the semigroup. This passes
positivity and the bounds `0 ≤ f ≤ 1` from the resolvents to the semigroup. -/
theorem heat_mem_of_res_mem (hd : DenseRange Q.ι) {S : Set H} (hS : IsClosed S)
    (hc : Convex ℝ S) (hR : ∀ l > 0, ∀ f ∈ S, l • Q.res l f ∈ S) {t : ℝ} (ht : 0 ≤ t) {f : H}
    (hf : f ∈ S) : Q.heat t f ∈ S := by
  refine hS.mem_of_tendsto (tendsto_approx hd ht f) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have h := exp_mem_of_convex hS hc (T := l • Q.res l) (hR l hl) (c := t * l) (by positivity) hf
  have e : (t * l) • l • Q.res l = (t * l ^ 2) • Q.res l := by module
  rw [e] at h
  rw [approx_eq]
  exact h

end ClosedForm

/-! ### The reflected form on a convex body -/

section Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (K : Set V)

/-- The inclusion `H¹(K) → L²(K)`. -/
noncomputable def incl : sobolev K →L[ℝ] L2 K :=
  WithLp.fstL 2 ℝ (L2 K) (L2V K) ∘L (sobolev K).subtypeL

/-- The weak gradient `H¹(K) → L²(K; V)`. -/
noncomputable def grad : sobolev K →L[ℝ] L2V K :=
  WithLp.sndL 2 ℝ (L2 K) (L2V K) ∘L (sobolev K).subtypeL

theorem norm_sq_sobolev (u : sobolev K) : ‖u‖ ^ 2 = ‖incl K u‖ ^ 2 + ‖grad K u‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (u : WithLp 2 (L2 K × L2V K))

variable {C : V →L[ℝ] V}

/-- The form `∫_K ⟪C ∇u, ∇v⟫ dν` on `H¹(K)`, closed because `C` is positive definite. The domain
carries no boundary condition, so the weak equations below contain conormal reflection. -/
noncomputable def reflectedForm (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫) : ClosedForm (L2 K) (sobolev K) where
  ι := incl K
  a := let i : L2V K →L[ℝ] L2V K →L[ℝ] ℝ := innerSL ℝ
    i.bilinearComp (C.compLpL 2 _ ∘L grad K) (grad K)
  symm u v := by
    change ⟪C.compLpL 2 _ (grad K u), grad K v⟫ = ⟪C.compLpL 2 _ (grad K v), grad K u⟫
    rw [real_inner_comm, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [C.coeFn_compLp (grad K u), C.coeFn_compLp (grad K v)] with x h1 h2
    change ⟪grad K v x, C.compLp (grad K u) x⟫ = ⟪C.compLp (grad K v) x, grad K u x⟫
    rw [h1, h2, hs]
  nonneg u := by
    change 0 ≤ ⟪C.compLpL 2 _ (grad K u), grad K u⟫
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.coeFn_compLp (grad K u)] with x h1
    change 0 ≤ ⟪C.compLp (grad K u) x, grad K u x⟫
    rw [h1]
    rcases eq_or_ne (grad K u x) 0 with h | h
    · simp [h]
    · exact (hp _ h).le
  coercive := by
    obtain ⟨c, hc, h⟩ := exists_elliptic hs hp
    refine ⟨min c 1, by positivity, fun u => ?_⟩
    have h1 : c * ‖grad K u‖ ^ 2 ≤ ⟪C.compLpL 2 _ (grad K u), grad K u⟫ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae ((L2.integrable_inner _ _).const_mul c) (L2.integrable_inner _ _) ?_
      filter_upwards [C.coeFn_compLp (grad K u)] with x h1
      change c * ⟪grad K u x, grad K u x⟫ ≤ ⟪C.compLp (grad K u) x, grad K u x⟫
      rw [h1, real_inner_self_eq_norm_sq]
      exact h _
    change _ ≤ ⟪C.compLpL 2 _ (grad K u), grad K u⟫ + ‖incl K u‖ ^ 2
    rw [norm_sq_sobolev]
    nlinarith [min_le_left c 1, min_le_right c 1, sq_nonneg ‖grad K u‖, sq_nonneg ‖incl K u‖]

variable (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫)

/-- The abstract form is the energy integral. -/
theorem reflectedForm_apply (u v : sobolev K) :
    (reflectedForm K hs hp).a u v =
      ∫ x, ⟪C (grad K u x), grad K v x⟫ ∂ProbabilityTheory.cond volume K := by
  change ⟪C.compLpL 2 _ (grad K u), grad K v⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [C.coeFn_compLp (grad K u)] with x h1
  change ⟪C.compLp (grad K u) x, grad K v x⟫ = _
  rw [h1]

variable {K}

/-- `H¹(K)` is dense in `L²(K)`; test functions suffice. -/
theorem denseRange_incl (hK : Convex ℝ K) (hm : MeasurableSet K) : DenseRange (incl K) := by
  have h : ((incl K).range)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have h0 : (g : V → ℝ) =ᵐ[ProbabilityTheory.cond volume K] 0 := by
      refine ae_eq_zero_of_test hK hm (Lp.memLp g) fun φ hφ => ?_
      have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
      have hG : MemLp (fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ φ x)) 2
          (ProbabilityTheory.cond volume K) := by
        refine Continuous.memLp_of_hasCompactSupport ?_ ?_
        · exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp
            (hφ1.continuous_fderiv one_ne_zero)
        · exact (hφ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
      have h1 := hg _ ⟨⟨_, toLp_mem_sobolev (hφ.memLp _) hG
        fun ψ hψ w => weakGrad_of_contDiff hφ1 ψ hψ w⟩, rfl⟩
      change ⟪(hφ.memLp (ProbabilityTheory.cond volume K)).toLp, g⟫ = 0 at h1
      rw [L2.inner_def] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [(hφ.memLp (ProbabilityTheory.cond volume K)).coeFn_toLp] with x hx
      rw [hx]
      simp [mul_comm]
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h0
  have h1 := Submodule.topologicalClosure_eq_top_iff.2 h
  intro g
  have h2 : g ∈ (incl K).range.topologicalClosure := h1 ▸ Submodule.mem_top
  exact h2

/-- The form domain embeds injectively: the weak gradient is determined by the function. -/
theorem incl_injective (hK : Convex ℝ K) (hm : MeasurableSet K) :
    Function.Injective (incl K) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h0 : (grad K u : V → V) =ᵐ[ProbabilityTheory.cond volume K] 0 := by
    refine ae_eq_zero_of_test hK hm (Lp.memLp _) fun φ hφ => ?_
    have hi : Integrable (fun x => φ x • grad K u x) (ProbabilityTheory.cond volume K) :=
      memLp_one_iff_integrable.1 (MemLp.smul (p := 2) (q := 2) (hφ.memLp _) (Lp.memLp _))
    refine ext_inner_right ℝ fun w => ?_
    have h1 := mem_sobolev.1 u.2 φ hφ w
    have h2 : ∫ x, incl K u x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K = 0 := by
      rw [hu]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (ProbabilityTheory.cond volume K)] with x hx
      rw [hx]; exact zero_mul _
    have h3 := h2.symm.trans h1
    rw [inner_zero_left, real_inner_comm, ← integral_inner hi, ← neg_eq_zero, h3]
    congr 1
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [real_inner_smul_right, real_inner_comm w]
    rfl
  have h1 : grad K u = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 h0
  have h2 := norm_sq_sobolev K u
  rw [hu, h1, norm_zero, norm_zero] at h2
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using h2))

variable (K) in
/-- The constant function `1` as an element of `H¹(K)`. -/
noncomputable def one : sobolev K :=
  ⟨WithLp.toLp 2 ((memLp_const (1 : ℝ)).toLp, 0), by
    have h := toLp_mem_sobolev (K := K) (memLp_const (1 : ℝ)) (MemLp.zero' (ε := V))
      fun φ hφ w => by simpa using weakGrad_of_contDiff (contDiff_const (c := (1 : ℝ))) φ hφ w
    exact h⟩

theorem reflectedForm_one (v : sobolev K) : (reflectedForm K hs hp).a (one K) v = 0 := by
  have h : grad K (one K) = 0 := rfl
  change ⟪C.compLpL 2 _ (grad K (one K)), grad K v⟫ = 0
  rw [h, map_zero, inner_zero_left]

/-- Resolvents of the reflected form: `α R_α 1 = 1`. -/
theorem res_one {α : ℝ} (hα : 0 < α) :
    (reflectedForm K hs hp).res α (incl K (one K)) = α⁻¹ • incl K (one K) :=
  ClosedForm.res_of_energy_eq_zero hα (Q := reflectedForm K hs hp) (reflectedForm_one hs hp)

/-- The reflected semigroup preserves constants. -/
theorem heat_one (hK : Convex ℝ K) (hm : MeasurableSet K) {t : ℝ} (ht : 0 ≤ t) :
    (reflectedForm K hs hp).heat t (incl K (one K)) = incl K (one K) :=
  ClosedForm.heat_of_energy_eq_zero (Q := reflectedForm K hs hp) (denseRange_incl hK hm) ht
    (reflectedForm_one hs hp)

/-- Normalized volume is invariant. -/
theorem integral_heat (hK : Convex ℝ K) (hm : MeasurableSet K) {t : ℝ} (ht : 0 ≤ t) (f : L2 K) :
    ∫ x, (reflectedForm K hs hp).heat t f x ∂ProbabilityTheory.cond volume K =
      ∫ x, f x ∂ProbabilityTheory.cond volume K := by
  have h (g : L2 K) : ⟪g, incl K (one K)⟫ = ∫ x, g x ∂ProbabilityTheory.cond volume K := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (μ := ProbabilityTheory.cond volume K) (p := 2)
      (1 : ℝ)).coeFn_toLp] with x hx
    change ⟪g x, (memLp_const (1 : ℝ)).toLp _ x⟫ = _
    rw [hx]
    simp
  rw [← h, ← h, ClosedForm.heat_symm (Q := reflectedForm K hs hp) (denseRange_incl hK hm) ht,
    heat_one hs hp hK hm ht]

/-- The `L²` heat flow of `div (C ∇)` with conormal reflection. For every initial function and
`t > 0` the solution lies in `H¹(K)` and satisfies the weak equation against all of `H¹(K)`. -/
theorem exists_reflected_flow (hK : Convex ℝ K) (hm : MeasurableSet K) (f : L2 K) {t : ℝ}
    (ht : 0 < t) :
    ∃ u : sobolev K, incl K u = (reflectedForm K hs hp).heat t f ∧ ∀ v : sobolev K,
      HasDerivAt (fun s => ⟪(reflectedForm K hs hp).heat s f, incl K v⟫)
        (-∫ x, ⟪C (grad K u x), grad K v x⟫ ∂ProbabilityTheory.cond volume K) t := by
  obtain ⟨u, h1, h2⟩ :=
    ClosedForm.heat_weak (Q := reflectedForm K hs hp) (denseRange_incl hK hm) f ht
  exact ⟨u, h1, fun v => by rw [← reflectedForm_apply K hs hp]; exact h2 v⟩

end Body

/-! ### Transport of the shared predicates of `Contracts` -/

section Bridge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {K : Set W}

theorem hasWeakGrad_comp_chart (e : V ≃L[ℝ] W) (a : W) {f : W → ℝ} {G : W → W}
    (h : Body.HasWeakGrad K f G) :
    Body.HasWeakGrad (chart e a ⁻¹' K) (fun x => f (chart e a x))
      (fun x => (e : V →L[ℝ] W).adjoint (G (chart e a x))) where
  memLp := (memLp_comp_chart e a K).2 h.memLp
  memLp_grad := (e : V →L[ℝ] W).adjoint.comp_memLp' ((memLp_comp_chart e a K).2 h.memLp_grad)
  integral_eq _ h1 h2 h3 w :=
    weakGrad_comp_chart e a (fun φ hφ => h.integral_eq φ hφ.1 hφ.2 hφ.3) ⟨h1, h2, h3⟩ w

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
theorem chart_symm (e : V ≃L[ℝ] W) (a y : W) :
    chart e.symm (-e.symm a) y = (chart e a).symm y := by
  simp [sub_eq_neg_add]

/-- Every element of `H¹` of the preimage is a pullback. -/
theorem hasWeakGrad_push (e : V ≃L[ℝ] W) (a : W) {v : V → ℝ} {Gv : V → V}
    (h : Body.HasWeakGrad (chart e a ⁻¹' K) v Gv) :
    Body.HasWeakGrad K (fun y => v ((chart e a).symm y))
      (fun y => (e.symm : W →L[ℝ] V).adjoint (Gv ((chart e a).symm y))) := by
  have h1 := hasWeakGrad_comp_chart e.symm (-e.symm a) h
  have h2 : chart e.symm (-e.symm a) ⁻¹' (chart e a ⁻¹' K) = K := by
    ext y
    rw [mem_preimage, mem_preimage, chart_symm, Homeomorph.apply_symm_apply]
  rw [h2] at h1
  simpa only [chart_symm] using h1

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
theorem adjoint_adjoint_symm (e : V ≃L[ℝ] W) (v : V) :
    (e : V →L[ℝ] W).adjoint ((e.symm : W →L[ℝ] V).adjoint v) = v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp

variable {C : W →L[ℝ] W} {C' : V →L[ℝ] V} (e : V ≃L[ℝ] W) (a : W)
  (hC : ∀ w, C w = e (C' ((e : V →L[ℝ] W).adjoint w)))

include hC in
theorem form_chart (G : W → W) (Gv : V → V) :
    Body.form (chart e a ⁻¹' K) C' (fun x => (e : V →L[ℝ] W).adjoint (G (chart e a x))) Gv =
      Body.form K C G (fun y => (e.symm : W →L[ℝ] V).adjoint (Gv ((chart e a).symm y))) := by
  have h := form_comp_chart e a (K := K) hC G
    (fun y => (e.symm : W →L[ℝ] V).adjoint (Gv ((chart e a).symm y)))
  simp only [adjoint_adjoint_symm, Homeomorph.symm_apply_apply] at h
  exact h

theorem heatOp_chart (q : ℝ → W → W → ℝ) (t : ℝ) (f : V → ℝ) (x : V) :
    Body.heatOp (chart e a ⁻¹' K) (fun t x y => q t (chart e a x) (chart e a y)) t f x =
      Body.heatOp K q t (fun y => f ((chart e a).symm y)) (chart e a x) := by
  have h := integral_comp_chart e a K
    fun y => q t (chart e a x) y * f ((chart e a).symm y)
  simp only [Homeomorph.symm_apply_apply] at h
  exact h

theorem integral_mul_chart (u : W → ℝ) (v : V → ℝ) :
    ∫ x, u (chart e a x) * v x ∂Body.vol (chart e a ⁻¹' K) =
      ∫ y, u y * v ((chart e a).symm y) ∂Body.vol K := by
  have h := integral_comp_chart e a K fun y => u y * v ((chart e a).symm y)
  simp only [Homeomorph.symm_apply_apply] at h
  exact h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
theorem continuousOn_push {f : V → ℝ} (hf : ContinuousOn f (chart e a ⁻¹' K)) :
    ContinuousOn (fun y => f ((chart e a).symm y)) K :=
  hf.comp (chart e a).symm.continuous.continuousOn fun y hy => by simpa using hy

include hC in
/-- **Heat kernels are transported by affine changes of variables** `T x = a + e x`: a kernel for
`C = e C' eᵀ` on `K` pulls back to a kernel for `C'` on `T⁻¹ K`. -/
theorem isHeatKernel_comp_chart {q : ℝ → W → W → ℝ} (h : Body.IsHeatKernel K C q) :
    Body.IsHeatKernel (chart e a ⁻¹' K) C' (fun t x y => q t (chart e a x) (chart e a y)) where
  continuousOn := h.continuousOn.comp
    (f := fun p : ℝ × V × V => (p.1, chart e a p.2.1, chart e a p.2.2))
    (Continuous.continuousOn (by
      have := (chart e a).continuous
      fun_prop)) fun p hp => hp
  weak f hf := by
    obtain ⟨G, h1, h2⟩ := h.weak _ (continuousOn_push e a hf)
    refine ⟨fun t x => (e : V →L[ℝ] W).adjoint (G t (chart e a x)), fun t ht => ?_,
      fun v Gv hv t ht => ?_⟩
    · have := hasWeakGrad_comp_chart e a (h1 t ht)
      rwa [← funext (heatOp_chart e a q t f)] at this
    · have h3 := h2 _ _ (hasWeakGrad_push e a hv) t ht
      rw [form_chart e a hC]
      refine h3.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [heatOp_chart]
      exact integral_mul_chart e a (Body.heatOp K q s fun y => f ((chart e a).symm y)) v
  initial f hf := by
    refine (h.initial _ (continuousOn_push e a hf)).congr fun t => ?_
    simp only [heatOp_chart]
    have h3 := integral_comp_chart e a K fun y =>
      (Body.heatOp K q t (fun y => f ((chart e a).symm y)) y - f ((chart e a).symm y)) ^ 2
    simp only [Homeomorph.symm_apply_apply] at h3
    exact h3.symm

include hC in
/-- Eigenvalues are unchanged and eigenfunctions pull back. -/
theorem isSpectrum_comp_chart {β : ℕ → ℝ} {u : ℕ → W → ℝ} (h : Body.IsSpectrum K C β u) :
    Body.IsSpectrum (chart e a ⁻¹' K) C' β (fun i x => u i (chart e a x)) where
  mono := h.mono
  tendsto := h.tendsto
  continuousOn i := (h.continuousOn i).comp (chart e a).continuous.continuousOn fun _ hx => hx
  eigen i := by
    obtain ⟨G, h1, h2⟩ := h.eigen i
    refine ⟨_, hasWeakGrad_comp_chart e a h1, fun v Gv hv => ?_⟩
    rw [form_chart e a hC, h2 _ _ (hasWeakGrad_push e a hv), integral_mul_chart e a (u i) v]
  orthonormal i j := (integral_comp_chart e a K fun y => u i y * u j y).trans (h.orthonormal i j)
  complete f hf h0 := by
    have h1 := h.complete (fun y => f ((chart e a).symm y))
      ((memLp_comp_chart e a K).1 (by
        simp only [Homeomorph.symm_apply_apply]; exact hf)) fun i => by
        rw [← h0 i]
        have h2 := integral_comp_chart e a K fun y => f ((chart e a).symm y) * u i y
        simp only [Homeomorph.symm_apply_apply] at h2
        exact h2.symm
    have h2 := (measurePreserving_chart e a K).quasiMeasurePreserving.ae h1
    filter_upwards [h2] with x hx
    simpa using hx

/-- Total variation is invariant under affine changes of variables. -/
theorem tv_comp_chart (q : ℝ → W → W → ℝ) (t : ℝ) (x : V) :
    Body.tv (chart e a ⁻¹' K) (fun t x y => q t (chart e a x) (chart e a y)) t x =
      Body.tv K q t (chart e a x) := by
  rw [Body.tv, Body.tv]
  congr 1
  exact integral_comp_chart e a K fun y => |q t (chart e a x) y - 1|

end Bridge

section Reduction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- **Reduction to the Laplacian.** With `e = C^{1/2}` and `a` an interior point of `K`, the body
`K' = {x : a + e x ∈ K}` is compact, convex and contains `0` in its interior, and heat kernels and
spectra of `Δ` on `K'` give those of `div (C ∇)` on `K`. -/
theorem exists_isotropic (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) :
    ∃ (e : V ≃L[ℝ] V) (a : V), (∀ v, e (e v) = C v) ∧ IsCompact (chart e a ⁻¹' K) ∧
      Convex ℝ (chart e a ⁻¹' K) ∧ 0 ∈ interior (chart e a ⁻¹' K) ∧
      (∀ q, Body.IsHeatKernel (chart e a ⁻¹' K) 1 q →
        Body.IsHeatKernel K C fun t x y => q t (e.symm (x - a)) (e.symm (y - a))) ∧
      ∀ β u, Body.IsSpectrum (chart e a ⁻¹' K) 1 β u →
        Body.IsSpectrum K C β fun i x => u i (e.symm (x - a)) := by
  obtain ⟨e, he, -, hsq⟩ := exists_sqrt hC.symm hC.pos
  obtain ⟨a, ha⟩ := hi
  have hadj (w : V) : (e.symm : V →L[ℝ] V).adjoint w = e.symm w := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have := he (e.symm w) (e.symm v)
    simpa using this
  have hone (w : V) : (1 : V →L[ℝ] V) w = e.symm (C ((e.symm : V →L[ℝ] V).adjoint w)) := by
    rw [hadj, ← hsq]; simp
  have hset : chart e.symm (-e.symm a) ⁻¹' (chart e a ⁻¹' K) = K := by
    ext y
    rw [mem_preimage, mem_preimage, chart_symm, Homeomorph.apply_symm_apply]
  refine ⟨e, a, hsq, (chart e a).isCompact_preimage.2 hK, ?_, ?_, fun q hq => ?_, fun β u hu => ?_⟩
  · have h1 : Convex ℝ ((fun z => a + z) ⁻¹' K) := hc.translate_preimage_right a
    exact h1.linear_preimage (e : V →ₗ[ℝ] V)
  · rw [← (chart e a).preimage_interior, mem_preimage]
    simpa using ha
  · have h := isHeatKernel_comp_chart e.symm (-e.symm a) hone hq
    rw [hset] at h
    simpa only [chart_symm, chart_symm_apply] using h
  · have h := isSpectrum_comp_chart e.symm (-e.symm a) hone hu
    rw [hset] at h
    simpa only [chart_symm, chart_symm_apply] using h

/-- Elements of `sobolev K` are functions with a weak gradient. -/
theorem hasWeakGrad_sobolev (u : sobolev K) : Body.HasWeakGrad K (incl K u) (grad K u) where
  memLp := Lp.memLp _
  memLp_grad := Lp.memLp _
  integral_eq φ h1 h2 h3 w := mem_sobolev.1 u.2 φ ⟨h1, h2, h3⟩ w

/-- Functions with a weak gradient are elements of `sobolev K`. -/
theorem exists_sobolev {f : V → ℝ} {G : V → V} (h : Body.HasWeakGrad K f G) :
    ∃ u : sobolev K, incl K u =ᵐ[Body.vol K] f ∧ grad K u =ᵐ[Body.vol K] G :=
  ⟨⟨_, toLp_mem_sobolev h.memLp h.memLp_grad fun φ hφ => h.integral_eq φ hφ.1 hφ.2 hφ.3⟩,
    h.memLp.coeFn_toLp, h.memLp_grad.coeFn_toLp⟩

theorem inner_L2 {f g : L2 K} {f' g' : V → ℝ} (hf : f =ᵐ[Body.vol K] f')
    (hg : g =ᵐ[Body.vol K] g') : ⟪f, g⟫ = ∫ x, f' x * g' x ∂Body.vol K := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- **`Contract.ResolventExists`** for every set `K` and every positive definite `C`. -/
theorem resolventExists (hC : Body.IsPosDef C) : Contract.ResolventExists K C := by
  intro α hα g hg
  let Q := reflectedForm K hC.symm hC.pos
  refine ⟨_, _, hasWeakGrad_sobolev (Q.sol α (hg.toLp g)), fun v Gv hv => ?_⟩
  obtain ⟨w, h1, h2⟩ := exists_sobolev hv
  have h := ClosedForm.sol_spec hα (Q := Q) (hg.toLp g) w
  have h3 : Q.a (Q.sol α (hg.toLp g)) w =
      Body.form K C (grad K (Q.sol α (hg.toLp g))) Gv := by
    rw [reflectedForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  have h4 : ⟪Q.res α (hg.toLp g), Q.ι w⟫ =
      ∫ x, incl K (Q.sol α (hg.toLp g)) x * v x ∂Body.vol K := inner_L2 .rfl h1
  have h5 : ⟪hg.toLp g, Q.ι w⟫ = ∫ x, g x * v x ∂Body.vol K := inner_L2 hg.coeFn_toLp h1
  rw [h3, h4] at h
  exact h.trans h5

end Reduction

end ReflectedFiber.Neumann
