module

public import ReflectedFiber.NeumannSpectral.Existence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The reflected semigroup as a function of the resolvent

* `heatSymbol`: the heat multiplier as a continuous function on `[0, 1]` of the spectral value of
  the resolvent `(1 + A)⁻¹`.
* `inner_aeval_res`, `norm_sq_sub_le_of_coeff`: the approximation error on the continuum side.
* `heat_ae_eq_heatOp`, `continuousOn_heatOp_of_memLp`: every heat kernel represents the semigroup on
  `L²(ν)`, and the solution is continuous up to the boundary at positive times.

No discrete object appears here.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Polynomial RealInnerProductSpace

namespace ReflectedFiber.Operators

open Neumann

/-! ### Scalar functions of the resolvent -/

/-- `exp (-t (s⁻¹ - 1))` for `s > 0` and `0` for `s ≤ 0`: the heat multiplier as a function of the
spectral value `s = (1 + x)⁻¹` of the resolvent. -/
noncomputable def heatSymbol (t s : ℝ) : ℝ := Real.exp t * expNegInvGlue (s / t)

theorem continuous_heatSymbol (t : ℝ) : Continuous (heatSymbol t) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const t))

theorem heatSymbol_inv {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    heatSymbol t (1 + x)⁻¹ = Real.exp (-t * x) := by
  have h : 0 < (1 + x)⁻¹ / t := by positivity
  rw [heatSymbol, expNegInvGlue, ite_eq_right h.not_ge, ← Real.exp_add]
  congr 1
  rw [inv_div, div_inv_eq_mul]
  ring

theorem inv_mem_Icc {x : ℝ} (hx : 0 ≤ x) : (1 + x)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩

/-- The heat multipliers are Lipschitz in time, uniformly in the spectral value. -/
theorem abs_exp_sub_exp_le {a s t x : ℝ} (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t) (hx : 0 ≤ x) :
    |Real.exp (-s * x) - Real.exp (-t * x)| ≤ |s - t| / a := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  have h1 : Real.exp (-t * x) = Real.exp (-s * x) * Real.exp (-((t - s) * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 - Real.exp (-((t - s) * x)) ≤ (t - s) * x := by
    linarith [Real.add_one_le_exp (-((t - s) * x))]
  have h3 : 0 ≤ (t - s) * x := mul_nonneg (sub_nonneg.2 hst) hx
  have h4 : 0 ≤ 1 - Real.exp (-((t - s) * x)) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 h3))
  have h5 : Real.exp (-s * x) * x ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    have h6 : Real.exp (-s * x) ≤ Real.exp (-(a * x)) := Real.exp_le_exp.2 (by nlinarith)
    have h7 : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
    calc _ = Real.exp (-s * x) * (a * x) := by ring
      _ ≤ Real.exp (-(a * x)) * Real.exp (a * x) :=
        mul_le_mul h6 h7 (by positivity) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1, ← mul_one_sub, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h4), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 hst)]
  calc _ ≤ Real.exp (-s * x) * ((t - s) * x) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = (t - s) * (Real.exp (-s * x) * x) := by ring
    _ ≤ (t - s) * (1 / a) := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hst)
    _ = _ := by ring

/-! ### The continuum side -/

section Continuum

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Q : ClosedForm H E}
  {β : ℕ → ℝ} {e : ℕ → E}

/-- Polynomials of the resolvent act on spectral coefficients by evaluation. -/
theorem inner_aeval_res (h : Q.IsSpectrum β e) (p : ℝ[X]) (f : H) (i : ℕ) :
    ⟪Polynomial.aeval (Q.res 1 : Module.End ℝ H) p f, Q.ι (e i)⟫ =
      p.eval (1 + β i)⁻¹ * ⟪f, Q.ι (e i)⟫ := by
  have hpow (j : ℕ) : ⟪((Q.res 1 : Module.End ℝ H) ^ j) f, Q.ι (e i)⟫ =
      (1 + β i)⁻¹ ^ j * ⟪f, Q.ι (e i)⟫ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change ⟪Q.res 1 _, _⟫ = _
      rw [ClosedForm.res_symm one_pos, h.res_eigenvector one_pos, real_inner_smul_right, ih]
      ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, inner_add_left, hp, hq, Polynomial.eval_add, add_mul]
  | monomial j c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, real_inner_smul_left, hpow, Polynomial.eval_monomial, mul_assoc]

omit [CompleteSpace E] in
/-- Vectors whose spectral coefficients differ by bounded multiples of those of `f`. -/
theorem norm_sq_sub_le_of_coeff (h : Q.IsSpectrum β e) {f v w : H} {c d : ℕ → ℝ} {η : ℝ}
    (hv : ∀ i, ⟪v, Q.ι (e i)⟫ = c i * ⟪f, Q.ι (e i)⟫)
    (hw : ∀ i, ⟪w, Q.ι (e i)⟫ = d i * ⟪f, Q.ι (e i)⟫) (hc : ∀ i, |c i - d i| ≤ η) :
    ‖v - w‖ ^ 2 ≤ η ^ 2 * ‖f‖ ^ 2 := by
  refine hasSum_le (fun i => ?_) (h.hasSum_inner_sq (v - w))
    ((h.hasSum_inner_sq f).mul_left (η ^ 2))
  rw [inner_sub_left, hv, hw, ← sub_mul, mul_pow, ← sq_abs (c i - d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i) 2) (sq_nonneg _)

end Continuum

section Reflected

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- The resolvent of the reflected form solves the weak equation in `Contract.ResolventLimit`. -/
theorem exists_res_weak (hC : Body.IsPosDef C) {α : ℝ} (hα : 0 < α) (u : L2 K) :
    ∃ G, Body.HasWeakGrad K ((bodyForm K hC).res α u) G ∧ ∀ h Gh, Body.HasWeakGrad K h Gh →
      Body.form K C G Gh + α * ∫ x, (bodyForm K hC).res α u x * h x ∂Body.vol K =
        ∫ x, u x * h x ∂Body.vol K := by
  let p := (bodyForm K hC).sol α u
  refine ⟨grad K p, hasWeakGrad_sobolev p, fun h Gh hh => ?_⟩
  obtain ⟨w, h1, h2⟩ := exists_sobolev hh
  have h3 := ClosedForm.sol_spec hα (Q := bodyForm K hC) u w
  have h4 : (bodyForm K hC).a p w = Body.form K C (grad K p) Gh :=
    (reflectedForm_eq_form hC.symm hC.pos p w).trans (form_congr_ae .rfl h2)
  have h5 : ⟪(bodyForm K hC).res α u, (bodyForm K hC).ι w⟫ =
      ∫ x, (bodyForm K hC).res α u x * h x ∂Body.vol K := inner_L2 .rfl h1
  have h6 : ⟪u, (bodyForm K hC).ι w⟫ = ∫ x, u x * h x ∂Body.vol K := inner_L2 .rfl h1
  rw [h5, h6] at h3
  rw [← h4]
  exact h3

theorem norm_sq_L2 {f : L2 K} {f' : V → ℝ} (h : f =ᵐ[Body.vol K] f') :
    ‖f‖ ^ 2 = ∫ x, f' x ^ 2 ∂Body.vol K := by
  rw [← real_inner_self_eq_norm_sq, inner_L2 h h]
  simp only [sq]

theorem integral_sub_sq_L2 (v w : L2 K) :
    ∫ x, (v x - w x) ^ 2 ∂Body.vol K = ‖v - w‖ ^ 2 :=
  (norm_sq_L2 (Lp.coeFn_sub v w)).symm

/-- The spectrum of the reflected form together with the action of its semigroup. -/
theorem exists_spectrum_heat [Nontrivial V] (hC : Body.IsPosDef C) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ β e, (bodyForm K hC).IsSpectrum β e ∧ ∀ t, 0 < t → ∀ (u : L2 K) i,
      ⟪(bodyForm K hC).heat t u, (bodyForm K hC).ι (e i)⟫ =
        heatSymbol t (1 + β i)⁻¹ * ⟪u, (bodyForm K hC).ι (e i)⟫ := by
  obtain ⟨β, e, hs⟩ := exists_l2Spectrum (hC := hC) hK hc hi
    (NeumannKernel.sobolevCompact hK hc hi)
  refine ⟨β, e, hs, fun t ht u i => ?_⟩
  rw [heatSymbol_inv ht (hs.nonneg i), neg_mul]
  exact hs.inner_heat (denseRange_incl hc hK.measurableSet) ht.le u i

end Reflected

/-! ### Identification with the heat kernel -/

section Kernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- Every heat kernel represents the reflected semigroup on all of `L²(ν)`. -/
theorem heat_ae_eq_heatOp (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) {q : ℝ → V → V → ℝ} (hq : Body.IsHeatKernel K C q) {t : ℝ} (ht : 0 < t)
    {f : L2 K} {f' : V → ℝ} (hf : f =ᵐ[Body.vol K] f') :
    (bodyForm K hC).heat t f =ᵐ[Body.vol K] Body.heatOp K q t f' := by
  have hB : NeumannKernel.IsBody K := ⟨hK, hc, hi⟩
  have hT := NeumannKernel.l2Semigroup_heat hB hC
  have hS := NeumannKernel.smoothing_heat hB hC (smoothDense hK hc hi)
  filter_upwards [NeumannKernel.heatOp_kernel_ae hT hS hB ht hf, Body.ae_mem_vol hK] with x h1 hx
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [Body.ae_mem_vol hK] with y hy
  rw [(NeumannKernel.isHeatKernel_of_smoothing hB hC hS).eq hK hc hi hC hq ht hx hy]

/-- For square integrable data the solution is continuous up to the boundary at positive times. -/
theorem continuousOn_heatOp_of_memLp (hK : IsCompact K) (hi : (interior K).Nonempty)
    {q : ℝ → V → V → ℝ} (hq : Body.IsHeatKernel K C q) {f : V → ℝ} (hf : MemLp f 2 (Body.vol K)) :
    ContinuousOn (fun a : ℝ × V => Body.heatOp K q a.1 f a.2) (Set.Ioi 0 ×ˢ K) := by
  have := Body.isProbabilityMeasure_vol hK hi
  have hf1 : Integrable f (Body.vol K) := hf.integrable (by norm_num)
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht : 0 < t := ht
  have hcomp : IsCompact (Set.Icc (t / 2) (t + 1) ×ˢ K ×ˢ K) := isCompact_Icc.prod (hK.prod hK)
  have hsub : Set.Icc (t / 2) (t + 1) ×ˢ K ×ˢ K ⊆ Set.Ioi (0 : ℝ) ×ˢ K ×ˢ K :=
    Set.prod_mono (fun s hs => (half_pos ht).trans_le hs.1) subset_rfl
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hq.continuousOn.mono hsub)
  have hN : ∀ᶠ a in 𝓝[Set.Ioi 0 ×ˢ K] (t, x), a ∈ Set.Icc (t / 2) (t + 1) ×ˢ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.tendsto (t, x)).eventually (Icc_mem_nhds (half_lt_self ht) (lt_add_one t)))]
      with a ha ha' using ⟨ha', ha.2⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖f y‖) ?_ ?_
    (hf1.norm.const_mul B) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (Body.memLp_of_continuousOn hK hi (hq.continuousOn_section ha.1 ha.2)
      1).aestronglyMeasurable.mul hf1.aestronglyMeasurable
  · filter_upwards [hN] with a ha
    filter_upwards [Body.ae_mem_vol hK] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (a.1, a.2, y) ⟨ha.1, ha.2, hy⟩) (norm_nonneg _)
  · filter_upwards [Body.ae_mem_vol hK] with y hy
    refine Tendsto.mul_const _ ?_
    have hm : Set.MapsTo (fun a : ℝ × V => (a.1, a.2, y)) (Set.Ioi 0 ×ˢ K)
        (Set.Ioi 0 ×ˢ K ×ˢ K) := fun a ha => ⟨ha.1, ha.2, hy⟩
    exact hq.continuousOn.comp (by fun_prop) hm (t, x) ⟨ht, hx⟩

end Kernel

end ReflectedFiber.Operators
