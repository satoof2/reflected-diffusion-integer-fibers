module

public import ReflectedFiber.NeumannSpectral.Abstract
public import ReflectedFiber.NeumannSpectral.ConvexBody

/-!
# Spectrum of the reflected form on a convex body

## Proved without open inputs

* `exists_eq_smul_one_of_energy_eq_zero`: zero modes are constant.
* `isSpectrum_nonneg`, `isSpectrum_zero`, `isSpectrum_gap`, `isSpectrum_unique`,
  `isSpectrum_minimax`, `isSpectrum_le_of_family`: consequences for *every* `Body.IsSpectrum`.
  They do not assert that one exists.
* `isSpectrum_of_rep`, `exists_l2_of_isSpectrum`: `Body.IsSpectrum` is an `L²` spectrum of
  `reflectedForm` with continuous representatives.

## Conditional

* `exists_l2Spectrum`, `poincare_of_sobolevCompact`: from `Contract.SobolevCompact K`.
* `exists_isSpectrum_of_compact_of_rep`: moreover from continuity up to the boundary of
  `exp (-t A) f` for one `t > 0`.

The two inputs are explicit hypotheses and are not proved here, so existence of `Body.IsSpectrum`
remains open.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-! ### Zero modes, without any hypothesis on compactness -/

section ZeroModes

variable (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫)

theorem reflectedForm_eq_form (u v : sobolev K) :
    (reflectedForm K hs hp).a u v = Body.form K C (grad K u) (grad K v) :=
  reflectedForm_apply K hs hp u v

theorem one_ae : incl K (one K) =ᵐ[Body.vol K] fun _ => (1 : ℝ) :=
  (memLp_const (μ := ProbabilityTheory.cond volume K) (p := 2) (1 : ℝ)).coeFn_toLp

theorem inner_one_left (f : L2 K) : ⟪incl K (one K), f⟫ = ∫ x, f x ∂Body.vol K := by
  rw [inner_L2 (K := K) one_ae .rfl]; simp

theorem norm_one_sq (hK : IsCompact K) (hi : (interior K).Nonempty) :
    ‖incl K (one K)‖ ^ 2 = 1 := by
  have := Body.isProbabilityMeasure_vol hK hi
  rw [← real_inner_self_eq_norm_sq, inner_L2 (K := K) one_ae one_ae]
  simp

theorem incl_one_ne_zero (hK : IsCompact K) (hi : (interior K).Nonempty) :
    incl K (one K) ≠ 0 := fun h => by simpa [h] using norm_one_sq hK hi

/-- **Zero modes are constant.** -/
theorem exists_eq_smul_one_of_energy_eq_zero (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {u : sobolev K} (hu : (reflectedForm K hs hp).a u u = 0) :
    ∃ c : ℝ, u = c • one K := by
  have hgrad : grad K u = 0 := by
    obtain ⟨c, hc0, hell⟩ := exists_elliptic hs hp
    have h1 : c * ‖grad K u‖ ^ 2 ≤ (reflectedForm K hs hp).a u u := by
      rw [reflectedForm_apply, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
      have h2 : Integrable (fun x => ⟪C (grad K u x), grad K u x⟫)
          (ProbabilityTheory.cond volume K) := by
        refine (L2.integrable_inner (𝕜 := ℝ) (C.compLp (grad K u)) (grad K u)).congr ?_
        filter_upwards [C.coeFn_compLp (grad K u)] with x hx
        rw [hx]
      refine integral_mono ((L2.integrable_inner _ _).const_mul c) h2 fun x => ?_
      change c * ⟪grad K u x, grad K u x⟫ ≤ _
      rw [real_inner_self_eq_norm_sq]
      exact hell _
    rw [hu] at h1
    have h2 : ‖grad K u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2.antisymm (sq_nonneg _)))
  obtain ⟨c, hcu⟩ := ae_eq_const_of_weakGrad_eq_zero hK hc hi (Lp.memLp (incl K u))
    fun φ hφ w => by
      have h1 := mem_sobolev.1 u.2 φ hφ w
      have h2 : ∫ x, φ x * ⟪grad K u x, w⟫ ∂ProbabilityTheory.cond volume K = 0 := by
        rw [hgrad]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero V 2 (ProbabilityTheory.cond volume K)] with x hx
        rw [hx]; simp
      have h3 : ∫ x, incl K u x * fderiv ℝ φ x w ∂ProbabilityTheory.cond volume K =
          -∫ x, φ x * ⟪grad K u x, w⟫ ∂ProbabilityTheory.cond volume K := h1
      rw [h3, h2, neg_zero]
  refine ⟨c, incl_injective hc hK.measurableSet ?_⟩
  rw [map_smul]
  refine Lp.ext ?_
  filter_upwards [hcu, Lp.coeFn_smul c (incl K (one K)), one_ae (K := K)] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]

end ZeroModes

/-! ### The spectrum in `L²`, from compactness of `H¹(K) → L²(K)` -/

section L2Spectrum

variable (hC : Body.IsPosDef C)

/-- The reflected form of a positive definite coefficient. -/
noncomputable abbrev bodyForm (K : Set V) {C : V →L[ℝ] V} (hC : Body.IsPosDef C) :
    ClosedForm (L2 K) (sobolev K) := reflectedForm K hC.symm hC.pos

/-- **Existence of the `L²` spectrum.** The only open input is `Contract.SobolevCompact K`
(Sobolev theory). Continuity of the eigenfunctions is not claimed. -/
theorem exists_l2Spectrum [Nontrivial V] (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hcpt : Contract.SobolevCompact K) :
    ∃ β e, (bodyForm K hC).IsSpectrum β e :=
  ClosedForm.exists_isSpectrum (denseRange_incl hc hK.measurableSet)
    (ClosedForm.isCompactOperator_res (Q := bodyForm K hC)
      (isCompactOperator_incl_of_sobolevCompact hcpt) 1)
    (not_finiteDimensional_L2 hK hi)

variable {hC} {β : ℕ → ℝ} {e : ℕ → sobolev K}

/-- The lowest eigenvalue is zero. -/
theorem l2Spectrum_zero (hK : IsCompact K) (hi : (interior K).Nonempty)
    (h : (bodyForm K hC).IsSpectrum β e) : β 0 = 0 :=
  h.eigenvalue_zero (o := one K) (reflectedForm_one hC.symm hC.pos) (incl_one_ne_zero hK hi)

/-- **Spectral gap.** -/
theorem l2Spectrum_gap (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : (bodyForm K hC).IsSpectrum β e) : 0 < β 1 :=
  h.gap_pos (g := incl K (one K)) fun u hu => by
    obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_energy_eq_zero hC.symm hC.pos hK hc hi hu
    exact ⟨c, map_smul _ _ _⟩

/-- The first eigenvector is a constant of absolute value one. -/
theorem l2Spectrum_first (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : (bodyForm K hC).IsSpectrum β e) : ∃ c : ℝ, c ^ 2 = 1 ∧ e 0 = c • one K := by
  obtain ⟨c, h1⟩ := exists_eq_smul_one_of_energy_eq_zero hC.symm hC.pos hK hc hi
    (u := e 0) (by
      have h2 := h.eigen 0 (e 0)
      rwa [l2Spectrum_zero hK hi h, zero_mul] at h2)
  refine ⟨c, ?_, h1⟩
  have h2 := h.orthonormal.1 0
  have h3 : ‖incl K (e 0)‖ = 1 := h2
  have h4 := norm_one_sq hK hi
  rw [h1, map_smul, norm_smul] at h3
  have h5 : (‖c‖ * ‖incl K (one K)‖) ^ 2 = 1 := by rw [h3, one_pow]
  rwa [mul_pow, h4, mul_one, Real.norm_eq_abs, sq_abs] at h5

/-- A function is orthogonal to the first eigenvector if and only if its mean vanishes. -/
theorem inner_first_eq_zero_iff (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : (bodyForm K hC).IsSpectrum β e) (f : L2 K) :
    ⟪f, incl K (e 0)⟫ = 0 ↔ ∫ x, f x ∂Body.vol K = 0 := by
  obtain ⟨c, hc1, he⟩ := l2Spectrum_first hK hc hi h
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  rw [he, map_smul, real_inner_smul_right, real_inner_comm, inner_one_left, mul_eq_zero]
  exact or_iff_right hc0

/-- Poincaré inequality with the sharp constant `β 1`, for mean-zero functions. -/
theorem poincare_of_l2Spectrum (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : (bodyForm K hC).IsSpectrum β e) {u : sobolev K}
    (hu : ∫ x, incl K u x ∂Body.vol K = 0) :
    β 1 * ‖incl K u‖ ^ 2 ≤ (bodyForm K hC).a u u :=
  h.le_energy fun j hj => by
    obtain rfl : j = 0 := by omega
    exact (inner_first_eq_zero_iff hK hc hi h _).2 hu

/-- Exponential convergence to the mean in `L²`, for mean-zero initial functions. -/
theorem norm_heat_le_of_l2Spectrum (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : (bodyForm K hC).IsSpectrum β e) {t : ℝ} (ht : 0 ≤ t)
    {f : L2 K} (hf : ∫ x, f x ∂Body.vol K = 0) :
    ‖(bodyForm K hC).heat t f‖ ≤ Real.exp (-(t * β 1)) * ‖f‖ :=
  h.norm_heat_le (denseRange_incl hc hK.measurableSet) ht fun j hj => by
    obtain rfl : j = 0 := by omega
    exact (inner_first_eq_zero_iff hK hc hi h _).2 hf

/-- **Poincaré inequality** on a convex body, from compactness of the embedding. -/
theorem poincare_of_sobolevCompact [Nontrivial V] (hC : Body.IsPosDef C) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hcpt : Contract.SobolevCompact K) :
    ∃ g > 0, ∀ f G, Body.HasWeakGrad K f G → ∫ x, f x ∂Body.vol K = 0 →
      g * ∫ x, f x ^ 2 ∂Body.vol K ≤ Body.form K C G G := by
  obtain ⟨β, e, h⟩ := exists_l2Spectrum hC hK hc hi hcpt
  refine ⟨β 1, l2Spectrum_gap hK hc hi h, fun f G hf h0 => ?_⟩
  obtain ⟨u, h1, h2⟩ := exists_sobolev hf
  have h3 := poincare_of_l2Spectrum hK hc hi h (u := u) (by rw [integral_congr_ae h1, h0])
  have h4 : ‖incl K u‖ ^ 2 = ∫ x, f x ^ 2 ∂Body.vol K := by
    rw [← real_inner_self_eq_norm_sq, inner_L2 h1 h1]; simp only [sq]
  have h5 : (bodyForm K hC).a u u = Body.form K C G G := by
    rw [reflectedForm_eq_form]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  rwa [h4, h5] at h3

end L2Spectrum

/-! ### The shared predicate `Body.IsSpectrum` -/

section Shared

theorem hasWeakGrad_congr_ae {f f' : V → ℝ} {G G' : V → V} (h : Body.HasWeakGrad K f G)
    (hf : f =ᵐ[Body.vol K] f') (hG : G =ᵐ[Body.vol K] G') : Body.HasWeakGrad K f' G' where
  memLp := h.memLp.ae_eq hf
  memLp_grad := h.memLp_grad.ae_eq hG
  integral_eq φ h1 h2 h3 w := by
    have h4 : ∫ x, f' x * fderiv ℝ φ x w ∂Body.vol K = ∫ x, f x * fderiv ℝ φ x w ∂Body.vol K :=
      integral_congr_ae (hf.mono fun x hx => by simp only [hx])
    have h5 : ∫ x, φ x * ⟪G' x, w⟫ ∂Body.vol K = ∫ x, φ x * ⟪G x, w⟫ ∂Body.vol K :=
      integral_congr_ae (hG.mono fun x hx => by simp only [hx])
    rw [h4, h5]
    exact h.integral_eq φ h1 h2 h3 w

theorem form_congr_ae {G G' H H' : V → V} (h : G =ᵐ[Body.vol K] G') (h' : H =ᵐ[Body.vol K] H') :
    Body.form K C G H = Body.form K C G' H' := by
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with x h1 h2
  rw [h1, h2]

variable {hC : Body.IsPosDef C} {β : ℕ → ℝ}

/-- An `L²` spectrum with continuous representatives is a spectrum in the sense of `Contracts`. -/
theorem isSpectrum_of_rep {e : ℕ → sobolev K} (h : (bodyForm K hC).IsSpectrum β e)
    {u : ℕ → V → ℝ} (hu : ∀ i, ContinuousOn (u i) K)
    (hue : ∀ i, incl K (e i) =ᵐ[Body.vol K] u i) : Body.IsSpectrum K C β u where
  mono := h.mono
  tendsto := h.tendsto
  continuousOn := hu
  eigen i := by
    refine ⟨grad K (e i), hasWeakGrad_congr_ae (hasWeakGrad_sobolev (e i)) (hue i) .rfl,
      fun v Gv hv => ?_⟩
    obtain ⟨w, h1, h2⟩ := exists_sobolev hv
    have h3 := h.eigen i w
    rw [reflectedForm_eq_form, form_congr_ae .rfl h2] at h3
    exact h3.trans (congrArg _ (inner_L2 (hue i) h1))
  orthonormal i j := (inner_L2 (hue i) (hue j)).symm.trans (h.inner_eq i j)
  complete f hf h0 := by
    let F : L2 K := hf.toLp f
    have hF : F =ᵐ[Body.vol K] f := hf.coeFn_toLp
    have h1 : F = 0 := h.complete F fun i => (inner_L2 hF (hue i)).trans (h0 i)
    exact hF.symm.trans ((Lp.eq_zero_iff_ae_eq_zero).1 h1)

/-- Conversely, every spectrum in the sense of `Contracts` is an `L²` spectrum of the reflected
form. -/
theorem exists_l2_of_isSpectrum (hC : Body.IsPosDef C) {u : ℕ → V → ℝ}
    (h : Body.IsSpectrum K C β u) :
    ∃ e : ℕ → sobolev K, (bodyForm K hC).IsSpectrum β e ∧
      ∀ i, incl K (e i) =ᵐ[Body.vol K] u i := by
  choose G hG hG' using h.eigen
  choose e he he' using fun i => exists_sobolev (hG i)
  refine ⟨e, ⟨h.mono, h.tendsto, fun i v => ?_, ?_, fun f hf => ?_⟩, he⟩
  · rw [reflectedForm_eq_form, form_congr_ae (he' i) .rfl, hG' i _ _ (hasWeakGrad_sobolev v)]
    exact congrArg _ (inner_L2 (he i) .rfl).symm
  · exact orthonormal_iff_ite.2 fun i j => (inner_L2 (he i) (he j)).trans (h.orthonormal i j)
  · refine (Lp.eq_zero_iff_ae_eq_zero).2 (h.complete f (Lp.memLp f) fun i => ?_)
    exact (inner_L2 (K := K) .rfl (he i)).symm.trans (hf i)

/-- If the heat semigroup maps `L²` to continuous functions at one positive time, eigenvectors
have continuous representatives. -/
theorem exists_rep_of_heat_rep (hK : IsCompact K) (hc : Convex ℝ K) {e : ℕ → sobolev K}
    (h : (bodyForm K hC).IsSpectrum β e)
    (hrep : ∃ t > 0, ∀ f, ∃ g : V → ℝ, ContinuousOn g K ∧
      (bodyForm K hC).heat t f =ᵐ[Body.vol K] g) (i : ℕ) :
    ∃ g : V → ℝ, ContinuousOn g K ∧ incl K (e i) =ᵐ[Body.vol K] g := by
  obtain ⟨t, ht, hrep⟩ := hrep
  obtain ⟨g, hg, hfg⟩ := hrep (incl K (e i))
  have h1 : (bodyForm K hC).heat t (incl K (e i)) = Real.exp (-(t * β i)) • incl K (e i) :=
    h.heat_eigenvector (denseRange_incl hc hK.measurableSet) ht.le i
  rw [h1] at hfg
  refine ⟨fun x => (Real.exp (-(t * β i)))⁻¹ * g x, continuousOn_const.mul hg, ?_⟩
  filter_upwards [hfg, Lp.coeFn_smul (Real.exp (-(t * β i))) (incl K (e i))] with x h2 h3
  rw [← h2, h3, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- **Existence of `Body.IsSpectrum`, conditional.** Open inputs: compactness of `H¹(K) → L²(K)`
(`hcpt`, Sobolev theory) and continuity up to the boundary of `exp (-t A) f` at one positive time
(`hrep`, Neumann heat kernel). -/
theorem exists_isSpectrum_of_compact_of_rep [Nontrivial V] (hC : Body.IsPosDef C)
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hcpt : Contract.SobolevCompact K)
    (hrep : ∃ t > 0, ∀ f, ∃ g : V → ℝ, ContinuousOn g K ∧
      (bodyForm K hC).heat t f =ᵐ[Body.vol K] g) :
    ∃ β u, Body.IsSpectrum K C β u := by
  obtain ⟨β, e, h⟩ := exists_l2Spectrum hC hK hc hi hcpt
  choose u hu hue using exists_rep_of_heat_rep hK hc h hrep
  exact ⟨β, u, isSpectrum_of_rep h hu hue⟩

/-! ### Consequences for every `Body.IsSpectrum`, used in Spectrum and Precision -/

variable {u : ℕ → V → ℝ}

theorem isSpectrum_nonneg (hC : Body.IsPosDef C) (h : Body.IsSpectrum K C β u) (i : ℕ) :
    0 ≤ β i := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  exact he.nonneg i

theorem isSpectrum_zero (hC : Body.IsPosDef C) (hK : IsCompact K) (hi : (interior K).Nonempty)
    (h : Body.IsSpectrum K C β u) : β 0 = 0 := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  exact l2Spectrum_zero hK hi he

theorem isSpectrum_gap (hC : Body.IsPosDef C) (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : Body.IsSpectrum K C β u) : 0 < β 1 := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  exact l2Spectrum_gap hK hc hi he

/-- The eigenvalues do not depend on the choice of eigenfunctions. -/
theorem isSpectrum_unique (hC : Body.IsPosDef C) {β' : ℕ → ℝ} {u' : ℕ → V → ℝ}
    (h : Body.IsSpectrum K C β u) (h' : Body.IsSpectrum K C β' u') : β = β' := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  obtain ⟨e', he', -⟩ := exists_l2_of_isSpectrum hC h'
  exact he.eigenvalues_unique he'

/-- **Courant–Fischer** for every spectrum in the sense of `Contracts`. -/
theorem isSpectrum_minimax (hC : Body.IsPosDef C) (h : Body.IsSpectrum K C β u) (i : ℕ) :
    IsLeast {M | ∃ W : Submodule ℝ (sobolev K), Module.finrank ℝ W = i + 1 ∧
      ∀ w ∈ W, Body.form K C (grad K w) (grad K w) ≤ M * ∫ x, incl K w x ^ 2 ∂Body.vol K}
      (β i) := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  have h1 (w : sobolev K) : ∫ x, incl K w x ^ 2 ∂Body.vol K = ‖incl K w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2 (K := K) .rfl .rfl]; simp only [sq]
  simp only [h1, ← reflectedForm_eq_form hC.symm hC.pos]
  exact he.isLeast_minimax i

theorem coeFn_sum_smul {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {ι : Type*} {μ : Measure X} (s : Finset ι) (c : ι → ℝ) (F : ι → Lp G 2 μ)
    {f : ι → X → G}
    (h : ∀ i, F i =ᵐ[μ] f i) :
    (∑ i ∈ s, c i • F i : Lp G 2 μ) =ᵐ[μ] fun x => ∑ i ∈ s, c i • f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero G 2 μ] with x hx
    simpa using hx
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • F i) (∑ i ∈ s, c i • F i), Lp.coeFn_smul (c i) (F i),
      h i, ih] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hi]

/-- The minimax bound for `i + 1` functions with weak gradients, linearly independent in `L²`. In
Spectrum it is applied to the limits of `i + 1` discrete eigenfunctions. -/
theorem isSpectrum_le_of_family (hC : Body.IsPosDef C) (h : Body.IsSpectrum K C β u) {i : ℕ}
    {f : Fin (i + 1) → V → ℝ} {G : Fin (i + 1) → V → V}
    (hf : ∀ j, Body.HasWeakGrad K (f j) (G j))
    (hli : ∀ c : Fin (i + 1) → ℝ, ∫ x, (∑ j, c j * f j x) ^ 2 ∂Body.vol K = 0 → c = 0) {M : ℝ}
    (hM : ∀ c : Fin (i + 1) → ℝ, Body.form K C (fun x => ∑ j, c j • G j x)
      (fun x => ∑ j, c j • G j x) ≤ M * ∫ x, (∑ j, c j * f j x) ^ 2 ∂Body.vol K) : β i ≤ M := by
  obtain ⟨e, he, -⟩ := exists_l2_of_isSpectrum hC h
  choose w hw hw' using fun j => exists_sobolev (hf j)
  have h1 (c : Fin (i + 1) → ℝ) :
      ‖incl K (∑ j, c j • w j)‖ ^ 2 = ∫ x, (∑ j, c j * f j x) ^ 2 ∂Body.vol K := by
    have h2 : incl K (∑ j, c j • w j) =ᵐ[Body.vol K] fun x => ∑ j, c j * f j x := by
      simp only [map_sum, map_smul]
      exact coeFn_sum_smul _ c _ hw
    rw [← real_inner_self_eq_norm_sq, inner_L2 h2 h2]; simp only [sq]
  have h3 (c : Fin (i + 1) → ℝ) : grad K (∑ j, c j • w j) =ᵐ[Body.vol K]
      fun x => ∑ j, c j • G j x := by
    simp only [map_sum, map_smul]
    exact coeFn_sum_smul _ c _ hw'
  refine he.le_of_family (f := w) ?_ fun c => ?_
  · refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (hli c ?_)
    rw [← h1, hc]; simp
  · rw [reflectedForm_eq_form, form_congr_ae (h3 c) (h3 c)]
    exact (hM c).trans_eq (congrArg _ (h1 c).symm)

end Shared

end ReflectedFiber.Neumann
