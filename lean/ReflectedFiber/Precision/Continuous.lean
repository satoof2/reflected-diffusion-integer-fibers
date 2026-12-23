module

public import ReflectedFiber.Contracts
import ReflectedFiber.Profile
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential bounds for the worst distance of the reflected diffusion

The continuous part of the section "No lower cutoff on the accuracy" of `paper/spectra.tex`. The
arguments are a heat kernel `q` (`Body.IsHeatKernel`, `Contract.KernelProperties`) and an
orthonormal system of eigenfunctions (`Body.IsSpectrum`) for the same coefficient.

* `heatOp_eigen`: `S_t u_i = exp (-β_i t) u_i` on `K`.
* `beta_zero`, `beta_one_pos`: `β 0 = 0 < β 1`. Positivity of the kernel replaces the connectedness
  argument for weak gradients.
* `heatOp_contraction`: `‖S_t f‖ ≤ exp (-β₁ t) ‖f‖` for `f` of mean zero.
* `worst_bounds_body`: `exp (-β₁ t) / 2 ≤ d t ≤ A exp (-β₁ t)` for all `t > 0`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Precision

/-! ### Square integrable functions -/

section L2

variable {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}

theorem inner_toLp {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- The Cauchy-Schwarz inequality for integrals. -/
theorem sq_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [inner_toLp hf hg, inner_toLp hf hf, inner_toLp hg hg] at h
  simpa only [sq] using h

/-- Parseval's identity for a complete orthonormal system. -/
theorem hasSum_coeff_sq {u : ℕ → α → ℝ} (hu : ∀ i, MemLp (u i) 2 μ)
    (ho : ∀ i j, ∫ x, u i x * u j x ∂μ = if i = j then 1 else 0)
    (hc : ∀ f, MemLp f 2 μ → (∀ i, ∫ x, f x * u i x ∂μ = 0) → f =ᵐ[μ] 0)
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    HasSum (fun i => (∫ x, f x * u i x ∂μ) ^ 2) (∫ x, f x ^ 2 ∂μ) := by
  set v : ℕ → Lp ℝ 2 μ := fun i => (hu i).toLp (u i) with hv
  have hvo : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hv, inner_toLp (hu i) (hu j), ho]
  have hsp : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : ∀ i, ∫ y, x y * u i y ∂μ = 0 := fun i => by
      have h2 := (Submodule.mem_orthogonal' _ x).1 hx (v i) (Submodule.subset_span ⟨i, rfl⟩)
      rw [← inner_toLp (Lp.memLp x) (hu i), Lp.toLp_coeFn]
      exact h2
    exact (Lp.eq_zero_iff_ae_eq_zero).2 (hc x (Lp.memLp x) h1)
  have h := (HilbertBasis.mkOfOrthogonalEqBot hvo hsp).hasSum_inner_mul_inner
    (hf.toLp f) (hf.toLp f)
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, inner_toLp hf hf] at h
  simp only [← sq] at h
  refine h.congr_fun fun i => ?_
  rw [real_inner_comm (hf.toLp f) (v i), hv, inner_toLp hf (hu i), sq]

end L2

section Body

open Body Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
  {β : ℕ → ℝ} {u : ℕ → V → ℝ}

/-! ### The semigroup on eigenfunctions -/

theorem form_comm (hC : IsPosDef C) (G G' : V → V) : form K C G G' = form K C G' G := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  change ⟪C (G x), G' x⟫ = ⟪C (G' x), G x⟫
  rw [hC.symm, real_inner_comm]

/-- The coefficients of a solution decay exponentially. -/
theorem heatOp_coeff (hK : IsCompact K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (i : ℕ) {f : V → ℝ}
    (hf : ContinuousOn f K) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatOp K q t f x * u i x ∂vol K =
      Real.exp (-(β i * t)) * ∫ x, f x * u i x ∂vol K := by
  obtain ⟨G, hG, hder⟩ := h.weak f hf
  obtain ⟨Gi, hGi, heig⟩ := hs.eigen i
  have hui : MemLp (u i) 2 (vol K) := hGi.memLp
  have hfL : MemLp f 2 (vol K) := memLp_of_continuousOn hK hi hf 2
  set a : ℝ → ℝ := fun s => ∫ x, heatOp K q s f x * u i x ∂vol K with ha
  have hd (s : ℝ) (hs0 : 0 < s) : HasDerivAt a (-(β i * a s)) s := by
    have h1 := hder _ _ hGi s hs0
    rw [form_comm hC, heig _ _ (hG s hs0)] at h1
    have e : ∫ x, u i x * heatOp K q s f x ∂vol K = a s :=
      integral_congr_ae (.of_forall fun x => mul_comm _ _)
    rwa [e] at h1
  have hd2 (s : ℝ) (hs0 : 0 < s) : HasDerivAt (fun s => Real.exp (β i * s) * a s) 0 s := by
    have h1 : HasDerivAt (fun s => Real.exp (β i * s)) (Real.exp (β i * s) * β i) s := by
      simpa using ((hasDerivAt_id s).const_mul (β i)).exp
    have h2 := h1.mul (hd s hs0)
    convert h2 using 1
    ring
  -- the initial value
  have hlim : Tendsto a (𝓝[>] 0) (𝓝 (∫ x, f x * u i x ∂vol K)) := by
    have h1 : Tendsto (fun s => (a s - ∫ x, f x * u i x ∂vol K) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (h.initial f hf).mul_const (∫ x, u i x ^ 2 ∂vol K)
      rw [zero_mul] at h2
      refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ h2
      filter_upwards [self_mem_nhdsWithin] with s hs0
      have hwL := (hG s hs0).memLp
      have e : a s - ∫ x, f x * u i x ∂vol K =
          ∫ x, (heatOp K q s f x - f x) * u i x ∂vol K := by
        simp only [sub_mul]
        exact (integral_sub (hwL.integrable_mul hui) (hfL.integrable_mul hui)).symm
      rw [e]
      exact sq_integral_mul_le (hwL.sub hfL) hui
    have h3 := h1.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
    have h4 := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
    simpa using h4.add_const (∫ x, f x * u i x ∂vol K)
  have hlim2 : Tendsto (fun s => Real.exp (β i * s) * a s) (𝓝[>] 0)
      (𝓝 (∫ x, f x * u i x ∂vol K)) := by
    have h1 : Tendsto (fun s => Real.exp (β i * s)) (𝓝[>] 0) (𝓝 1) := by
      have h2 : Continuous fun s => Real.exp (β i * s) := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h3
    simpa using h1.mul hlim
  have hconst : ∀ s > 0, Real.exp (β i * s) * a s = Real.exp (β i * t) * a t := fun s hs0 =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hd2 r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd2 r hr).deriv) hs0 ht
  have h5 : Real.exp (β i * t) * a t = ∫ x, f x * u i x ∂vol K := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim2
    filter_upwards [self_mem_nhdsWithin] with s hs0 using (hconst s hs0).symm
  rw [← h5, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **The continuous representative satisfies the eigenvalue equation pointwise.** -/
theorem heatOp_eigen (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) (i : ℕ) {t : ℝ}
    (ht : 0 < t) {x : V} (hx : x ∈ K) :
    heatOp K q t (u i) x = Real.exp (-(β i * t)) * u i x := by
  have hui := hs.continuousOn i
  have hSc : ContinuousOn (heatOp K q t (u i)) K :=
    (h.continuousOn_heatOp hK hi hui).comp (f := fun x => (t, x)) (by fun_prop)
      fun x hx => ⟨ht, hx⟩
  have hSL := memLp_of_continuousOn hK hi hSc 2
  have huL (j : ℕ) := memLp_of_continuousOn hK hi (hs.continuousOn j) 2
  have hcL := (huL i).const_mul (Real.exp (-(β i * t)))
  have h0 := hs.complete (fun x => heatOp K q t (u i) x - Real.exp (-(β i * t)) * u i x)
    (hSL.sub hcL) fun j => by
      simp only [sub_mul, mul_assoc]
      have i1 : Integrable (fun x => heatOp K q t (u i) x * u j x) (vol K) :=
        hSL.integrable_mul (huL j)
      have i2 : Integrable (fun x => Real.exp (-(β i * t)) * (u i x * u j x)) (vol K) :=
        ((huL i).integrable_mul (huL j)).const_mul _
      rw [integral_sub i1 i2, integral_const_mul, heatOp_coeff hK hi hC h hs j hui ht,
        hs.orthonormal]
      split_ifs with hij
      · rw [hij, sub_self]
      · simp
  refine eqOn_of_ae_eq_vol hK hc hi hSc (continuousOn_const.mul hui) ?_ hx
  filter_upwards [h0] with y hy using sub_eq_zero.1 hy

/-! ### The zero mode and the gap -/

theorem beta_nonneg (hC : IsPosDef C) (hs : IsSpectrum K C β u) (i : ℕ) : 0 ≤ β i := by
  obtain ⟨G, hG, he⟩ := hs.eigen i
  have h1 := he _ _ hG
  rw [hs.orthonormal, ite_eq_left rfl, mul_one] at h1
  rw [← h1]
  refine integral_nonneg fun x => ?_
  by_cases h0 : G x = 0
  · simp [h0]
  · exact (hC.pos _ h0).le

/-- A fixed function of the semigroup is constant, by the maximum principle. -/
theorem const_of_heatOp_eq (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) {f : V → ℝ} (hf : ContinuousOn f K)
    {t : ℝ} (ht : 0 < t) (he : ∀ x ∈ K, heatOp K q t f x = f x) :
    ∃ c, ∀ x ∈ K, f x = c := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn (hi.mono interior_subset) hf
  have hmax : ∀ y ∈ K, f y ≤ f x₀ := fun y hy => hmax hy
  refine ⟨f x₀, fun y hy => ?_⟩
  have hqc := h.continuousOn_section ht hx₀
  have hgc : ContinuousOn (fun y => q t x₀ y * (f x₀ - f y)) K :=
    hqc.mul (continuousOn_const.sub hf)
  have hq := Profile.integrable_of_continuousOn hK hi hqc
  have hqf : Integrable (fun y => q t x₀ y * f y) (vol K) :=
    Profile.integrable_of_continuousOn hK hi (hqc.mul hf)
  have h1 : ∫ y, q t x₀ y * (f x₀ - f y) ∂vol K = 0 := by
    simp only [mul_sub]
    rw [integral_sub (hq.mul_const _) hqf, integral_mul_const, hp.mass t ht x₀ hx₀, one_mul,
      sub_eq_zero]
    exact (he x₀ hx₀).symm
  have hnn : 0 ≤ᵐ[vol K] fun y => q t x₀ y * (f x₀ - f y) := by
    filter_upwards [ae_mem_vol hK] with y hy
    exact mul_nonneg (hp.pos t ht x₀ hx₀ y hy).le (sub_nonneg.2 (hmax y hy))
  have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn
    (Profile.integrable_of_continuousOn hK hi hgc)).1 h1
  have h3 := eqOn_of_ae_eq_vol hK hc hi hgc (continuousOn_const (c := (0 : ℝ))) h2 hy
  have h4 := (mul_eq_zero.1 h3).resolve_left (hp.pos t ht x₀ hx₀ y hy).ne'
  linarith

theorem eigen_const (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) {i : ℕ} (h0 : β i = 0) : ∃ c, ∀ x ∈ K, u i x = c :=
  const_of_heatOp_eq hK hc hi h hp (hs.continuousOn i) one_pos fun x hx => by
    rw [heatOp_eigen hK hc hi hC h hs i one_pos hx, h0]
    simp

/-- Eigenfunctions for nonzero eigenvalues have mean zero. -/
theorem integral_eigen (hK : IsCompact K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) (hs : IsSpectrum K C β u) {i : ℕ}
    (h0 : β i ≠ 0) : ∫ x, u i x ∂vol K = 0 := by
  have h1 := heatOp_coeff hK hi hC h hs i (f := fun _ => 1) continuousOn_const one_pos
  have h2 : ∫ x, heatOp K q 1 (fun _ => 1) x * u i x ∂vol K = ∫ x, u i x ∂vol K := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with x hx
    simp only [heatOp, mul_one]
    rw [hp.mass 1 one_pos x hx, one_mul]
  simp only [h2, one_mul, mul_one] at h1
  by_contra hne
  have h3 : Real.exp (-β i) = 1 := (mul_right_cancel₀ hne (by rw [one_mul]; exact h1)).symm
  rw [Real.exp_eq_one_iff, neg_eq_zero] at h3
  exact h0 h3

theorem beta_zero (hK : IsCompact K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) (hs : IsSpectrum K C β u) : β 0 = 0 := by
  have := isProbabilityMeasure_vol hK hi
  obtain ⟨i, h0⟩ : ∃ i, β i = 0 := by
    by_contra! hne
    have h1 := hs.complete (fun _ => 1) (memLp_const 1) fun i => by
      simpa using integral_eigen hK hi hC h hp hs (hne i)
    obtain ⟨x, hx⟩ := h1.exists
    exact one_ne_zero hx
  exact le_antisymm (h0 ▸ hs.mono (Nat.zero_le i)) (beta_nonneg hC hs 0)

/-- **The first nonconstant eigenvalue is positive.** -/
theorem beta_one_pos (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) : 0 < β 1 := by
  have := isProbabilityMeasure_vol hK hi
  refine (beta_nonneg hC hs 1).lt_of_ne' fun h1 => ?_
  obtain ⟨a, ha⟩ := eigen_const hK hc hi hC h hp hs (beta_zero hK hi hC h hp hs)
  obtain ⟨b, hb⟩ := eigen_const hK hc hi hC h hp hs h1
  have key : ∀ {i j : ℕ} {a b : ℝ}, (∀ x ∈ K, u i x = a) → (∀ x ∈ K, u j x = b) →
      a * b = if i = j then 1 else 0 := fun {i j a b} ha hb => by
    rw [← hs.orthonormal i j]
    have : ∫ x, u i x * u j x ∂vol K = ∫ _x, a * b ∂vol K := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_vol hK] with x hx
      rw [ha x hx, hb x hx]
    rw [this]
    simp
  have e1 := key ha ha
  have e2 := key hb hb
  have e3 := key ha hb
  simp only [ite_true, zero_ne_one, ite_false] at e1 e2 e3
  rcases mul_eq_zero.1 e3 with h2 | h2
  · simp [h2] at e1
  · simp [h2] at e2

/-! ### Contraction on functions of mean zero -/

theorem heatOp_contraction (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) {f : V → ℝ} (hf : ContinuousOn f K) (h0 : ∫ x, f x ∂vol K = 0)
    {t : ℝ} (ht : 0 < t) :
    ∫ x, heatOp K q t f x ^ 2 ∂vol K ≤ Real.exp (-(β 1 * t)) ^ 2 * ∫ x, f x ^ 2 ∂vol K := by
  have huL (j : ℕ) := memLp_of_continuousOn hK hi (hs.continuousOn j) 2
  have hSc : ContinuousOn (heatOp K q t f) K :=
    (h.continuousOn_heatOp hK hi hf).comp (f := fun x => (t, x)) (by fun_prop)
      fun x hx => ⟨ht, hx⟩
  have h1 := hasSum_coeff_sq huL hs.orthonormal hs.complete (memLp_of_continuousOn hK hi hSc 2)
  have h2 := (hasSum_coeff_sq huL hs.orthonormal hs.complete
    (memLp_of_continuousOn hK hi hf 2)).mul_left (Real.exp (-(β 1 * t)) ^ 2)
  refine hasSum_le (fun i => ?_) h1 h2
  rw [heatOp_coeff hK hi hC h hs i hf ht, mul_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨a, ha⟩ := eigen_const hK hc hi hC h hp hs (beta_zero hK hi hC h hp hs)
    have h3 : ∫ x, f x * u 0 x ∂vol K = 0 := by
      have : ∫ x, f x * u 0 x ∂vol K = ∫ x, f x * a ∂vol K := by
        refine integral_congr_ae ?_
        filter_upwards [ae_mem_vol hK] with x hx
        rw [ha x hx]
      rw [this, integral_mul_const, h0, zero_mul]
    simp [h3]
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (sq_nonneg _)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hs.mono hi0) ht.le))

/-! ### The worst distance -/

/-- **Lower bound for the worst start**, from the maximum of the first eigenfunction. -/
theorem worst_lower_body (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) {t : ℝ} (ht : 0 < t) :
    1 / 2 * Real.exp (-(β 1 * t)) ≤ worstTV K q t := by
  have hu := hs.continuousOn 1
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn (hi.mono interior_subset) hu.abs
  have hmax : ∀ y ∈ K, |u 1 y| ≤ |u 1 x| := fun y hy => hmax hy
  have hx0 : 0 < |u 1 x| := by
    refine (abs_nonneg _).lt_of_ne' fun h0 => ?_
    have h1 := hs.orthonormal 1 1
    have h2 : ∫ y, u 1 y * u 1 y ∂vol K = ∫ _y, (0 : ℝ) ∂vol K := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_vol hK] with y hy
      rw [abs_eq_zero.1 (((hmax y hy).trans_eq h0).antisymm (abs_nonneg _)), mul_zero]
    rw [h2] at h1
    simp at h1
  have hqc := h.continuousOn_section ht hx
  have i1 : Integrable (fun y => q t x y * u 1 y) (vol K) :=
    Profile.integrable_of_continuousOn hK hi (hqc.mul hu)
  have e : Real.exp (-(β 1 * t)) * u 1 x = ∫ y, (q t x y - 1) * u 1 y ∂vol K := by
    simp only [sub_mul, one_mul]
    rw [integral_sub i1 (Profile.integrable_of_continuousOn hK hi hu),
      integral_eigen hK hi hC h hp hs (beta_one_pos hK hc hi hC h hp hs).ne', sub_zero]
    exact (heatOp_eigen hK hc hi hC h hs 1 ht hx).symm
  have h1 : Real.exp (-(β 1 * t)) * |u 1 x| ≤ 2 * tv K q t x * |u 1 x| := by
    calc Real.exp (-(β 1 * t)) * |u 1 x| = |Real.exp (-(β 1 * t)) * u 1 x| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∫ y, |(q t x y - 1) * u 1 y| ∂vol K := by rw [e]; exact abs_integral_le_integral_abs
      _ ≤ ∫ y, |q t x y - 1| * |u 1 x| ∂vol K := by
          refine integral_mono_ae
            (Profile.integrable_of_continuousOn hK hi ((hqc.sub continuousOn_const).mul hu).abs)
            (Profile.integrable_of_continuousOn hK hi
              ((hqc.sub continuousOn_const).abs.mul continuousOn_const)) ?_
          filter_upwards [ae_mem_vol hK] with y hy
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hmax y hy) (abs_nonneg _)
      _ = 2 * tv K q t x * |u 1 x| := by rw [integral_mul_const, tv]; ring
  have h2 := le_of_mul_le_mul_right h1 hx0
  have h3 := Profile.tv_le_worstTV hK hi h hp ht hx
  linarith

/-- **Upper bound after a unit of smoothing.** -/
theorem worst_upper_body (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) {B : ℝ} (hB : ∀ x ∈ K, ∀ y ∈ K, |q 1 x y - 1| ≤ B) {t : ℝ}
    (ht : 0 < t) : worstTV K q (1 + t) ≤ B / 2 * Real.exp (-(β 1 * t)) := by
  have := isProbabilityMeasure_vol hK hi
  refine Profile.worstTV_le hi fun x hx => ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx x hx)
  have h1t : (0 : ℝ) < 1 + t := by positivity
  have hq1 := h.continuousOn_section one_pos hx
  have hq2 := h.continuousOn_section h1t hx
  have hfc : ContinuousOn (fun y => q 1 x y - 1) K := hq1.sub continuousOn_const
  have hf0 : ∫ y, (q 1 x y - 1) ∂vol K = 0 := by
    rw [integral_sub (Profile.integrable_of_continuousOn hK hi hq1) (integrable_const _),
      hp.mass 1 one_pos x hx]
    simp
  have e : ∀ y ∈ K, heatOp K q t (fun y => q 1 x y - 1) y = q (1 + t) x y - 1 := fun y hy => by
    have hqy := h.continuousOn_section ht hy
    have i1 : Integrable (fun w => q t y w * q 1 x w) (vol K) :=
      Profile.integrable_of_continuousOn hK hi (hqy.mul hq1)
    simp only [heatOp, mul_sub, mul_one]
    rw [integral_sub i1
      (Profile.integrable_of_continuousOn hK hi hqy), hp.mass t ht y hy,
      ← hp.comp 1 one_pos t ht x hx y hy]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with w hw
    rw [hp.symm t ht y hy w hw, mul_comm]
  have h1 := heatOp_contraction hK hc hi hC h hp hs hfc hf0 ht
  have h2 : ∫ y, heatOp K q t (fun y => q 1 x y - 1) y ^ 2 ∂vol K =
      ∫ y, |q (1 + t) x y - 1| ^ 2 ∂vol K := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with y hy
    rw [e y hy, sq_abs]
  have h3 : ∫ y, (q 1 x y - 1) ^ 2 ∂vol K ≤ B ^ 2 := by
    calc _ ≤ ∫ _y, B ^ 2 ∂vol K := by
          refine integral_mono_ae (Profile.integrable_of_continuousOn hK hi (hfc.pow 2))
            (integrable_const _) ?_
          filter_upwards [ae_mem_vol hK] with y hy
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx y hy) 2
      _ = B ^ 2 := by simp
  have h4 : (∫ y, |q (1 + t) x y - 1| ∂vol K) ^ 2 ≤ (Real.exp (-(β 1 * t)) * B) ^ 2 := by
    have hL : MemLp (fun y => |q (1 + t) x y - 1|) 2 (vol K) :=
      memLp_of_continuousOn hK hi (hq2.sub continuousOn_const).abs 2
    have h5 := sq_integral_mul_le hL (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at h5
    refine h5.trans ?_
    rw [← h2, mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  have h6 := (pow_le_pow_iff_left₀ (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg (Real.exp_pos _).le hB0) two_ne_zero).1 h4
  rw [tv]
  linarith

/-- **Exponential bounds at all positive times.** -/
theorem worst_bounds_body (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : IsPosDef C) (h : IsHeatKernel K C q) (hp : KernelProperties K q)
    (hs : IsSpectrum K C β u) : ∃ A, 1 ≤ A ∧ ∀ t > 0,
      1 / 2 * Real.exp (-(β 1 * t)) ≤ worstTV K q t ∧
        worstTV K q t ≤ A * Real.exp (-(β 1 * t)) := by
  have hβ := beta_one_pos hK hc hi hC h hp hs
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn
    ((Profile.continuousOn_kernel h one_pos).sub (continuousOn_const (c := (1 : ℝ))))
  have hB : ∀ x ∈ K, ∀ y ∈ K, |q 1 x y - 1| ≤ B := fun x hx y hy => hB (x, y) ⟨hx, hy⟩
  refine ⟨max 1 (B / 2) * Real.exp (β 1),
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp hβ.le),
    fun t ht => ⟨worst_lower_body hK hc hi hC h hp hs ht, ?_⟩⟩
  rw [mul_assoc, ← Real.exp_add]
  rcases le_or_gt t 1 with h1 | h1
  · refine (Profile.worstTV_le hi fun x hx => Profile.tv_le_one hK hi h hp ht hx).trans ?_
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by nlinarith))
  · have h2 := worst_upper_body hK hc hi hC h hp hs hB (sub_pos.2 h1)
    rw [add_sub_cancel] at h2
    have e : β 1 + -(β 1 * t) = -(β 1 * (t - 1)) := by ring
    rw [e]
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Body

end ReflectedFiber.Precision
