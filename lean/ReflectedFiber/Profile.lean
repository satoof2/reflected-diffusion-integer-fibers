module

public import ReflectedFiber.CompactContract
import ReflectedFiber.Columns
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The worst-case distance and its inverse at fixed accuracy

This file proves the sections "Compact intervals of time" and "Strict crossing" of
`paper/spectra.tex` for a heat kernel `q` of the limiting problem.

* `strictProfile_body`: the limiting worst distance decreases strictly from one to zero.
* `profileLimit`: the discrete worst distances converge to it uniformly over all `t > 0`.
* `fixedPrecision`: the mixing times converge relatively, uniformly over `δ ≤ ε ≤ ε₀ < 1`.

The arguments are `Body.IsHeatKernel`, `Contract.KernelProperties` and, for the two
limits, `Contract.KernelLimit`.

## Differences from the paper

* Small times use the initial condition of the limiting kernel instead of the tail bound of the
  walk: a bump of small mean is almost unchanged at small times. The discrete distances are
  controlled at all times by monotonicity (`uniform_of_pointwise`), so no estimate at times
  `o(L²)` is needed.
* The distance is positive at finite times because `∫ (q_t(x, ·) - 1)² = q_{2t}(x, x) - 1`. No
  spectral theorem is used.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Profile

/-! ### The limiting profile -/

section Limit

open Body Contract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}

theorem integrable_of_continuousOn (hK : IsCompact K) (hi : (interior K).Nonempty) {f : V → ℝ}
    (hf : ContinuousOn f K) : Integrable f (vol K) :=
  memLp_one_iff_integrable.1 (memLp_of_continuousOn hK hi hf 1)

theorem integrable_prod_of_continuousOn (hK : IsCompact K) (hi : (interior K).Nonempty)
    {f : V × V → ℝ} (hf : ContinuousOn f (K ×ˢ K)) : Integrable f ((vol K).prod (vol K)) := by
  have := isProbabilityMeasure_vol hK hi
  have h : (vol K).restrict K = vol K := Measure.restrict_eq_self_of_ae_mem (ae_mem_vol hK)
  have h2 : IntegrableOn f (K ×ˢ K) ((vol K).prod (vol K)) := hf.integrableOn_compact (hK.prod hK)
  rwa [IntegrableOn, ← Measure.prod_restrict, h] at h2

/-- Integration over the body preserves continuity in the parameters. -/
theorem continuousOn_integral (hK : IsCompact K) (hi : (interior K).Nonempty)
    {Φ : ℝ × V × V → ℝ} (hΦ : ContinuousOn Φ (Ioi 0 ×ˢ K ×ˢ K)) :
    ContinuousOn (fun a : ℝ × V => ∫ y, Φ (a.1, a.2, y) ∂vol K) (Ioi 0 ×ˢ K) := by
  have := isProbabilityMeasure_vol hK hi
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht : 0 < t := ht
  have hsub : Icc (t / 2) (t + 1) ×ˢ K ×ˢ K ⊆ Ioi (0 : ℝ) ×ˢ K ×ˢ K :=
    prod_mono (fun s hs => (half_pos ht).trans_le hs.1) subset_rfl
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.prod (hK.prod hK)).exists_bound_of_continuousOn (hΦ.mono hsub)
  have hN : ∀ᶠ a in 𝓝[Ioi 0 ×ˢ K] (t, x), a ∈ Icc (t / 2) (t + 1) ×ˢ K := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_fst.tendsto (t, x)).eventually (Icc_mem_nhds (half_lt_self ht) (lt_add_one t)))]
      with a ha ha' using ⟨ha', ha.2⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (integrable_of_continuousOn hK hi (hΦ.comp (f := fun y => (a.1, a.2, y)) (by fun_prop)
      fun y hy => ⟨ha.1, ha.2, hy⟩)).aestronglyMeasurable
  · filter_upwards [hN] with a ha
    filter_upwards [ae_mem_vol hK] with y hy using hB (a.1, a.2, y) ⟨ha.1, ha.2, hy⟩
  · filter_upwards [ae_mem_vol hK] with y hy
    exact hΦ.comp (f := fun a : ℝ × V => (a.1, a.2, y)) (by fun_prop)
      (fun a (ha : a ∈ Ioi (0 : ℝ) ×ˢ K) => ⟨ha.1, ha.2, hy⟩) (t, x) ⟨ht, hx⟩

theorem continuousOn_kernel (h : IsHeatKernel K C q) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun a : V × V => q s a.1 a.2) (K ×ˢ K) :=
  h.continuousOn.comp (f := fun a : V × V => (s, a.1, a.2)) (by fun_prop)
    fun _ ha => ⟨hs, ha.1, ha.2⟩

theorem continuousOn_tv (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q) :
    ContinuousOn (fun a : ℝ × V => tv K q a.1 a.2) (Ioi 0 ×ˢ K) :=
  continuousOn_const.mul (continuousOn_integral hK hi
    (Φ := fun a => |q a.1 a.2.1 a.2.2 - 1|) (h.continuousOn.sub continuousOn_const).abs)

theorem tv_nonneg (t : ℝ) (x : V) : 0 ≤ tv K q t x :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)

theorem tv_le_one (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) : tv K q t x ≤ 1 := by
  have := isProbabilityMeasure_vol hK hi
  have hq := integrable_of_continuousOn hK hi (h.continuousOn_section ht hx)
  have h1 : ∫ y, |q t x y - 1| ∂vol K ≤ ∫ y, (q t x y + 1) ∂vol K := by
    refine integral_mono_ae (hq.sub (integrable_const 1)).abs (hq.add (integrable_const 1)) ?_
    filter_upwards [ae_mem_vol hK] with y hy
    have := hp.pos t ht x hx y hy
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_add hq (integrable_const 1), hp.mass t ht x hx, integral_const] at h1
  simp only [probReal_univ, smul_eq_mul, mul_one] at h1
  rw [tv]
  linarith

theorem bddAbove_tv (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t) :
    BddAbove (range fun x : K => tv K q t x) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact tv_le_one hK hi h hp ht x.2⟩

theorem tv_le_worstTV (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) :
    tv K q t x ≤ worstTV K q t :=
  le_ciSup (bddAbove_tv hK hi h hp ht) (⟨x, hx⟩ : K)

theorem worstTV_le (hi : (interior K).Nonempty) {t B : ℝ} (hB : ∀ x ∈ K, tv K q t x ≤ B) :
    worstTV K q t ≤ B := by
  have : Nonempty K := (hi.mono interior_subset).to_subtype
  exact ciSup_le fun x => hB x x.2

theorem worstTV_nonneg (t : ℝ) : 0 ≤ worstTV K q t := Real.iSup_nonneg fun _ => tv_nonneg t _

/-- The worst distance is attained. -/
theorem exists_tv_eq (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t) : ∃ x ∈ K, tv K q t x = worstTV K q t := by
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn (hi.mono interior_subset)
    ((continuousOn_tv hK hi h).comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩)
  exact ⟨x, hx, le_antisymm (tv_le_worstTV hK hi h hp ht hx) (worstTV_le hi fun y hy => hm hy)⟩

theorem continuousOn_worstTV (hK : IsCompact K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) : ContinuousOn (worstTV K q) (Ioi 0) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (Function.uncurry fun (t : Ioi (0 : ℝ)) (x : K) => tv K q t x) := by
    refine (continuousOn_tv hK hi h).comp_continuous
      (f := fun a : Ioi (0 : ℝ) × K => ((a.1 : ℝ), (a.2 : V))) (by fun_prop) fun a => ⟨a.1.2, a.2.2⟩
  have := isCompact_univ.continuous_sSup
    (f := fun (t : Ioi (0 : ℝ)) (x : K) => tv K q t x) hc
  simp only [image_univ, sSup_range] at this
  exact this

/-- Testing the distance with a function between `0` and `1`. -/
theorem heatOp_sub_le_tv (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {f : V → ℝ} (hf : ContinuousOn f K) (h01 : ∀ x ∈ K, f x ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) :
    heatOp K q t f x - ∫ y, f y ∂vol K ≤ tv K q t x := by
  have := isProbabilityMeasure_vol hK hi
  have hqc := h.continuousOn_section ht hx
  have hq := integrable_of_continuousOn hK hi hqc
  have hfi := integrable_of_continuousOn hK hi hf
  have hqf : Integrable (fun y => q t x y * f y) (vol K) :=
    integrable_of_continuousOn hK hi (hqc.mul hf)
  have j1 : Integrable (fun y => q t x y * f y - f y) (vol K) := hqf.sub hfi
  have j2 : Integrable (fun y => 1 / 2 * q t x y - 1 / 2) (vol K) :=
    (hq.const_mul _).sub (integrable_const _)
  have e : heatOp K q t f x - ∫ y, f y ∂vol K =
      ∫ y, (q t x y * f y - f y - (1 / 2 * q t x y - 1 / 2)) ∂vol K := by
    rw [integral_sub j1 j2,
      integral_sub hqf hfi, integral_sub (hq.const_mul _) (integrable_const _),
      integral_const_mul, hp.mass t ht x hx, integral_const]
    simp [heatOp]
  rw [e, tv, ← integral_const_mul]
  refine integral_mono_ae (j1.sub j2)
    ((hq.sub (integrable_const 1)).abs.const_mul _) ?_
  filter_upwards [ae_mem_vol hK] with y hy
  obtain ⟨h0, h1⟩ := h01 y hy
  have h2 : |f y - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  calc _ = (f y - 1 / 2) * (q t x y - 1) := by ring
    _ ≤ |f y - 1 / 2| * |q t x y - 1| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

/-- **Contraction by the common stationary component.** -/
theorem tv_add_le (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t s c : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hc : ∀ x ∈ K, ∀ y ∈ K, c ≤ q s x y) {x : V} (hx : x ∈ K) :
    tv K q (t + s) x ≤ (1 - c) * tv K q t x := by
  have := isProbabilityMeasure_vol hK hi
  have hqc := h.continuousOn_section ht hx
  have hq := integrable_of_continuousOn hK hi hqc
  have hsc : ContinuousOn (fun a : V × V => q s a.1 a.2) (K ×ˢ K) :=
    continuousOn_kernel h hs
  have hPsi : ContinuousOn (fun a : V × V => |q t x a.2 - 1| * (q s a.2 a.1 - c)) (K ×ˢ K) := by
    refine ((hqc.comp continuousOn_snd fun a (ha : a ∈ K ×ˢ K) => ha.2).sub continuousOn_const).abs.mul
      ((hsc.comp (f := fun a : V × V => (a.2, a.1)) (by fun_prop)
        fun a (ha : a ∈ K ×ˢ K) => ⟨ha.2, ha.1⟩).sub
        continuousOn_const)
  have hint := integrable_prod_of_continuousOn hK hi hPsi
  have hpt : ∀ y ∈ K, |q (t + s) x y - 1| ≤
      ∫ w, |q t x w - 1| * (q s w y - c) ∂vol K := fun y hy => by
    have hsy : ContinuousOn (fun w => q s w y) K :=
      hsc.comp (f := fun w => (w, y)) (by fun_prop) fun w hw => ⟨hw, hy⟩
    have i1 := integrable_of_continuousOn hK hi hsy
    have i2 : Integrable (fun w => q t x w * q s w y) (vol K) :=
      integrable_of_continuousOn hK hi (hqc.mul hsy)
    have m1 : ∫ w, q s w y ∂vol K = 1 := by
      rw [← hp.mass s hs y hy]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_vol hK] with w hw using hp.symm s hs w hw y hy
    have e : q (t + s) x y - 1 = ∫ w, (q t x w - 1) * (q s w y - c) ∂vol K := by
      calc _ = ∫ w, (q t x w * q s w y - q s w y - (c * q t x w - c)) ∂vol K := by
            have j1 : Integrable (fun w => q t x w * q s w y - q s w y) (vol K) := i2.sub i1
            have j2 : Integrable (fun w => c * q t x w - c) (vol K) :=
              (hq.const_mul c).sub (integrable_const c)
            rw [integral_sub j1 j2,
              integral_sub i2 i1, integral_sub (hq.const_mul c) (integrable_const c),
              integral_const_mul, hp.mass t ht x hx, m1, hp.comp t ht s hs x hx y hy,
              integral_const]
            simp
        _ = _ := integral_congr_ae (.of_forall fun w => by ring)
    rw [e]
    refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae ?_)
    filter_upwards [ae_mem_vol hK] with w hw
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hc w hw y hy))]
  have key : ∫ y, |q (t + s) x y - 1| ∂vol K ≤ (1 - c) * ∫ w, |q t x w - 1| ∂vol K := by
    calc _ ≤ ∫ y, ∫ w, |q t x w - 1| * (q s w y - c) ∂vol K ∂vol K := by
          refine integral_mono_ae ((integrable_of_continuousOn hK hi
            (h.continuousOn_section (by positivity) hx)).sub (integrable_const 1)).abs
            hint.integral_prod_left ?_
          filter_upwards [ae_mem_vol hK] with y hy using hpt y hy
      _ = ∫ w, ∫ y, |q t x w - 1| * (q s w y - c) ∂vol K ∂vol K := integral_integral_swap hint
      _ = ∫ w, (1 - c) * |q t x w - 1| ∂vol K := by
          refine integral_congr_ae ?_
          filter_upwards [ae_mem_vol hK] with w hw
          rw [integral_const_mul, integral_sub (integrable_of_continuousOn hK hi
            (h.continuousOn_section hs hw)) (integrable_const c), hp.mass s hs w hw, integral_const]
          simp [mul_comm]
      _ = _ := integral_const_mul _ _
  rw [tv, tv]
  linarith

/-- For every positive time the kernel is bounded below by a positive constant. -/
theorem exists_lower (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {s : ℝ} (hs : 0 < s) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ K, ∀ y ∈ K, c ≤ q s x y := by
  have := isProbabilityMeasure_vol hK hi
  have hne : K.Nonempty := hi.mono interior_subset
  have hsc : ContinuousOn (fun a : V × V => q s a.1 a.2) (K ×ˢ K) :=
    continuousOn_kernel h hs
  obtain ⟨a, ha, hm⟩ := (hK.prod hK).exists_isMinOn (hne.prod hne) hsc
  exact ⟨min (q s a.1 a.2) 1, lt_min (hp.pos s hs _ ha.1 _ ha.2) one_pos, min_le_right _ _,
    fun x hx y hy => (min_le_left _ _).trans (hm (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩))⟩

theorem worstTV_add_le (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) {t s c : ℝ} (ht : 0 < t) (hs : 0 < s) (hc1 : c ≤ 1)
    (hc : ∀ x ∈ K, ∀ y ∈ K, c ≤ q s x y) :
    worstTV K q (t + s) ≤ (1 - c) * worstTV K q t :=
  worstTV_le hi fun _ hx => (tv_add_le hK hi h hp ht hs hc hx).trans
    (mul_le_mul_of_nonneg_left (tv_le_worstTV hK hi h hp ht hx) (sub_nonneg.2 hc1))

/-- If the distance vanishes at time `t + t`, it vanishes at time `t`. This replaces the
injectivity of the semigroup: `∫ (q_t(x, ·) - 1)² = q_{2t}(x, x) - 1`. -/
theorem worstTV_eq_zero_of_add (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t)
    (h0 : worstTV K q (t + t) = 0) : worstTV K q t = 0 := by
  have := isProbabilityMeasure_vol hK hi
  have ht2 : 0 < t + t := by positivity
  refine (worstTV_le hi fun x hx => ?_).antisymm (worstTV_nonneg t)
  have hq2 := h.continuousOn_section ht2 hx
  have h1 : tv K q (t + t) x = 0 :=
    ((tv_le_worstTV hK hi h hp ht2 hx).trans_eq h0).antisymm (tv_nonneg _ _)
  have h2 : ∫ y, |q (t + t) x y - 1| ∂vol K = 0 := by
    rw [tv] at h1; linarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (integrable_of_continuousOn hK hi (hq2.sub continuousOn_const).abs)).1 h2
  have h4 : q (t + t) x x = 1 := eqOn_of_ae_eq_vol hK hc hi hq2 (continuousOn_const (c := (1 : ℝ)))
    (h3.mono fun y hy => sub_eq_zero.1 (abs_eq_zero.1 hy)) hx
  have hqc := h.continuousOn_section ht hx
  have hq := integrable_of_continuousOn hK hi hqc
  have hqq : Integrable (fun y => q t x y ^ 2) (vol K) :=
    integrable_of_continuousOn hK hi (hqc.pow 2)
  have h5 : ∫ y, q t x y ^ 2 ∂vol K = 1 := by
    rw [← h4, ← hp.comp t ht t ht x hx x hx]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with y hy
    rw [hp.symm t ht y hy x hx, sq]
  have h6 : ∫ y, (q t x y - 1) ^ 2 ∂vol K = 0 := by
    calc _ = ∫ y, (q t x y ^ 2 - (2 * q t x y - 1)) ∂vol K :=
          integral_congr_ae (.of_forall fun y => by ring)
      _ = 0 := by
          have j : Integrable (fun y => 2 * q t x y - 1) (vol K) :=
            (hq.const_mul 2).sub (integrable_const 1)
          rw [integral_sub hqq j,
            integral_sub (hq.const_mul 2) (integrable_const 1), integral_const_mul,
            hp.mass t ht x hx, h5, integral_const]
          simp; norm_num
  have h7 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_of_continuousOn hK hi ((hqc.sub continuousOn_const).pow 2))).1 h6
  have h8 : ∫ y, |q t x y - 1| ∂vol K = 0 := by
    rw [← integral_zero V ℝ (μ := vol K)]
    refine integral_congr_ae (h7.mono fun y hy => ?_)
    exact abs_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.1 hy)
  rw [tv, h8, mul_zero]

/-- A bump at `x₀` with small integral. -/
theorem exists_bump [Nontrivial V] (hK : IsCompact K) (hi : (interior K).Nonempty) (x₀ : V)
    {η : ℝ} (hη : 0 < η) : ∃ f : V → ℝ, Continuous f ∧ (∀ x, f x ∈ Icc 0 1) ∧ f x₀ = 1 ∧
      ∫ x, f x ∂vol K < η := by
  have := isProbabilityMeasure_vol hK hi
  let f : ℕ → V → ℝ := fun n x => max 0 (1 - n * dist x x₀)
  have hf : ∀ n, Continuous (f n) := fun n => by fun_prop
  have h01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1 := fun n x =>
    ⟨le_max_left _ _, max_le zero_le_one (by
      have : 0 ≤ (n : ℝ) * dist x x₀ := by positivity
      linarith)⟩
  have hnull : vol K {x₀} = 0 := by
    have h1 : (volume : Measure V) {x₀} = 0 := measure_singleton x₀
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous h1
  have hlim : Tendsto (fun n => ∫ x, f n x ∂vol K) atTop (𝓝 (∫ _x, (0 : ℝ) ∂vol K)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hf n).aestronglyMeasurable) (integrable_const 1)
      (fun n => .of_forall fun x => by
        rw [Real.norm_of_nonneg (h01 n x).1]; exact (h01 n x).2) ?_
    have hne : ∀ᵐ x ∂vol K, x ≠ x₀ := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hne] with x hx
    have hd : 0 < dist x x₀ := dist_pos.2 hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist x x₀)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_lt_iff₀ hd] at hN
    have : (N : ℝ) * dist x x₀ ≤ n * dist x x₀ := by gcongr
    exact (max_eq_left (by linarith)).symm
  rw [integral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hη).exists
  exact ⟨f n, hf n, h01 n, by simp [f], hn⟩

/-- At small times the worst distance is close to one. Only the initial condition of the heat
kernel is used. -/
theorem tendsto_worstTV_zero [Nontrivial V] (hK : IsCompact K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) :
    Tendsto (worstTV K q) (𝓝[>] 0) (𝓝 1) := by
  have := isProbabilityMeasure_vol hK hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / 4 with hηd
  have hη : 0 < η := by positivity
  obtain ⟨x₀, hx₀⟩ := hi
  have hi : (interior K).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨f, hf, h01, hf1, hfi⟩ := exists_bump hK hi x₀ hη
  set A : Set V := interior K ∩ {x | 1 - η < f x} with hA
  have hAo : IsOpen A := isOpen_interior.inter (isOpen_lt continuous_const hf)
  have hAK : A ⊆ K := inter_subset_left.trans interior_subset
  have hApos : 0 < (vol K).real A := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    rw [vol, ProbabilityTheory.cond_apply hK.measurableSet, inter_eq_right.2 hAK]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hK.measure_lt_top.ne)
      (hAo.measure_pos volume ⟨x₀, hx₀, by simp [hf1, hη]⟩).ne'
  have hlt := (h.initial f hf.continuousOn).eventually_lt_const
    (show 0 < η ^ 2 * (vol K).real A by positivity)
  filter_upwards [hlt, self_mem_nhdsWithin] with t h1 ht
  have ht : 0 < t := ht
  have hw1 : worstTV K q t ≤ 1 := worstTV_le hi fun x hx => tv_le_one hK hi h hp ht hx
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  by_contra! hcon
  -- otherwise `S_t f ≤ 1 - 2 η` on `K`, far from `f` on `A`
  have h2 : ∀ x ∈ A, η ^ 2 ≤ (heatOp K q t f x - f x) ^ 2 := fun x hx => by
    have e1 := heatOp_sub_le_tv hK hi h hp hf.continuousOn (fun x _ => h01 x) ht (hAK hx)
    have e2 := tv_le_worstTV hK hi h hp ht (hAK hx)
    have e3 : 1 - η < f x := hx.2
    nlinarith
  have hcont : ContinuousOn (fun x => (heatOp K q t f x - f x) ^ 2) K :=
    (((h.continuousOn_heatOp hK hi hf.continuousOn).comp (f := fun x => (t, x)) (by fun_prop)
      fun x hx => ⟨ht, hx⟩).sub hf.continuousOn).pow 2
  have hI := integrable_of_continuousOn hK hi hcont
  have h3 : η ^ 2 * (vol K).real A ≤ ∫ x, (heatOp K q t f x - f x) ^ 2 ∂vol K := by
    calc _ = ∫ _x in A, η ^ 2 ∂vol K := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in A, (heatOp K q t f x - f x) ^ 2 ∂vol K :=
          setIntegral_mono_on (integrable_const _).integrableOn hI.integrableOn hAo.measurableSet h2
      _ ≤ _ := setIntegral_le_integral hI (.of_forall fun _ => sq_nonneg _)
  linarith

theorem worstTV_pos [Nontrivial V] (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : IsHeatKernel K C q) (hp : KernelProperties K q) {t : ℝ}
    (ht : 0 < t) : 0 < worstTV K q t := by
  refine (worstTV_nonneg t).lt_of_ne' fun h0 => ?_
  have h1 : ∀ n : ℕ, worstTV K q (t / 2 ^ n) = 0 := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      refine worstTV_eq_zero_of_add hK hc hi h hp (by positivity) ?_
      rw [← ih]
      congr 1
      field_simp
      ring
  have h2 : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul t,
      .of_forall fun n => show 0 < t / 2 ^ n by positivity⟩
  have h3 := (tendsto_worstTV_zero hK hi h hp).comp h2
  simp only [Function.comp_def, h1] at h3
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h3)

/-- **The limiting profile decreases strictly from one to zero.** -/
theorem strictProfile [Nontrivial V] (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : IsHeatKernel K C q) (hp : KernelProperties K q) :
    StrictProfile K q := by
  have hanti : StrictAntiOn (worstTV K q) (Ioi 0) := fun t ht s _ hts => by
    have ht : 0 < t := ht
    obtain ⟨c, hc0, hc1, hcq⟩ := exists_lower hK hi h hp (sub_pos.2 hts)
    have h1 := worstTV_add_le hK hi h hp ht (sub_pos.2 hts) hc1 hcq
    rw [add_sub_cancel] at h1
    nlinarith [worstTV_pos hK hc hi h hp ht]
  refine ⟨hanti, tendsto_worstTV_zero hK hi h hp, ?_⟩
  obtain ⟨c, hc0, hc1, hcq⟩ := exists_lower hK hi h hp one_pos
  have h1 : ∀ n : ℕ, worstTV K q (1 + n) ≤ (1 - c) ^ n := fun n => by
    induction n with
    | zero => simpa using worstTV_le hi fun x hx => tv_le_one hK hi h hp one_pos hx
    | succ n ih =>
      have h2 := worstTV_add_le hK hi h hp (show (0 : ℝ) < 1 + n by positivity) one_pos hc1 hcq
      rw [Nat.cast_succ, ← add_assoc, pow_succ']
      exact h2.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hc1))
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hc1) (sub_lt_self 1 hc0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const hε).exists
  filter_upwards [eventually_gt_atTop (1 + n : ℝ)] with t ht
  have hn0 : (0 : ℝ) < 1 + n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (worstTV_nonneg t)]
  exact (hanti hn0 (hn0.trans ht) ht).trans_le ((h1 n).trans hn.le)

end Limit

/-! ### Decreasing functions with limits one and zero -/

section Real

variable {d : ℝ → ℝ}

/-- A continuous strictly decreasing profile takes every value in `(0, 1)`. -/
theorem exists_eq (hd : ContinuousOn d (Ioi 0)) (h0 : Tendsto d (𝓝[>] 0) (𝓝 1))
    (h1 : Tendsto d atTop (𝓝 0)) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : ∃ t > 0, d t = ε := by
  obtain ⟨a, ha, ha0⟩ := ((h0.eventually_const_lt hε.2).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hb0⟩ := ((h1.eventually_lt_const hε.1).and (eventually_gt_atTop 0)).exists
  obtain ⟨t, ht, h⟩ := isPreconnected_Ioi.intermediate_value hb0 ha0 hd ⟨hb.le, ha.le⟩
  exact ⟨t, ht, h⟩

/-- For a strictly decreasing profile the first time below `ε` is the solution of `d t = ε`. -/
theorem sInf_eq (hs : StrictAntiOn d (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    sInf {s | 0 < s ∧ d s ≤ d t} = t := by
  have : {s | 0 < s ∧ d s ≤ d t} = Ici t := by
    ext s
    refine ⟨fun h => (hs.le_iff_ge h.1 ht).1 h.2, fun h => ?_⟩
    have hs0 : 0 < s := ht.trans_le h
    exact ⟨hs0, (hs.le_iff_ge hs0 ht).2 h⟩
  rw [this, csInf_Ici]

/-- **Pólya's argument.** Decreasing functions with values in `[0, 1]` that converge pointwise to a
continuous profile decreasing from one to zero converge uniformly on `(0, ∞)`. -/
theorem uniform_of_pointwise (hd : ContinuousOn d (Ioi 0)) (hs : StrictAntiOn d (Ioi 0))
    (h0 : Tendsto d (𝓝[>] 0) (𝓝 1)) (h1 : Tendsto d atTop (𝓝 0)) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, AntitoneOn (f k) (Ioi 0)) (hf01 : ∀ k t, f k t ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ t > 0, Tendsto (fun k => f k t) atTop (𝓝 (d t))) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t > 0, |f k t - d t| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 < 4 / ε).trans hN
  have hNe : 1 / (N : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hε] at hN; linarith
  have hτ : ∀ i : ℕ, ∃ t, 0 < i → i < N → 0 < t ∧ d t = i / N := fun i => by
    by_cases hi : 0 < i ∧ i < N
    · obtain ⟨t, ht, h⟩ := exists_eq hd h0 h1 (ε := i / N)
        ⟨by have := Nat.cast_pos (α := ℝ).2 hi.1; positivity,
          (div_lt_one hN0).2 (Nat.cast_lt.2 hi.2)⟩
      exact ⟨t, fun _ _ => ⟨ht, h⟩⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hi⟩
  choose τ hτ using hτ
  have hev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range N, 0 < i → |f k (τ i) - i / N| < ε / 4 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hi0 : 0 < i
    · obtain ⟨h2, h3⟩ := hτ i hi0 (Finset.mem_range.1 hi)
      have := Metric.tendsto_nhds.1 (hlim _ h2) (ε / 4) (by positivity)
      simp only [Real.dist_eq, h3] at this
      exact this.mono fun k hk _ => hk
    · exact .of_forall fun k h => absurd h hi0
  -- the limit itself has values in `[0, 1]`
  have hd01 : ∀ t > 0, d t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨ge_of_tendsto' (hlim t ht) fun k => (hf01 k t).1,
      le_of_tendsto' (hlim t ht) fun k => (hf01 k t).2⟩
  have hd1 : ∀ t > 0, d t < 1 := fun t ht =>
    (hs (half_pos ht) ht (half_lt_self ht)).trans_le (hd01 _ (half_pos ht)).2
  filter_upwards [hev] with k hk t ht
  set v := d t with hv
  have hv0 := (hd01 t ht).1
  set i := ⌊v * N⌋₊ with hi
  have e1 : (i : ℝ) / N ≤ v := by
    rw [div_le_iff₀ hN0]; exact Nat.floor_le (by positivity)
  have e2 : v < ((i + 1 : ℕ) : ℝ) / N := by
    rw [lt_div_iff₀ hN0]; push_cast; exact Nat.lt_floor_add_one _
  have e3 : ((i + 1 : ℕ) : ℝ) / N = i / N + 1 / N := by push_cast; ring
  have hiN : i < N := by
    have h2 : (i : ℝ) / N < 1 := e1.trans_lt (hd1 t ht)
    rw [div_lt_one hN0] at h2
    exact_mod_cast h2
  rw [abs_lt]
  constructor
  · rcases Nat.eq_zero_or_pos i with h2 | h2
    · rw [h2] at e2 e3
      have := (hf01 k t).1
      simp only [Nat.cast_zero, zero_div, zero_add] at e2 e3
      rw [e3] at e2
      linarith
    · obtain ⟨h3, h4⟩ := hτ i h2 hiN
      have h5 : t ≤ τ i := (hs.le_iff_ge h3 ht).1 (h4.trans_le e1)
      have h6 := hf k ht h3 h5
      have h7 := (abs_lt.1 (hk i (Finset.mem_range.2 hiN) h2)).1
      linarith
  · rcases Nat.lt_or_ge (i + 1) N with h2 | h2
    · obtain ⟨h3, h4⟩ := hτ (i + 1) i.succ_pos h2
      have h5 : τ (i + 1) ≤ t := (hs.le_iff_ge ht h3).1 (e2.le.trans_eq h4.symm)
      have h6 := hf k h3 ht h5
      have h7 := (abs_lt.1 (hk (i + 1) (Finset.mem_range.2 h2) i.succ_pos)).2
      linarith
    · have h3 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / N := by
        rw [le_div_iff₀ hN0, one_mul]; exact_mod_cast h2
      have := (hf01 k t).2
      linarith

/-- On a compact interval of positive times a strictly decreasing profile drops by a definite
amount when the time is multiplied by a constant larger than one. -/
theorem exists_drop (hd : ContinuousOn d (Ioi 0)) (hs : StrictAntiOn d (Ioi 0)) {a b r : ℝ}
    (ha : 0 < a) (hr : 1 < r) : ∃ m > 0, ∀ t ∈ Icc a b, d (r * t) + m ≤ d t := by
  have hr0 : 0 < r := one_pos.trans hr
  rcases (Icc a b).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  have hc : ContinuousOn (fun t => d t - d (r * t)) (Icc a b) :=
    (hd.mono fun t (ht : t ∈ Icc a b) => ha.trans_le ht.1).sub
      (hd.comp (f := fun t => r * t) (by fun_prop) fun t (ht : t ∈ Icc a b) =>
        mul_pos hr0 (ha.trans_le ht.1))
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn hne hc
  have ht0 : 0 < t := ha.trans_le ht.1
  refine ⟨d t - d (r * t), sub_pos.2 (hs ht0 (mul_pos hr0 ht0) (by nlinarith)), fun s hs => ?_⟩
  have := hm hs
  simp only [mem_ofPred_eq] at this
  linarith

end Real

/-! ### The discrete distances -/

section Discrete

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D)

theorem sum_P_col (k : ℕ) (w : F.State k) : ∑ u, F.P k u w = 1 := by
  rw [← D.sum_P w]
  exact Finset.sum_congr rfl fun u _ => D.P_comm u w

theorem pow_nonneg' (k m : ℕ) (z w : F.State k) : 0 ≤ (F.P k ^ m) z w := by
  induction m generalizing w with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (D.P_nonneg u w)

theorem sum_pow (k m : ℕ) (z : F.State k) : ∑ w, (F.P k ^ m) z w = 1 := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm, ← ih]
    exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, D.sum_P, mul_one]

theorem tv_succ_le (k m : ℕ) (z : F.State k) : F.tv k (m + 1) z ≤ F.tv k m z := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h : ∀ w, (F.P k ^ (m + 1)) z w - (F.card k : ℝ)⁻¹ =
      ∑ u, ((F.P k ^ m) z u - (F.card k : ℝ)⁻¹) * F.P k u w := fun w => by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_P_col, mul_one, pow_succ,
      Matrix.mul_apply]
  calc _ ≤ ∑ w, ∑ u, |(F.P k ^ m) z u - (F.card k : ℝ)⁻¹| * F.P k u w := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [h w]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
        rw [abs_mul, abs_of_nonneg (D.P_nonneg u w)]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, D.sum_P, mul_one]

theorem tv_le_worstTV' (k m : ℕ) (z : F.State k) : F.tv k m z ≤ F.worstTV k m :=
  le_ciSup (finite_range _).bddAbove z

theorem worstTV_antitone (k : ℕ) : Antitone (F.worstTV k) :=
  antitone_nat_of_succ_le fun m => ciSup_le fun z =>
    (tv_succ_le F k m z).trans (tv_le_worstTV' F k m z)

theorem worstTV_mem_Icc (k m : ℕ) : F.worstTV k m ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Real.iSup_nonneg fun z => mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _), ciSup_le fun z => ?_⟩
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  have h : ∑ w, |(F.P k ^ m) z w - (F.card k : ℝ)⁻¹| ≤ 2 := by
    calc _ ≤ ∑ w, ((F.P k ^ m) z w + (F.card k : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 := pow_nonneg' F k m z w
          have h2 : (0 : ℝ) ≤ (F.card k : ℝ)⁻¹ := by positivity
          exact abs_le.2 ⟨by linarith, by linarith⟩
      _ = 2 := by
          rw [Finset.sum_add_distrib, sum_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change 1 + (F.card k : ℝ) * _ = 2
          rw [mul_inv_cancel₀ hM]; norm_num
  rw [FiberFamily.tv]
  linarith

theorem clock_mono (k : ℕ) : Monotone (F.clock k) := fun _ _ h =>
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- The distance as an average of the density. -/
theorem tv_eq (k m : ℕ) (z : F.State k) :
    F.tv k m z = 1 / 2 * ((F.card k : ℝ)⁻¹ * ∑ w, |F.density k m z w - 1|) := by
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  rw [FiberFamily.tv, Finset.mul_sum (a := (F.card k : ℝ)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [FiberFamily.density, ← abs_of_pos (inv_pos.2 hM), ← abs_mul, abs_of_pos (inv_pos.2 hM),
    mul_sub, inv_mul_cancel_left₀ hM.ne', mul_one]

/-- The mixing time lies in an interval determined by the values of the distance. -/
theorem mixTime_le {k m : ℕ} {ε : ℝ} (h : F.worstTV k m ≤ ε) : F.mixTime k ε ≤ m := Nat.sInf_le h

theorem lt_mixTime {k m m' : ℕ} {ε : ℝ} (h : ε < F.worstTV k m) (h' : F.worstTV k m' ≤ ε) :
    m < F.mixTime k ε := by
  by_contra! hle
  exact absurd ((worstTV_antitone F k hle).trans
    (Nat.sInf_mem (s := {m | F.worstTV k m ≤ ε}) ⟨m', h'⟩)) (not_le.2 h)

end Discrete

/-! ### Convergence -/

section Convergence

open Body Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem abs_average_sub_le {k : ℕ} {a b : F.State k → ℝ} {η : ℝ} (h : ∀ z, |a z - b z| ≤ η) :
    |(F.card k : ℝ)⁻¹ * ∑ z, a z - (F.card k : ℝ)⁻¹ * ∑ z, b z| ≤ η := by
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hM),
    inv_mul_le_iff₀ hM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => h z).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, FiberFamily.card]

/-- The counting measures converge on functions that are continuous on the body only. -/
theorem tendsto_average (hμ : MeasureLimit S) {g : S.V → ℝ} (hg : ContinuousOn g S.body) :
    Tendsto (fun k => (F.card k : ℝ)⁻¹ * ∑ z, g (S.pos k z)) atTop
      (𝓝 (∫ x, g x ∂vol S.body)) := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq S.isCompact_body.isClosed
    ⟨fun x : S.body => g x, continuousOn_iff_continuous_domRestrict.1 hg⟩
  have e : ∀ x ∈ S.body, G x = g x := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  have h := hμ G G.continuous
  have e1 : ∫ x, G x ∂vol S.body = ∫ x, g x ∂vol S.body :=
    integral_congr_ae ((ae_mem_vol S.isCompact_body).mono e)
  rw [e1] at h
  refine h.congr fun k => ?_
  congr 1
  exact Finset.sum_congr rfl fun z _ => e _ (S.pos_mem_body k z)

/-- The convergence is uniform over a compact family of integrands, by a finite net. -/
theorem average_uniform (hμ : MeasureLimit S) (hi : (interior S.body).Nonempty)
    {Φ : S.V × S.V → ℝ} (hΦ : ContinuousOn Φ (S.body ×ˢ S.body)) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S.body,
      |(F.card k : ℝ)⁻¹ * ∑ z, Φ (x, S.pos k z) - ∫ y, Φ (x, y) ∂vol S.body| < ε := by
  intro ε hε
  have hK := S.isCompact_body
  have := isProbabilityMeasure_vol hK hi
  have hsec : ∀ x ∈ S.body, ContinuousOn (fun y => Φ (x, y)) S.body := fun x hx =>
    hΦ.comp (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hK).uniformContinuousOn_of_continuous hΦ) (ε / 3) (by positivity)
  obtain ⟨T, hTK, hT, hcov⟩ := hK.finite_cover_balls hρ
  have hev : ∀ᶠ k in atTop, ∀ x ∈ T,
      |(F.card k : ℝ)⁻¹ * ∑ z, Φ (x, S.pos k z) - ∫ y, Φ (x, y) ∂vol S.body| < ε / 3 :=
    (Filter.eventually_all_finite hT).2 fun x hx => by
      have := Metric.tendsto_nhds.1 (tendsto_average hμ (hsec x (hTK hx))) (ε / 3) (by positivity)
      simpa only [Real.dist_eq] using this
  filter_upwards [hev] with k hk x hx
  obtain ⟨x', hx', hd⟩ := mem_iUnion₂.1 (hcov hx)
  have hclose : ∀ y ∈ S.body, |Φ (x, y) - Φ (x', y)| ≤ ε / 3 := fun y hy => by
    have := hu (x, y) ⟨hx, hy⟩ (x', y) ⟨hTK hx', hy⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd)
    rw [Real.dist_eq] at this
    exact this.le
  have h1 := abs_average_sub_le (a := fun z => Φ (x, S.pos k z)) (b := fun z => Φ (x', S.pos k z))
    fun z => hclose _ (S.pos_mem_body k z)
  have h2 : |∫ y, Φ (x, y) ∂vol S.body - ∫ y, Φ (x', y) ∂vol S.body| ≤ ε / 3 := by
    rw [← integral_sub (integrable_of_continuousOn hK hi (hsec x hx))
      (integrable_of_continuousOn hK hi (hsec x' (hTK hx')))]
    have := norm_integral_le_of_norm_le_const (μ := vol S.body)
      (f := fun y => Φ (x, y) - Φ (x', y)) (C := ε / 3)
      ((ae_mem_vol hK).mono fun y hy => hclose y hy)
    simpa using this
  have h3 := hk x' hx'
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith

/-- Convergence of the worst distances at a fixed time. -/
theorem tendsto_worstTV (hμ : MeasureLimit S) (hi : (interior S.body).Nonempty)
    (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q) (hk : KernelLimit S q)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => F.worstTV k (F.clock k t)) atTop (𝓝 (Body.worstTV S.body q t)) := by
  have hK := S.isCompact_body
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hav := average_uniform hμ hi
    ((continuousOn_kernel h ht).sub (continuousOn_const (c := (1 : ℝ)))).abs (ε / 4) (by positivity)
  obtain ⟨x₀, hx₀, hmax⟩ := exists_tv_eq hK hi h hp ht
  have hcont : ContinuousOn (fun x => Body.tv S.body q t x) S.body :=
    (continuousOn_tv hK hi h).comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousOn_iff.1 hcont x₀ hx₀ (ε / 4) (by positivity)
  filter_upwards [hk t ht (ε / 4) (by positivity), hav,
    Compact.eventually_exists_pos_near S hρ] with k h1 h2 h3
  have key : ∀ z, |F.tv k (F.clock k t) z - Body.tv S.body q t (S.pos k z)| ≤ ε / 4 := fun z => by
    have e1 := abs_average_sub_le (a := fun w => |F.density k (F.clock k t) z w - 1|)
      (b := fun w => |q t (S.pos k z) (S.pos k w) - 1|) (η := ε / 4) fun w =>
        (abs_abs_sub_abs_le_abs_sub _ _).trans (by
          rw [sub_sub_sub_cancel_right]; exact (h1 t le_rfl z w).le)
    have e2 := h2 _ (S.pos_mem_body k z)
    simp only [Pi.sub_apply] at e2
    rw [tv_eq, Body.tv]
    rw [abs_le] at e1 ⊢
    rw [abs_lt] at e2
    constructor <;> linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨z, hz⟩ := h3 x₀ hx₀
    have e1 := hnear _ (S.pos_mem_body k z) hz
    rw [Real.dist_eq, hmax] at e1
    have e2 := tv_le_worstTV' F k (F.clock k t) z
    linarith [(abs_lt.1 e1).1, (abs_le.1 (key z)).1]
  · have : F.worstTV k (F.clock k t) ≤ Body.worstTV S.body q t + ε / 4 := ciSup_le fun z => by
      linarith [(abs_le.1 (key z)).2, tv_le_worstTV hK hi h hp ht (S.pos_mem_body k z)]
    linarith

/-- Uniform convergence of the worst distances over all positive times. -/
theorem profileLimit_of (hμ : MeasureLimit S) (hi : (interior S.body).Nonempty)
    (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hs : StrictProfile S.body q) (hk : KernelLimit S q) : ProfileLimit S q :=
  uniform_of_pointwise (continuousOn_worstTV S.isCompact_body hi h) hs.1 hs.2.1 hs.2.2
    (f := fun k t => F.worstTV k (F.clock k t))
    (fun k _ _ _ _ hst => worstTV_antitone F k (clock_mono F k hst))
    (fun k _ => worstTV_mem_Icc F k _) fun _ ht => tendsto_worstTV hμ hi h hp hk ht

/-- The mixing time of the limit is the solution of `d t = ε`. -/
theorem mixTime_spec {K : Set S.V} (hd : ContinuousOn (Body.worstTV K q) (Ioi 0))
    (hs : StrictProfile K q) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 < Body.mixTime K q ε ∧ Body.worstTV K q (Body.mixTime K q ε) = ε := by
  obtain ⟨t, ht, rfl⟩ := exists_eq hd hs.2.1 hs.2.2 hε
  have : Body.mixTime K q (Body.worstTV K q t) = t := sInf_eq hs.1 ht
  rw [this]
  exact ⟨ht, rfl⟩

/-- **Inversion on compact accuracy intervals.** -/
theorem fixedPrecision_of (hd : ContinuousOn (Body.worstTV S.body q) (Ioi 0))
    (hs : StrictProfile S.body q) (hl : ProfileLimit S q) : FixedPrecision S q := by
  intro δ ε₀ hδ hδε hε₀ η hη
  set d := Body.worstTV S.body q with hdd
  set τ := Body.mixTime S.body q with hτ
  have hspec : ∀ {ε}, δ ≤ ε → ε ≤ ε₀ → 0 < τ ε ∧ d (τ ε) = ε := fun h1 h2 =>
    mixTime_spec hd hs ⟨hδ.trans_le h1, h2.trans_lt hε₀⟩
  obtain ⟨ha, hda⟩ := hspec hδε le_rfl
  obtain ⟨hb, hdb⟩ := hspec le_rfl hδε
  set e := min η 1 / 2 with he
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by have := min_le_right η 1; rw [he]; linarith
  have heη : e < η := by
    have h1 := min_le_left η 1
    have h2 : 0 < min η 1 := by positivity
    rw [he]
    linarith
  have h1e : 0 < 1 - e := sub_pos.2 he1
  obtain ⟨m₁, hm₁, hdrop₁⟩ := exists_drop hd hs.1 (b := τ δ) ha (show 1 < 1 + e by linarith)
  obtain ⟨m₂, hm₂, hdrop₂⟩ := exists_drop hd hs.1 (a := (1 - e) * τ ε₀) (b := τ δ)
    (mul_pos h1e ha) (show 1 < (1 - e)⁻¹ from (one_lt_inv₀ h1e).2 (by linarith))
  filter_upwards [hl (min m₁ m₂) (lt_min hm₁ hm₂)] with k hk ε h1 h2
  obtain ⟨ht, hdt⟩ := hspec h1 h2
  have hle₁ : τ ε₀ ≤ τ ε := (hs.1.le_iff_ge ht ha).1 (by
    change d (τ ε) ≤ d (τ ε₀); rw [hdt, hda]; exact h2)
  have hle₂ : τ ε ≤ τ δ := (hs.1.le_iff_ge hb ht).1 (by
    change d (τ δ) ≤ d (τ ε); rw [hdt, hdb]; exact h1)
  have hL : (0 : ℝ) < (F.scale k : ℝ) ^ 2 := pow_pos (F.scale_cast_pos k) 2
  -- after time `(1 + e) τ` the discrete distance is below `ε`
  have u1 : F.worstTV k (F.clock k ((1 + e) * τ ε)) ≤ ε := by
    have e1 := (abs_lt.1 (hk ((1 + e) * τ ε) (by positivity))).2
    have e2 := hdrop₁ (τ ε) ⟨hle₁, hle₂⟩
    rw [hdt] at e2
    linarith [min_le_left m₁ m₂]
  -- at time `(1 - e) τ` it is above `ε`
  have u2 : ε < F.worstTV k (F.clock k ((1 - e) * τ ε)) := by
    have e1 := (abs_lt.1 (hk ((1 - e) * τ ε) (mul_pos h1e ht))).1
    have e2 := hdrop₂ ((1 - e) * τ ε) ⟨mul_le_mul_of_nonneg_left hle₁ h1e.le, by nlinarith⟩
    rw [inv_mul_cancel_left₀ h1e.ne', hdt] at e2
    linarith [min_le_right m₁ m₂]
  have v1 : (F.mixTime k ε : ℝ) ≤ (1 + e) * τ ε * (F.scale k : ℝ) ^ 2 :=
    (Nat.cast_le.2 (mixTime_le F u1)).trans (Nat.floor_le (by positivity))
  have v2 : (1 - e) * τ ε * (F.scale k : ℝ) ^ 2 < F.mixTime k ε := by
    have e1 : F.clock k ((1 - e) * τ ε) + 1 ≤ F.mixTime k ε := lt_mixTime F u2 u1
    have e2 : ((F.clock k ((1 - e) * τ ε) : ℕ) : ℝ) + 1 ≤ F.mixTime k ε := by exact_mod_cast e1
    exact (Nat.lt_floor_add_one _).trans_le e2
  have hX : 0 < (F.scale k : ℝ) ^ 2 * τ ε := mul_pos hL ht
  have w1 : (F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * τ ε) ≤ 1 + e := by
    rw [div_le_iff₀ hX]; linarith
  have w2 : 1 - e < (F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * τ ε) := by
    rw [lt_div_iff₀ hX]; linarith
  rw [abs_lt]
  constructor <;> linarith

end Convergence

/-! ### Results for scaling limits of fibers -/

section Main

open Body Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem nontrivial_V : Nontrivial S.V := Submodule.nontrivial_iff_ne_bot.2 S.V_ne_bot

theorem convex_body : Convex ℝ S.body := (Columns.convex_K S).linear_preimage S.V.subtype

variable {S}

/-- The limiting profile is strictly decreasing from one to zero. -/
theorem strictProfile_body (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q) :
    StrictProfile S.body q :=
  have := nontrivial_V S
  strictProfile S.isCompact_body (convex_body S) (Columns.interior_nonempty S) h hp

/-- **Convergence of the worst distance, uniformly over all positive times.** -/
theorem profileLimit (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hk : KernelLimit S q) : ProfileLimit S q :=
  profileLimit_of (Compact.measureLimit S) (Columns.interior_nonempty S) h hp
    (strictProfile_body h hp) hk

/-- **Relative convergence of the mixing times on compact accuracy intervals.** -/
theorem fixedPrecision (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hk : KernelLimit S q) : FixedPrecision S q :=
  fixedPrecision_of (continuousOn_worstTV S.isCompact_body (Columns.interior_nonempty S) h)
    (strictProfile_body h hp) (profileLimit h hp hk)

end Main

end ReflectedFiber.Profile
