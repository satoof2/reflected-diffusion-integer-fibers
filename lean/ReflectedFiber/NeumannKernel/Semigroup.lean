module

public import ReflectedFiber.Neumann
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Neumann heat kernel: order on `L²(K)` and the interfaces of the kernel construction

* `IsBody`: compact convex sets with interior points.
* `L2Semigroup`: a symmetric strongly continuous contraction semigroup on `L²(ν)` that preserves
  constants. Nothing about signs.
* `SymmetricMarkov`: moreover `0 ≤ f` implies `0 ≤ T t f`. This is weak positivity, almost
  everywhere, and does not give a strictly positive kernel.
* `Smoothing`: at positive times `T t f` is bounded by a multiple of the `L²` norm and has a
  representative continuous on all of `K`, boundary included.

The last three are hypotheses for the construction of the kernel, not results.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

/-- A compact convex set with interior points. -/
structure IsBody (K : Set V) : Prop where
  isCompact : IsCompact K
  convex : Convex ℝ K
  nonempty_interior : (interior K).Nonempty

theorem IsBody.isProbabilityMeasure (h : IsBody K) : IsProbabilityMeasure (Body.vol K) :=
  Body.isProbabilityMeasure_vol h.isCompact h.nonempty_interior

omit [FiniteDimensional ℝ V] in
theorem IsBody.measurableSet (h : IsBody K) : MeasurableSet K := h.isCompact.measurableSet

theorem IsBody.memLp (h : IsBody K) {f : V → ℝ} (hf : ContinuousOn f K) :
    MemLp f 2 (Body.vol K) :=
  Body.memLp_of_continuousOn h.isCompact h.nonempty_interior hf 2

theorem IsBody.ae_mem (h : IsBody K) : ∀ᵐ x ∂Body.vol K, x ∈ K := Body.ae_mem_vol h.isCompact

/-- An almost sure inequality of continuous functions holds everywhere on `K`. -/
theorem IsBody.le_of_ae_le (h : IsBody K) {f g : V → ℝ} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (hfg : ∀ᵐ x ∂Body.vol K, f x ≤ g x) {x : V} (hx : x ∈ K) :
    f x ≤ g x := by
  have h1 : (fun x => f x ⊓ g x) =ᵐ[Body.vol K] f := hfg.mono fun x hx => min_eq_left hx
  have h2 := Body.eqOn_of_ae_eq_vol h.isCompact h.convex h.nonempty_interior (hf.inf hg) hf h1 hx
  exact min_eq_left_iff.1 h2

/-! ### Order and inner products -/

theorem inner_nonneg_of_nonneg {f g : L2 K} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ ⟪f, g⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, (Lp.coeFn_nonneg g).2 hg] with x h1 h2
  exact mul_nonneg h2 h1

theorem inner_mono_right {f g h : L2 K} (hf : 0 ≤ f) (hgh : g ≤ h) : ⟪f, g⟫ ≤ ⟪f, h⟫ := by
  have := inner_nonneg_of_nonneg hf (sub_nonneg.2 hgh)
  rw [inner_sub_right] at this
  linarith

theorem inner_negPart_self (w : L2 K) : ⟪w⁻, w⟫ = -‖w⁻‖ ^ 2 := by
  have h : (w⁻ : L2 K) =ᵐ[Body.vol K] fun x => max (-(w x)) 0 := by
    rw [negPart_def]
    filter_upwards [Lp.coeFn_sup (-w) 0, Lp.coeFn_neg w,
      Lp.coeFn_zero ℝ 2 (ProbabilityTheory.cond volume K)] with x h1 h2 h3
    rw [h1, Pi.sup_apply, h2, h3]
    rfl
  rw [← real_inner_self_eq_norm_sq, inner_L2 h .rfl, inner_L2 h h, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change max (-(w x)) 0 * w x = -(max (-(w x)) 0 * max (-(w x)) 0)
  rcases le_total 0 (w x) with h0 | h0
  · simp [max_eq_right (neg_nonpos.2 h0)]
  · simp [max_eq_left (neg_nonneg.2 h0)]

/-- Order can be tested against nonnegative functions. -/
theorem le_of_test {u v : L2 K} (h : ∀ f : L2 K, 0 ≤ f → ⟪f, u⟫ ≤ ⟪f, v⟫) : u ≤ v := by
  have h1 := h (v - u)⁻ (negPart_nonneg _)
  have h2 := inner_negPart_self (v - u)
  rw [inner_sub_right] at h2
  have h3 : ‖(v - u)⁻‖ = 0 := by nlinarith [sq_nonneg ‖(v - u)⁻‖]
  exact sub_nonneg.1 (negPart_eq_zero.1 (norm_eq_zero.1 h3))

/-- The element of `L²(ν)` given by a function continuous on `K`. -/
noncomputable def IsBody.toL2 (h : IsBody K) {f : V → ℝ} (hf : ContinuousOn f K) : L2 K :=
  (h.memLp hf).toLp f

theorem IsBody.toL2_ae (h : IsBody K) {f : V → ℝ} (hf : ContinuousOn f K) :
    h.toL2 hf =ᵐ[Body.vol K] f := (h.memLp hf).coeFn_toLp

theorem continuous_abs_L2 : Continuous fun w : L2 K => |w| := by
  simp only [abs]
  exact continuous_id.sup continuous_neg

/-- Order can be tested against nonnegative continuous functions. -/
theorem IsBody.le_of_continuous_test (h : IsBody K) {u v : L2 K}
    (huv : ∀ (g : V → ℝ) (hg : Continuous g), (∀ x, 0 ≤ g x) →
      ⟪h.toL2 hg.continuousOn, u⟫ ≤ ⟪h.toL2 hg.continuousOn, v⟫) : u ≤ v := by
  refine le_of_test fun f hf => ?_
  have hc := continuous_abs_L2 (K := K)
  have hcl : IsClosed {w : L2 K | ⟪|w|, u⟫ ≤ ⟪|w|, v⟫} :=
    isClosed_le (hc.inner continuous_const) (hc.inner continuous_const)
  rw [← abs_of_nonneg hf]
  refine closure_minimal ?_ hcl (Lp.dense_hasCompactSupport_contDiff
    (E := V) (F := ℝ) (μ := ProbabilityTheory.cond volume K) (p := 2) (by norm_num) f)
  rintro w ⟨g, hw, -, hd⟩
  have hg := hd.continuous.abs
  have e : |w| = h.toL2 hg.continuousOn := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_abs w, hw, h.toL2_ae hg.continuousOn] with x h1 h2 h3
    rw [h1, h2, h3]
  change ⟪|w|, u⟫ ≤ ⟪|w|, v⟫
  rw [e]
  exact huv _ hg fun x => abs_nonneg _

/-! ### Constants -/

variable (K) in
/-- The constant function `1` in `L²(ν)`. -/
noncomputable abbrev unit : L2 K := incl K (one K)

theorem unit_ae : unit K =ᵐ[Body.vol K] fun _ => 1 :=
  (memLp_const (μ := ProbabilityTheory.cond volume K) (p := 2) (1 : ℝ)).coeFn_toLp

theorem smul_unit_ae (B : ℝ) : (B • unit K : L2 K) =ᵐ[Body.vol K] fun _ => B := by
  filter_upwards [Lp.coeFn_smul B (unit K), unit_ae (K := K)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]

theorem abs_le_smul_unit {f : L2 K} {B : ℝ} :
    |f| ≤ B • unit K ↔ ∀ᵐ x ∂Body.vol K, |f x| ≤ B := by
  rw [← Lp.coeFn_le]
  refine eventually_congr ?_
  filter_upwards [Lp.coeFn_abs f, smul_unit_ae (K := K) B] with x h1 h2
  rw [h1, h2]

theorem norm_sq_eq_integral (f : L2 K) {f' : V → ℝ} (h : f =ᵐ[Body.vol K] f') :
    ‖f‖ ^ 2 = ∫ x, f' x ^ 2 ∂Body.vol K := by
  rw [← real_inner_self_eq_norm_sq, inner_L2 h h]
  simp only [sq]

theorem norm_le_of_ae_le (h : IsBody K) {f : L2 K} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᵐ x ∂Body.vol K, |f x| ≤ B) : ‖f‖ ≤ B := by
  have := h.isProbabilityMeasure
  refine le_of_sq_le_sq ?_ hB
  rw [norm_sq_eq_integral f .rfl]
  calc ∫ x, f x ^ 2 ∂Body.vol K ≤ ∫ _, B ^ 2 ∂Body.vol K := by
        refine integral_mono_ae (Lp.memLp f).integrable_sq (integrable_const _) ?_
        filter_upwards [hf] with x hx
        exact sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    _ = B ^ 2 := by simp

/-! ### Interfaces -/

/-- A symmetric strongly continuous contraction semigroup on `L²(ν)` preserving constants. -/
structure L2Semigroup (T : ℝ → L2 K →L[ℝ] L2 K) : Prop where
  zero : T 0 = 1
  add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f)
  symm : ∀ {t : ℝ}, 0 ≤ t → ∀ f g, ⟪T t f, g⟫ = ⟪f, T t g⟫
  norm_le : ∀ {t : ℝ}, 0 ≤ t → ∀ f, ‖T t f‖ ≤ ‖f‖
  continuousOn : ∀ f, ContinuousOn (fun t => T t f) (Ici 0)
  unit : ∀ {t : ℝ}, 0 ≤ t → T t (unit K) = unit K

/-- Weak positivity: the semigroup preserves almost everywhere nonnegative functions. -/
structure SymmetricMarkov (T : ℝ → L2 K →L[ℝ] L2 K) : Prop extends L2Semigroup T where
  nonneg : ∀ {t : ℝ}, 0 ≤ t → ∀ {f}, 0 ≤ f → 0 ≤ T t f

/-- Regularity at positive times, up to the boundary. -/
structure Smoothing (T : ℝ → L2 K →L[ℝ] L2 K) : Prop where
  bound : ∀ t, 0 < t → ∃ C, ∀ f, ∀ᵐ x ∂Body.vol K, |T t f x| ≤ C * ‖f‖
  rep : ∀ t, 0 < t → ∀ f, ∃ g : V → ℝ, ContinuousOn g K ∧ T t f =ᵐ[Body.vol K] g

variable {T : ℝ → L2 K →L[ℝ] L2 K}

/-- The orbit map is jointly continuous. -/
theorem L2Semigroup.continuousOn_uncurry (hT : L2Semigroup T) :
    ContinuousOn (fun p : ℝ × L2 K => T p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t, f⟩ ⟨ht, -⟩
  have h1 : Tendsto (fun p : ℝ × L2 K => T p.1 f) (𝓝[Ici 0 ×ˢ univ] (t, f)) (𝓝 (T t f)) :=
    (hT.continuousOn f t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun p hp => hp.1⟩)
  have h2 : Tendsto (fun p : ℝ × L2 K => p.2 - f) (𝓝[Ici 0 ×ˢ univ] (t, f)) (𝓝 0) := by
    have : Continuous fun p : ℝ × L2 K => p.2 - f := by fun_prop
    simpa using (this.tendsto (t, f)).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun p : ℝ × L2 K => T p.1 (p.2 - f)) (𝓝[Ici 0 ×ˢ univ] (t, f)) (𝓝 0) :=
    squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun p hp => hT.norm_le hp.1 _)
      (by simpa using h2.norm)
  have h4 := h3.add h1
  rw [zero_add] at h4
  exact h4.congr fun p => by rw [map_sub, sub_add_cancel]

namespace SymmetricMarkov

theorem mono (hT : SymmetricMarkov T) {t : ℝ} (ht : 0 ≤ t) {f g : L2 K} (h : f ≤ g) :
    T t f ≤ T t g := by
  have := hT.nonneg ht (sub_nonneg.2 h)
  rw [map_sub] at this
  exact sub_nonneg.1 this

theorem abs_le (hT : SymmetricMarkov T) {t : ℝ} (ht : 0 ≤ t) {f g : L2 K} (h : |f| ≤ g) :
    |T t f| ≤ T t g := by
  refine abs_le'.2 ⟨hT.mono ht ((le_abs_self f).trans h), ?_⟩
  rw [← map_neg]
  exact hT.mono ht ((neg_le_abs f).trans h)

/-- Contraction in the supremum norm. -/
theorem abs_le_smul_unit (hT : SymmetricMarkov T) {t : ℝ} (ht : 0 ≤ t) {f : L2 K} {B : ℝ}
    (h : |f| ≤ B • NeumannKernel.unit K) : |T t f| ≤ B • NeumannKernel.unit K := by
  have := hT.abs_le ht h
  rwa [map_smul, hT.unit ht] at this

end SymmetricMarkov

end ReflectedFiber.NeumannKernel
