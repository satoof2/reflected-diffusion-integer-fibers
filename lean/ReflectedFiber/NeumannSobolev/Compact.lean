module

public import ReflectedFiber.NeumannSobolev.Density
public import ReflectedFiber.NeumannSobolev.Poincare
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Compactness of `H¹(K) → L²(K)`

A bounded sequence in `H¹(K)` has a subsequence converging weakly in `L²(K)`. For fixed `δ` the
smoothing has a bounded kernel, so it turns weak into strong convergence, and by `eLpNorm_dil_sub_le`
its error is at most a multiple of `δ`, uniformly along the sequence. No partition of `K` is needed.

* `exists_subseq_tendsto`, `isCompactOperator_incl`: Rellich's theorem.
* `isCompactOperator_res_reflectedForm`: the resolvents of the reflected form are compact.
* `sobolevCompact`: the statement `Contract.SobolevCompact`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ReflectedFiber.Neumann

section Compact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

/-- Bounded sequences in a separable Hilbert space have weakly convergent subsequences. -/
theorem exists_subseq_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {x : ℕ → H} {B : ℝ}
    (hB : ∀ i, ‖x i‖ ≤ B) : ∃ (φ : ℕ → ℕ) (u : H), StrictMono φ ∧
      ∀ g, Tendsto (fun i => ⟪x (φ i), g⟫) atTop (𝓝 ⟪u, g⟫) := by
  let D := InnerProductSpace.toDual ℝ H
  obtain ⟨l, -, φ, hφ, hl⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 B
    (x := fun i => StrongDual.toWeakDual (D (x i))) fun i => by
      simpa [D] using hB i
  refine ⟨φ, D.symm (WeakDual.toStrongDual l), hφ, fun g => ?_⟩
  have h1 := ((WeakDual.eval_continuous g).tendsto l).comp hl
  have h2 : ⟪D.symm (WeakDual.toStrongDual l), g⟫ = l g := InnerProductSpace.toDual_symm_apply
  rw [h2]
  exact h1

theorem eLpNorm_eq_ofReal_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (F : Lp E 2 μ) : eLpNorm F 2 μ = ENNReal.ofReal ‖F‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- For fixed `δ` smoothing turns weak into strong convergence. -/
theorem tendsto_smoothing (hK : IsCompact K) (hi : (interior K).Nonempty) {c : V}
    (b : ContDiffBump c) {δ : ℝ} (hδ : 0 < δ) {F : ℕ → L2 K} {U : L2 K} {B : ℝ} (hB : ∀ i, ‖F i‖ ≤ B)
    (hw : ∀ g, Tendsto (fun i => ⟪F i, g⟫) atTop (𝓝 ⟪U, g⟫)) :
    Tendsto (fun i => eLpNorm (fun x => smoothing b K δ (F i) x - smoothing b K δ U x) 2
      (Body.vol K)) atTop (𝓝 0) := by
  have := Body.isProbabilityMeasure_vol hK hi
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume K) := this
  have hv0 : volume K ≠ 0 := (Measure.measure_pos_of_nonempty_interior _ hi).ne'
  have hvt : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hm := hK.measurableSet
  obtain ⟨M, hM⟩ := (hasCompactSupport_kern b hδ).exists_bound_of_continuous
    (contDiff_kern b).continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set a := (volume K).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  -- the value at `x` is an inner product with a function bounded by `M`
  have hrep (x : V) : ∃ k : L2 K, ‖k‖ ≤ M ∧ ∀ F : L2 K, smoothing b K δ F x = a * ⟪F, k⟫ := by
    have hkc : Continuous fun y => kern b δ ((1 - δ) • x - y) :=
      (contDiff_kern b).continuous.comp (by fun_prop)
    have hk : MemLp (fun y => kern b δ ((1 - δ) • x - y)) 2 (ProbabilityTheory.cond volume K) :=
      MemLp.of_bound hkc.aestronglyMeasurable M (.of_forall fun y => hM _)
    refine ⟨hk.toLp, ?_, fun F => ?_⟩
    · rw [Lp.norm_toLp]
      refine ENNReal.toReal_le_of_le_ofReal hM0 ?_
      exact (eLpNorm_le_of_ae_bound hkc.aestronglyMeasurable
        (.of_forall fun y => hM _)).trans (by simp)
    · have e1 := integral_vol (K := K) hm fun y => F y * kern b δ ((1 - δ) • x - y)
      have e2 : ⟪F, hk.toLp⟫ = ∫ y, F y * kern b δ ((1 - δ) • x - y) ∂Body.vol K :=
        inner_L2 .rfl hk.coeFn_toLp
      rw [e2, e1, smul_eq_mul, ← mul_assoc, ENNReal.toReal_inv,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hv0, hvt⟩), one_mul, smoothing]
      refine integral_congr_ae (.of_forall fun y => ?_)
      by_cases hy : y ∈ K <;> simp [hy, mul_comm]
  have hcont (F : L2 K) : Continuous (smoothing b K δ F) :=
    (contDiff_smoothing b hδ (integrable_indicator hm hv0 hvt (Lp.memLp F))).continuous
  have hmeas (i : ℕ) : Continuous fun x => smoothing b K δ (F i) x - smoothing b K δ U x :=
    (hcont _).sub (hcont _)
  have hsq : Tendsto (fun i => ∫⁻ x, ‖smoothing b K δ (F i) x - smoothing b K δ U x‖ₑ ^ 2
      ∂Body.vol K) atTop (𝓝 (∫⁻ _, 0 ∂Body.vol K)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun _ => ENNReal.ofReal (a * ((B + ‖U‖) * M)) ^ 2) (fun i => ?_) (fun i => ?_) ?_ ?_
    · exact ((hmeas i).measurable.eNorm.pow_const 2).aemeasurable
    · refine .of_forall fun x => ?_
      obtain ⟨k, hk, hr⟩ := hrep x
      change ‖smoothing b K δ (F i) x - smoothing b K δ U x‖ₑ ^ 2 ≤ _
      rw [hr, hr, ← mul_sub, ← inner_sub_left, ← ofReal_norm]
      refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
      rw [norm_mul, Real.norm_of_nonneg ha]
      gcongr
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        ((norm_sub_le _ _).trans (add_le_add_left (hB i) _)) hk (norm_nonneg _)
        (add_nonneg ((norm_nonneg _).trans (hB i)) (norm_nonneg _)))
    · simp [ENNReal.pow_eq_top_iff]
    · refine .of_forall fun x => ?_
      obtain ⟨k, -, hr⟩ := hrep x
      have h2 : Tendsto (fun i => smoothing b K δ (F i) x - smoothing b K δ U x) atTop (𝓝 0) := by
        simp only [hr]
        simpa using ((hw k).const_mul a).sub_const (a * ⟪U, k⟫)
      have h3 := ENNReal.Tendsto.pow (n := 2) h2.eNorm
      simpa using h3
  simp only [lintegral_zero] at hsq
  have h4 : Tendsto (fun i => (eLpNorm (fun x => smoothing b K δ (F i) x - smoothing b K δ U x) 2
      (Body.vol K) ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 (0 ^ (1 / 2 : ℝ))) := by
    refine ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp ?_
    simp only [fun i => eLpNorm_sq (hmeas i).aestronglyMeasurable (μ := Body.vol K)]
    exact hsq
  have h5 (y : ℝ≥0∞) : (y ^ 2) ^ (1 / 2 : ℝ) = y := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simpa only [h5, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h4

/-- **Rellich's theorem** on a convex body: a bounded sequence in `H¹(K)` has a subsequence that
converges in `L²(K)`. -/
theorem exists_subseq_tendsto (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {w : ℕ → sobolev K} {B : ℝ} (hB : ∀ i, ‖w i‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (U : L2 K), StrictMono φ ∧
      Tendsto (fun i => incl K (w (φ i))) atTop (𝓝 U) := by
  have := Body.isProbabilityMeasure_vol hK hi
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume K) := this
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hsplit (i : ℕ) : ‖incl K (w i)‖ ≤ B ∧ ‖grad K (w i)‖ ≤ B := by
    have h1 := norm_sq_sobolev K (w i)
    have h2 := hB i
    constructor <;> refine le_trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 h2 <;>
      nlinarith [sq_nonneg ‖incl K (w i)‖, sq_nonneg ‖grad K (w i)‖]
  obtain ⟨φ, U, hφ, hw⟩ := exists_subseq_weak fun i => (hsplit i).1
  refine ⟨φ, U, hφ, ?_⟩
  obtain ⟨c, b, hb⟩ := exists_bump isOpen_interior hi
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm', ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    have hne : min ε 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min ε 1).toReal, ENNReal.toReal_pos (by positivity) hne, ?_⟩
    rw [ENNReal.ofReal_toReal hne]
    exact min_le_left _ _
  obtain ⟨δ₁, p1, q1, H1⟩ := exists_dil_close hK hc hi (Lp.memLp U) (show 0 < η / 3 by positivity)
  set A := Metric.diam K * (dilC V).toReal * B
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg Metric.diam_nonneg ENNReal.toReal_nonneg) hB0
  set δ := min δ₁ (η / 3 / (A + 1))
  have hδ : 0 < δ := by positivity
  have d1 : δ ≤ δ₁ := min_le_left _ _
  have d2 : δ * A ≤ η / 3 := by
    have h3 : δ ≤ η / 3 / (A + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  have hδ2 : δ ≤ 1 / 2 := d1.trans q1
  have hδ1 : δ ≤ 1 := by linarith
  -- the smoothing error is uniform along the sequence
  have E1 (i : ℕ) : eLpNorm (fun x => smoothing b K δ (incl K (w i)) x - incl K (w i) x) 2
      (Body.vol K) ≤ ENNReal.ofReal (η / 3) := by
    refine eLpNorm_smoothing_sub_le hK hc hi hb hδ hδ1 (Lp.stronglyMeasurable _) fun h hh => ?_
    refine (eLpNorm_dil_sub_le hK hc hi (hasWeakGrad_sobolev (w i)) hδ.le hδ2 hh).trans ?_
    have hg : eLpNorm (grad K (w i)) 2 (Body.vol K) ≤ ENNReal.ofReal B := by
      refine (eLpNorm_eq_ofReal_norm (grad K (w i))).trans_le ?_
      exact ENNReal.ofReal_le_ofReal (hsplit i).2
    calc _ ≤ ENNReal.ofReal (δ * Metric.diam K) * ENNReal.ofReal (dilC V).toReal *
          ENNReal.ofReal B := by
          rw [ENNReal.ofReal_toReal dilC_ne_top]; gcongr
      _ = ENNReal.ofReal (δ * A) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hδ.le Metric.diam_nonneg),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hδ.le Metric.diam_nonneg)
              ENNReal.toReal_nonneg)]
          congr 1; simp only [A]; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal d2
  have E2 := eLpNorm_smoothing_sub_le hK hc hi hb hδ hδ1 (Lp.stronglyMeasurable U) (H1 δ hδ.le d1)
  have E3 := ENNReal.tendsto_nhds_zero.1
    (tendsto_smoothing hK hi b hδ (fun i => (hsplit (φ i)).1) hw)
    (ENNReal.ofReal (η / 3)) (by simpa using hη)
  filter_upwards [E3] with i hi3
  have e : (incl K (w (φ i)) : V → ℝ) - (U : V → ℝ) =
      ((fun x => smoothing b K δ (incl K (w (φ i))) x - smoothing b K δ U x) -
        fun x => smoothing b K δ (incl K (w (φ i))) x - incl K (w (φ i)) x) +
        fun x => smoothing b K δ U x - U x := by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e]
  calc _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        (eLpNorm_add_le (by norm_num)).trans
          (add_le_add ((eLpNorm_sub_le (by norm_num)).trans (add_le_add hi3 (E1 _))) E2)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ε := hηε

/-- A sequential criterion for compactness of an operator. -/
theorem isCompactOperator_of_subseq {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (T : D →L[ℝ] H)
    (h : ∀ w : ℕ → D, (∀ i, ‖w i‖ ≤ 1) → ∃ (φ : ℕ → ℕ) (U : H), StrictMono φ ∧
      Tendsto (fun i => T (w (φ i))) atTop (𝓝 U)) : IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : D →ₗ[ℝ] H) one_pos).2 (IsSeqCompact.isCompact fun y hy => ?_)
  have h1 (n : ℕ) : ∃ w : D, ‖w‖ ≤ 1 ∧ dist (y n) (T w) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (hy n) (1 / ((n : ℝ) + 1))
      (by positivity)
    exact ⟨w, by simpa using hw, h⟩
  choose w hw hd using h1
  obtain ⟨φ, U, hφ, hU⟩ := h w hw
  have h2 : Tendsto (fun i => dist (y (φ i)) (T (w (φ i)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hd (φ i)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h3 : Tendsto (y ∘ φ) atTop (𝓝 U) := (tendsto_iff_of_dist h2).2 hU
  exact ⟨U, isClosed_closure.mem_of_tendsto h3 (.of_forall fun i => hy _), φ, hφ, h3⟩

/-- The embedding `H¹(K) → L²(K)` is a compact operator. -/
theorem isCompactOperator_incl (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    IsCompactOperator (incl K) :=
  isCompactOperator_of_subseq _ fun _ hw => exists_subseq_tendsto hK hc hi hw

/-- The resolvents of the reflected form are compact. -/
theorem isCompactOperator_res_reflectedForm (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) {C : V →L[ℝ] V} (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪C v, v⟫) (α : ℝ) :
    IsCompactOperator ((reflectedForm K hs hp).res α) := by
  have h : IsCompactOperator (reflectedForm K hs hp).ι := isCompactOperator_incl hK hc hi
  exact ClosedForm.isCompactOperator_res h α

theorem norm_sq_Lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {F : Lp E 2 μ} {F' : α → E} (h : F =ᵐ[μ] F') : ‖F‖ ^ 2 = ∫ x, ‖F' x‖ ^ 2 ∂μ := by
  have h1 := ofReal_integral_sq (Lp.memLp F)
  have h2 : ∫ x, ‖F x‖ ^ 2 ∂μ = ∫ x, ‖F' x‖ ^ 2 ∂μ :=
    integral_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [h2] at h1
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ← h1,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

/-- **`Contract.SobolevCompact`** for every compact convex body. -/
theorem sobolevCompact (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Contract.SobolevCompact K := by
  rintro f G h ⟨B, hB⟩
  choose w hw1 hw2 using fun i => exists_sobolev (h i)
  have hw (i : ℕ) : ‖w i‖ ≤ √B := by
    refine Real.le_sqrt_of_sq_le ?_
    have e1 : ‖incl K (w i)‖ ^ 2 = ∫ x, ‖f i x‖ ^ 2 ∂Body.vol K := norm_sq_Lp (hw1 i)
    have e2 : ‖grad K (w i)‖ ^ 2 = ∫ x, ‖G i x‖ ^ 2 ∂Body.vol K := norm_sq_Lp (hw2 i)
    rw [norm_sq_sobolev, e1, e2]
    simpa only [Real.norm_eq_abs, sq_abs] using hB i
  obtain ⟨φ, U, hφ, hU⟩ := exists_subseq_tendsto hK hc hi hw
  refine ⟨φ, U, hφ, Lp.memLp U, ?_⟩
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hU).pow 2
  rw [zero_pow two_ne_zero] at h1
  refine h1.congr fun i => ?_
  have h2 : (incl K (w (φ i)) - U : L2 K) =ᵐ[Body.vol K] fun x => f (φ i) x - U x := by
    filter_upwards [Lp.coeFn_sub (incl K (w (φ i))) U, hw1 (φ i)] with x h3 h4
    rw [h3, Pi.sub_apply, h4]
  have e : ‖incl K (w (φ i)) - U‖ ^ 2 = ∫ x, ‖f (φ i) x - U x‖ ^ 2 ∂Body.vol K := norm_sq_Lp h2
  rw [e]
  simp only [Real.norm_eq_abs, sq_abs]

end Compact

end ReflectedFiber.Neumann
