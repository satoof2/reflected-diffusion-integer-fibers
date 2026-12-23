/- The spectral gap estimate of the paper without any isoperimetric hypothesis. -/
module

public import ReflectedFiber.Applications.SquareReflection.GapBirkhoff
public import ReflectedFiber.Applications.SquareReflection.Gap

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge MeasureTheory Filter Set Weighted
open scoped ENNReal Topology RealInnerProductSpace Gradient

/-- The absolute constant obtained from the vector fields. -/
def gapConstant : ℝ :=
  1 + 2 / ((1 / 4 : ℝ) / 4) * max 1 (2 * ((14880 : ℝ) + 2) ^ 2 / ((1 / 4) / 4))

theorem gapConstant_pos : 0 < gapConstant := by unfold gapConstant; positivity

/-- Dimension-free Poincare inequality for the scaled centered Birkhoff polytope. -/
theorem gapPI_large {k : ℕ} (hk : 1000 ≤ k) : GapPI (relativeUniform k k) gapConstant := by
  intro f g hf
  have hk0 : 0 < k := by omega
  have ha : (0 : ℝ) < k := by positivity
  let K := relativeBody k k
  have hK : IsCompact K := compact_relativeBody k k
  have hg (x : V k) : HasGradientAt f (g x) x := hf.2 x
  have hf1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hf.2 x).differentiableAt, ?_⟩
    rw [show fderiv ℝ f = fun x => innerSL ℝ (g x) from funext fun x => (hf.2 x).fderiv]
    exact (innerSL ℝ).continuous.comp hf.1
  have hmain := polytope_poincare (frame_parseval (k := k)) hK (body_eq hk0)
    (c0 := 1 / 4) (M := 14880) (by norm_num) (by norm_num)
    (fun o => ⟨field o.1 o.2, field_contDiff o.1 o.2, fun y hy => field_dv hk o.1 o.2 hy,
      fun y hy => field_norm hk0 o.1 o.2 hy,
      fun y hy c hc h0 => field_wall hk0 o.1 o.2 hy c hc h0⟩) hf1
  have hv0 : 0 < volume.real K := ENNReal.toReal_pos (relative_volume_pos hk0 ha).ne'
    (relative_volume_lt_top k k).ne
  have hint (h : V k → ℝ) : ∫ x, h x ∂relativeUniform k k = (volume.real K)⁻¹ * ∫ x in K, h x := by
    rw [relativeUniform, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  have hfc := hf1.continuous
  have : IsFiniteMeasure (volume.restrict K : Measure (V k)) := ⟨by simpa using hK.measure_lt_top⟩
  have i1 : IntegrableOn (fun x => f x ^ 2) K := (hfc.pow 2).continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn f K := hfc.continuousOn.integrableOn_compact hK
  have hgrad : (fun x => ‖∇ f x‖ ^ 2) = fun x => ‖g x‖ ^ 2 := funext fun x => by
    rw [(hg x).gradient]
  rw [hgrad] at hmain
  simp_rw [hint]
  let m := (volume.real K)⁻¹ * ∫ x in K, f x
  have hexp : ∫ x in K, (f x - m) ^ 2 =
      (∫ x in K, f x ^ 2) - 2 * m * (∫ x in K, f x) + m ^ 2 * volume.real K := by
    have h1 : ∫ _x in K, m ^ 2 = m ^ 2 * volume.real K := by simp [mul_comm]
    have i3 : IntegrableOn (fun x => f x ^ 2 - 2 * m * f x) K := i1.sub (i2.const_mul (2 * m))
    rw [← h1, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _),
      ← integral_add i3 (integrable_const _)]
    congr 1
    funext x
    ring
  change (volume.real K)⁻¹ * ∫ x in K, (f x - m) ^ 2 ≤ _
  rw [hexp]
  have h2 : (volume.real K)⁻¹ * ((∫ x in K, f x ^ 2) - 2 * m * (∫ x in K, f x) +
      m ^ 2 * volume.real K) =
      (volume.real K ^ 2)⁻¹ * ((∫ x in K, f x ^ 2) * volume.real K - (∫ x in K, f x) ^ 2) := by
    simp only [m]
    field_simp
    ring
  rw [h2]
  refine (mul_le_mul_of_nonneg_left hmain (by positivity)).trans (le_of_eq ?_)
  rw [gapConstant]
  field_simp

/-- A crude bound that is used only for finitely many dimensions. -/
theorem gapPI_small {k : ℕ} (hk : 0 < k) :
    GapPI (relativeUniform k k) (4 * (4 * Real.sqrt (2 * k * (k : ℝ) ^ 2)) ^ 2) := by
  have ha : (0 : ℝ) < k := by positivity
  have := relativeUniform_prob hk ha
  have hmem : ∀ᵐ x ∂relativeUniform k k, x ∈ relativeBody k k :=
    Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k k).measurableSet) _
  exact inverseCheeger_gapPI (compact_relativeBody k k) hmem (by positivity)
    (relativeUniform_inverseCheeger hk ha)

/-- One constant for all dimensions, on both scales. -/
theorem gapPI_uniform : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    GapPI (relativeUniform k k) C ∧ GapPI (relativeUniform k 1) (C / (k : ℝ) ^ 2) := by
  have hs : (0 : ℝ) ≤ 4 * (4 * Real.sqrt (2 * (1000 : ℝ) * (1000 : ℝ) ^ 2)) ^ 2 := by positivity
  refine ⟨gapConstant + 4 * (4 * Real.sqrt (2 * (1000 : ℝ) * (1000 : ℝ) ^ 2)) ^ 2,
    add_pos_of_pos_of_nonneg gapConstant_pos hs, fun k hk => ?_⟩
  have h : GapPI (relativeUniform k k)
      (gapConstant + 4 * (4 * Real.sqrt (2 * (1000 : ℝ) * (1000 : ℝ) ^ 2)) ^ 2) := by
    rcases le_total 1000 k with h | h
    · exact (gapPI_large h).mono (le_add_of_nonneg_right hs)
    · refine (gapPI_small hk).mono (le_trans ?_ (le_add_of_nonneg_left gapConstant_pos.le))
      have : (k : ℝ) ≤ 1000 := by exact_mod_cast h
      gcongr
  exact ⟨h, h.unit hk⟩

/-- **The paper's gap lemma, unconditionally.** The conclusion is that of `gap_bounds`,
without the hypothesis `IsotropicCheegerBound`. -/
theorem gap_bounds_unconditional :
    ∃ B : ℕ → ℝ, (∀ k ≥ 2, GapPI (relativeUniform k k) (B k) ∧
      GapPI (relativeUniform k 1) (B k / (k : ℝ)^2)) ∧
      B =O[atTop] (fun k : ℕ => Real.log k) ∧
      (fun k : ℕ => B k / (k : ℝ)^2) =O[atTop]
        (fun k : ℕ => Real.log k / (k : ℝ)^2) := by
  obtain ⟨C, hC, h⟩ := gapPI_uniform
  have hlog : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log k :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hO : (fun _ : ℕ => C) =O[atTop] (fun k : ℕ => Real.log k) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hlog] with k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC, abs_of_nonneg (by linarith)]
    exact le_mul_of_one_le_right hC.le hk
  refine ⟨fun _ => C, fun k hk => h k (by omega), hO, ?_⟩
  simp only [div_eq_mul_inv]
  exact hO.mul (Asymptotics.isBigO_refl _ _)

end ReflectedFiber.SquareReflection
