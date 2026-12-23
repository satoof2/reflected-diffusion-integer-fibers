/- Translations of weighted square-integrable functions. -/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareReflection.Weighted
open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A positive density whose logarithm is Lipschitz, with `b = -∇ log ρ`. -/
structure Density (ρ : E → ℝ) (b : E → E) (L : ℝ) : Prop where
  pos : ∀ x, 0 < ρ x
  smooth : ContDiff ℝ 1 ρ
  nonneg : 0 ≤ L
  shift : ∀ x h, ρ (x + h) ≤ Real.exp (L * ‖h‖) * ρ x
  cont : Continuous b
  grad : ∀ x, HasGradientAt ρ (-(ρ x • b x)) x

/-- Lebesgue measure with density `ρ`. -/
def wm (ρ : E → ℝ) : Measure E := volume.withDensity fun x => ENNReal.ofReal (ρ x)

variable {ρ : E → ℝ} {b : E → E} {L : ℝ}

theorem Density.measurable (hρ : Density ρ b L) : Measurable fun x => ENNReal.ofReal (ρ x) :=
  hρ.smooth.continuous.measurable.ennreal_ofReal

theorem Density.locallyFinite (hρ : Density ρ b L) : IsLocallyFiniteMeasure (wm ρ) :=
  IsLocallyFiniteMeasure.withDensity_ofReal hρ.smooth.continuous

theorem Density.ae_iff (hρ : Density ρ b L) {p : E → Prop} :
    (∀ᵐ x ∂wm ρ, p x) ↔ ∀ᵐ x, p x := by
  rw [wm, ae_withDensity_iff hρ.measurable]
  simp [hρ.pos]

theorem Density.integral_eq (hρ : Density ρ b L) (f : E → ℝ) :
    ∫ x, f x ∂wm ρ = ∫ x, ρ x * f x := by
  rw [wm, integral_withDensity_eq_integral_toReal_smul hρ.measurable (by simp)]
  simp [ENNReal.toReal_ofReal (hρ.pos _).le]

theorem Density.map_shift_le (hρ : Density ρ b L) (h : E) :
    (wm ρ).map (· + h) ≤ ENNReal.ofReal (Real.exp (L * ‖h‖)) • wm ρ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable fun x : E => x + h := measurable_add_const h
  rw [Measure.map_apply hm hs, smul_apply, smul_eq_mul, wm,
    withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    ← lintegral_const_mul _ (hρ.measurable.indicator hs),
    ← lintegral_add_right_eq_self
      (fun x => ENNReal.ofReal (Real.exp (L * ‖h‖)) *
        s.indicator (fun x => ENNReal.ofReal (ρ x)) x) h]
  refine lintegral_mono fun x => ?_
  by_cases hx : x + h ∈ s
  · rw [indicator_of_mem (show x ∈ (fun x => x + h) ⁻¹' s from hx), indicator_of_mem hx,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simpa using hρ.shift (x + h) (-h)
  · rw [indicator_of_notMem (show x ∉ (fun x => x + h) ⁻¹' s from hx)]
    exact bot_le

theorem Density.quasi (hρ : Density ρ b L) (h : E) :
    QuasiMeasurePreserving (· + h) (wm ρ) (wm ρ) :=
  ⟨(measurable_add_const h).aemeasurable, (Measure.absolutelyContinuous_of_le_smul (hρ.map_shift_le h))⟩

/-- Almost everywhere statements may be translated. -/
theorem Density.ae_shift (hρ : Density ρ b L) (h : E) (p : E → Prop) (hp : ∀ᵐ y ∂wm ρ, p y) :
    ∀ᵐ x ∂wm ρ, p (x + h) := (hρ.quasi h).tendsto_ae.eventually hp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem Density.eLpNorm_shift_le (hρ : Density ρ b L) (h : E) {f : E → F}
    (hf : AEStronglyMeasurable f (wm ρ)) :
    eLpNorm (fun x => f (x + h)) 2 (wm ρ) ≤
      ENNReal.ofReal (Real.exp (L * ‖h‖)) * eLpNorm f 2 (wm ρ) := by
  have hm := (measurable_add_const (M := E) h).aemeasurable (μ := wm ρ)
  have he := eLpNorm_map_measure (p := 2) (hf.mono_ac (hρ.quasi h).absolutelyContinuous) hm
  change eLpNorm (f ∘ (· + h)) 2 (wm ρ) ≤ _
  rw [← he]
  refine (eLpNorm_mono_measure f (hρ.map_shift_le h)).trans
    ((eLpNorm_smul_measure_le _ f 2 _).trans ?_)
  rw [smul_eq_mul]
  gcongr
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (L * ‖h‖)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hρ.nonneg (norm_nonneg _)))
  calc _ ≤ ENNReal.ofReal (Real.exp (L * ‖h‖)) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = _ := ENNReal.rpow_one _

theorem Density.memLp_shift (hρ : Density ρ b L) (h : E) {f : E → F}
    (hf : MemLp f 2 (wm ρ)) : MemLp (fun x => f (x + h)) 2 (wm ρ) :=
  (hρ.eLpNorm_shift_le h hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- Translation on classes. -/
def Density.shiftFun (hρ : Density ρ b L) (h : E) (f : Lp F 2 (wm ρ)) : Lp F 2 (wm ρ) :=
  (hρ.memLp_shift h (Lp.memLp f)).toLp _

theorem Density.coeFn_shiftFun (hρ : Density ρ b L) (h : E) (f : Lp F 2 (wm ρ)) :
    ∀ᵐ x ∂wm ρ, hρ.shiftFun h f x = f (x + h) := (hρ.memLp_shift h (Lp.memLp f)).coeFn_toLp

theorem Density.shiftFun_add (hρ : Density ρ b L) (h : E) (f g : Lp F 2 (wm ρ)) :
    hρ.shiftFun h (f + g) = hρ.shiftFun h f + hρ.shiftFun h g := by
  apply Lp.ext
  have he : ∀ᵐ y ∂wm ρ, (f + g : Lp F 2 (wm ρ)) y = f y + g y := Lp.coeFn_add f g
  have hs : ∀ᵐ x ∂wm ρ, (f + g : Lp F 2 (wm ρ)) (x + h) = f (x + h) + g (x + h) :=
    hρ.ae_shift h (fun y => (f + g : Lp F 2 (wm ρ)) y = f y + g y) he
  filter_upwards [hs, hρ.coeFn_shiftFun h (f + g), hρ.coeFn_shiftFun h f, hρ.coeFn_shiftFun h g,
    Lp.coeFn_add (hρ.shiftFun h f) (hρ.shiftFun h g)] with x h1 h2 h3 h4 h5
  rw [h5, Pi.add_apply, h2, h1, h3, h4]

theorem Density.shiftFun_smul (hρ : Density ρ b L) (h : E) (c : ℝ) (f : Lp F 2 (wm ρ)) :
    hρ.shiftFun h (c • f) = c • hρ.shiftFun h f := by
  apply Lp.ext
  have he : ∀ᵐ y ∂wm ρ, (c • f : Lp F 2 (wm ρ)) y = c • f y := Lp.coeFn_smul c f
  have hs : ∀ᵐ x ∂wm ρ, (c • f : Lp F 2 (wm ρ)) (x + h) = c • f (x + h) :=
    hρ.ae_shift h (fun y => (c • f : Lp F 2 (wm ρ)) y = c • f y) he
  filter_upwards [hs, hρ.coeFn_shiftFun h (c • f), hρ.coeFn_shiftFun h f,
    Lp.coeFn_smul c (hρ.shiftFun h f)] with x h1 h2 h3 h4
  rw [h4, Pi.smul_apply, h2, h1, h3]

theorem Density.norm_shiftFun_le (hρ : Density ρ b L) (h : E) (f : Lp F 2 (wm ρ)) :
    ‖hρ.shiftFun h f‖ ≤ Real.exp (L * ‖h‖) * ‖f‖ := by
  rw [Density.shiftFun, Lp.norm_toLp, Lp.norm_def,
    ← ENNReal.toReal_ofReal (Real.exp_pos (L * ‖h‖)).le, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (hρ.eLpNorm_shift_le h (Lp.memLp f).aestronglyMeasurable)

/-- Translation as a bounded operator. -/
def Density.T (hρ : Density ρ b L) (h : E) : Lp F 2 (wm ρ) →L[ℝ] Lp F 2 (wm ρ) :=
  LinearMap.mkContinuous
    { toFun := hρ.shiftFun h
      map_add' := hρ.shiftFun_add h
      map_smul' := hρ.shiftFun_smul h } _ (hρ.norm_shiftFun_le h)

theorem Density.coeFn_T (hρ : Density ρ b L) (h : E) (f : Lp F 2 (wm ρ)) :
    ∀ᵐ x ∂wm ρ, hρ.T h f x = f (x + h) := hρ.coeFn_shiftFun h f

theorem Density.T_toLp (hρ : Density ρ b L) (h : E) {f : E → F} (hf : MemLp f 2 (wm ρ)) :
    hρ.T h (hf.toLp f) = (hρ.memLp_shift h hf).toLp _ := by
  apply Lp.ext
  have he : ∀ᵐ y ∂wm ρ, hf.toLp f y = f y := hf.coeFn_toLp
  have hs : ∀ᵐ x ∂wm ρ, hf.toLp f (x + h) = f (x + h) :=
    hρ.ae_shift h (fun y => hf.toLp f y = f y) he
  filter_upwards [hs, hρ.coeFn_T h (hf.toLp f), (hρ.memLp_shift h hf).coeFn_toLp] with x h1 h2 h3
  rw [h2, h1, h3]

theorem Density.norm_T_le (hρ : Density ρ b L) (h : E) (f : Lp F 2 (wm ρ)) :
    ‖hρ.T h f‖ ≤ Real.exp (L * ‖h‖) * ‖f‖ := hρ.norm_shiftFun_le h f

theorem Density.T_T (hρ : Density ρ b L) (h h' : E) (f : Lp F 2 (wm ρ)) :
    hρ.T h (hρ.T h' f) = hρ.T (h + h') f := by
  apply Lp.ext
  have he : ∀ᵐ y ∂wm ρ, hρ.T h' f y = f (y + h') := hρ.coeFn_T h' f
  have hs : ∀ᵐ x ∂wm ρ, hρ.T h' f (x + h) = f (x + h + h') :=
    hρ.ae_shift h (fun y => hρ.T h' f y = f (y + h')) he
  filter_upwards [hρ.coeFn_T h (hρ.T h' f), hs, hρ.coeFn_T (h + h') f] with x h1 h2 h3
  rw [h1, h3, ← add_assoc]
  exact h2

theorem memLp_mul {μ : Measure E} {G : E → F} (hG : Continuous G) {C : ℝ} (hC : ∀ x, ‖G x‖ ≤ C)
    (f : Lp ℝ 2 μ) : MemLp (fun x => f x • G x) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := C)
    ((Lp.memLp f).aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, mul_comm]
  gcongr
  exact hC x

/-- Multiplication of scalar functions by a bounded continuous field. -/
def mul (μ : Measure E) (G : E → F) (hG : Continuous G) (C : ℝ) (hC : ∀ x, ‖G x‖ ≤ C) :
    Lp ℝ 2 μ →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul hG hC f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ((Lp.coeFn_add f g).mono fun x hx => ?_)
        change (f + g : Lp ℝ 2 μ) x • G x = f x • G x + g x • G x
        rw [hx, Pi.add_apply, add_smul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ((Lp.coeFn_smul c f).mono fun x hx => ?_)
        change (c • f : Lp ℝ 2 μ) x • G x = c • (f x • G x)
        rw [hx, Pi.smul_apply, smul_assoc] }
    C fun f => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [(memLp_mul hG hC f).coeFn_toLp] with x hx
      change ‖(memLp_mul hG hC f).toLp _ x‖ ≤ _
      rw [hx, norm_smul, mul_comm]
      gcongr
      exact hC x)

theorem coeFn_mul (μ : Measure E) (G : E → F) (hG : Continuous G) (C : ℝ)
    (hC : ∀ x, ‖G x‖ ≤ C) (f : Lp ℝ 2 μ) : mul μ G hG C hC f =ᵐ[μ] fun x => f x • G x :=
  (memLp_mul hG hC f).coeFn_toLp

/-- Operators close in the uniform norm of their symbols. -/
theorem norm_mul_sub_le (μ : Measure E) (G G' : E → F) (hG : Continuous G) (hG' : Continuous G')
    (C C' : ℝ) (hC : ∀ x, ‖G x‖ ≤ C) (hC' : ∀ x, ‖G' x‖ ≤ C') {ε : ℝ}
    (h : ∀ x, ‖G x - G' x‖ ≤ ε) (f : Lp ℝ 2 μ) :
    ‖mul μ G hG C hC f - mul μ G' hG' C' hC' f‖ ≤ ε * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (mul μ G hG C hC f) (mul μ G' hG' C' hC' f),
    coeFn_mul μ G hG C hC f, coeFn_mul μ G' hG' C' hC' f] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← smul_sub, norm_smul, mul_comm]
  gcongr
  exact h x

end ReflectedFiber.SquareReflection.Weighted
