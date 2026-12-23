/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Copy.lean. Used with permission. The tail bound `copy_tail` is proved here
with an exponential moment on dyadic grids, without stochastic integrals. -/
module
public import ReflectedFiber.Applications.SquareReflection.Ito
public import ReflectedFiber.Applications.SquareReflection.Energy
import all ReflectedFiber.Applications.SquareReflection.Uniform
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareForces.Copy
open ReflectedFiber.SquareBridge ReflectedFiber.SquareReflection
open MeasureTheory ProbabilityTheory Set Filter Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory
variable {k : ℕ} {μ : Measure (Driver k)}

/-- Independence of a past and an increment carries over to two independent samples. -/
theorem pair_indep {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Q : Ω → A} {G : Ω → B}
    (hQ : Measurable Q) (hG : Measurable G) (h : IndepFun Q G ρ) :
    IndepFun (fun w : Ω × Ω => (Q w.1, Q w.2)) (fun w => (G w.1, G w.2)) (ρ.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have mQ : Measurable (fun w : Ω × Ω => (Q w.1, Q w.2)) := by fun_prop
  have mG : Measurable (fun w : Ω × Ω => (G w.1, G w.2)) := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hQ.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hG.aemeasurable).mpr inferInstance
  let α (a : A) := ρ.map Q ((fun x => (x, a)) ⁻¹' s)
  let β (b : B) := ρ.map G ((fun x => (x, b)) ⁻¹' t)
  have hα : Measurable α := measurable_measure_prodMk_right hs
  have hβ : Measurable β := measurable_measure_prodMk_right ht
  have ea (a : A) : α a = ρ {x | (Q x, a) ∈ s} :=
    Measure.map_apply hQ (measurable_prodMk_right hs)
  have eb (b : B) : β b = ρ {x | (G x, b) ∈ t} :=
    Measure.map_apply hG (measurable_prodMk_right ht)
  rw [Measure.prod_apply_symm ((mQ hs).inter (mG ht)), Measure.prod_apply_symm (mQ hs),
    Measure.prod_apply_symm (mG ht)]
  calc
    _ = ∫⁻ w, α (Q w) * β (G w) ∂ρ := by
      refine lintegral_congr fun w => ?_
      rw [ea, eb]
      exact h.measure_inter_preimage_eq_mul ((fun x => (x, Q w)) ⁻¹' s) ((fun x => (x, G w)) ⁻¹' t)
        (measurable_prodMk_right hs)
        (measurable_prodMk_right ht)
    _ = (∫⁻ w, α (Q w) ∂ρ) * ∫⁻ w, β (G w) ∂ρ :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hα.comp hQ) (hβ.comp hG)
        (h.comp hα hβ)
    _ = _ := by simp only [ea, eb]; rfl

/-- Integrate the independent increment first, with the past held fixed. -/
theorem lintegral_past_le {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {Q : Ω → A} {G : Ω → B}
    (hQ : Measurable Q) (hG : Measurable G) (h : IndepFun Q G ρ) {φ : A → ℝ≥0∞}
    {ψ : A × B → ℝ≥0∞} (hφ : Measurable φ) (hψ : Measurable ψ) {K : ℝ≥0∞}
    (hK : ∀ a, ∫⁻ w, ψ (a, G w) ∂ρ ≤ K) :
    ∫⁻ w, φ (Q w) * ψ (Q w, G w) ∂ρ ≤ (∫⁻ w, φ (Q w) ∂ρ) * K := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hQ.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ρ) hG.aemeasurable).mpr inferInstance
  have hm : Measurable fun z : A × B => φ z.1 * ψ z := (hφ.comp measurable_fst).mul hψ
  have e := lintegral_map (μ := ρ) hm (hQ.prodMk hG)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hQ.aemeasurable hG.aemeasurable).mp h,
    lintegral_prod _ hm.aemeasurable] at e
  rw [← e, ← lintegral_map hφ hQ, ← lintegral_mul_const _ hφ]
  refine lintegral_mono fun a => ?_
  have h1 : Measurable fun y => ψ (a, y) := hψ.comp measurable_prodMk_left
  change ∫⁻ y, φ a * ψ (a, y) ∂(ρ.map G) ≤ _
  rw [lintegral_const_mul _ h1]
  gcongr
  rw [lintegral_map h1 hG]
  exact hK a

/-- Exponential moment of a linear form in one Brownian increment. -/
theorem increment_exp (ha : RawBM μ (fun t w => w t)) {s t : ℝ≥0} (hst : s ≤ t)
    (c : Cell k → ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (∑ p, c p * (w t p - w s p))) ∂μ =
      ENNReal.ofReal (Real.exp (((t : ℝ) - s) * ∑ p, c p ^ 2)) := by
  have := ha.isProbabilityMeasure
  let X : Cell k → Driver k → ℝ := fun p w => c p * (w t p - w s p)
  have hmX (p) : Measurable (X p) :=
    ((driver_eval_measurable t p).sub (driver_eval_measurable s p)).const_mul _
  have hX : iIndepFun X μ := ha.indep.comp (fun p f => c p * (f t - f s)) (fun p => by fun_prop)
  have hts : (0:ℝ) ≤ t - s := sub_nonneg.mpr hst
  have hlaw (p) : HasLaw (fun w : Driver k => w t p - w s p)
      (gaussianReal 0 (2 * ((t:ℝ) - s)).toNNReal) μ := by
    have hG := (ha.isGaussianProcess p).hasGaussianLaw_fun_sub (s := t) (t := s)
    refine ⟨hG.aemeasurable, ?_⟩
    have hv : Var[fun w : Driver k => w t p - w s p; μ] = 2 * ((t : ℝ) - s) := by
      rw [variance_eq_sub (ha.increment_memLp s t p (by simp)), ha.increment_mean]
      have := ha.increment_mul hst p p
      simp only [ite_true] at this
      simp only [Pi.pow_apply, sq, this]
      ring
    rw [hG.map_eq_gaussianReal, ha.increment_mean, hv]
  have hint (p) : Integrable (fun w => Real.exp (1 * X p w)) μ := by
    have := (hlaw p).integrable_comp (integrable_exp_mul_gaussianReal (μ := 0)
      (v := (2 * ((t:ℝ) - s)).toNNReal) (c p))
    simpa [X, Function.comp_def] using this
  have hmgf := hX.mgf_sum (t := 1) hmX Finset.univ
  have hI := hX.integrable_exp_mul_sum (t := 1) hmX (s := Finset.univ) (fun p _ => hint p)
  have hone (p) : mgf (X p) μ 1 = Real.exp (((t:ℝ) - s) * c p ^ 2) := by
    have h2 := mgf_gaussianReal (hlaw p) (c p)
    rw [Real.coe_toNNReal _ (by positivity)] at h2
    simp only [mgf, one_mul, X] at h2 ⊢
    rw [h2]
    congr 1
    ring
  have e (w : Driver k) : Real.exp (1 * (∑ p, X p) w) =
      Real.exp (∑ p, c p * (w t p - w s p)) := by simp [X, Finset.sum_apply]
  simp only [e] at hI
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp only [mgf, e] at hmgf
  rw [hmgf]
  simp only [mgf] at hone
  simp_rw [hone]
  rw [← Real.exp_sum, Finset.mul_sum]

private lemma independent_vectors {ι A B Ω : Type*} [Fintype ι] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ι → Ω → A} {Y : ι → Ω → B}
    (mx : ∀ i, Measurable (X i)) (my : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => (X i ω,Y i ω)) ρ) (hi : ∀ i, IndepFun (X i) (Y i) ρ) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) ρ := by
  have hx : iIndepFun X ρ := h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hy : iIndepFun Y ρ := h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hxy := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((mx i).prodMk (my i)).aemeasurable)).mp h
  have hpair (i : ι) := (hi i).map_prod_eq_prod_map_map (mx i).aemeasurable (my i).aemeasurable
  simp_rw [hpair] at hxy
  rw [indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval mx).aemeasurable
    (Measurable.of_eval my).aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mx i).aemeasurable)).mp hx,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (my i).aemeasurable)).mp hy]
  have he := measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => ρ.map (X i)) (fun i => ρ.map (Y i))
  have eq := he.map_eq
  rw [← hxy, Measure.map_map he.measurable (Measurable.of_eval fun i => (mx i).prodMk (my i))] at eq
  exact eq

abbrev Pair (k : ℕ) := Driver k × Driver k

abbrev Trace := ℝ≥0 → ℝ

def window (u h : ℝ≥0) (f : Trace) : Trace := fun t => f (u + min t h) - f u

def target (i : Fin k) (u h : ℝ≥0) (p : Cell k) (f : Trace) : Trace :=
  if p.1 = i then window u h f else 0

def visible (i : Fin k) (u h : ℝ≥0) (p : Cell k) (f : Trace) : Trace × Trace :=
  (fun t => f (min t u), if p.1 = i then 0 else window u h f)

def cells (w : Driver k) (p : Cell k) : Trace := fun t => w t p

def row (i : Fin k) (u h : ℝ≥0) (w : Driver k) (p : Cell k) :=
  target i u h p (cells w p)

def rest (i : Fin k) (u h : ℝ≥0) (w : Driver k) (p : Cell k) :=
  visible i u h p (cells w p)

variable (i : Fin k) (u h : ℝ≥0)

private lemma cells_meas (p : Cell k) : Measurable (fun w : Driver k => cells w p) :=
  Measurable.of_eval fun t =>
    (show Continuous (fun w : Driver k => w t p) by fun_prop).measurable

private lemma target_meas (p : Cell k) : Measurable (target i u h p) := by
  unfold target window
  by_cases e : p.1 = i
  · simp only [e, ↓reduceIte]
    fun_prop
  · simp only [e, ↓reduceIte]
    exact measurable_const

private lemma visible_meas (p : Cell k) : Measurable (visible i u h p) := by
  unfold visible window
  by_cases e : p.1 = i <;> simp only [e, ↓reduceIte] <;> fun_prop

lemma row_meas : Measurable (row i u h) :=
  Measurable.of_eval fun p => (target_meas i u h p).comp (cells_meas p)

lemma rest_meas : Measurable (rest i u h) :=
  Measurable.of_eval fun p => (visible_meas i u h p).comp (cells_meas p)

lemma row_rest_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    IndepFun (row i u h) (rest i u h) μ := by
  apply independent_vectors (X := fun p w => target i u h p (cells w p))
    (Y := fun p w => visible i u h p (cells w p))
    (fun p => (target_meas i u h p).comp (cells_meas p))
    (fun p => (visible_meas i u h p).comp (cells_meas p))
  · exact ha.indep.comp (fun p f => (target i u h p f, visible i u h p f))
      fun p => (target_meas i u h p).prodMk (visible_meas i u h p)
  intro p
  by_cases e : p.1 = i
  · let τ : ℝ≥0 → Iic (u*2) := fun t =>
      ⟨min t u * 2, mul_le_mul_of_nonneg_right (min_le_right t u) (show (0:ℝ≥0) ≤ 2 from bot_le)⟩
    have H := ((ha.standard p).toIsPreBrownianReal.indepFun_shift (u*2)).comp
      (φ := fun f (t : ℝ≥0) => f (min t h * 2))
      (ψ := fun f => ((fun t => f (τ t)), (0 : Trace)))
      (Measurable.of_eval fun t => measurable_pi_apply _) (by fun_prop)
    unfold target visible window cells
    simpa [Function.comp_def, target, visible, e, window, cells, τ, ← add_mul, add_comm] using H
  · simp only [target, e, ↓reduceIte]
    exact indepFun_const_left _ _

/-- Only one row of the independent driver is observed in a given window. -/
def reveal (w : Driver k × Driver k) := (rest i u h w.1, row i u h w.2)

@[instance_reducible] def info (μ : Measure (Driver k)) : MeasurableSpace (Driver k × Driver k) :=
  eventuallyMeasurableSpace (MeasurableSpace.comap (reveal i u h) inferInstance) (ae (μ.prod μ))

private lemma extend_indep {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {ρ : Measure A} [IsProbabilityMeasure ρ]
    {X : A → B} {Y : A → C} {Z : A → D} (hx : Measurable X) (hy : Measurable Y)
    (hz : Measurable Z) (hi : IndepFun X Y ρ) :
    IndepFun (fun a : A × A => X a.1) (fun a => (Y a.1, Z a.2)) (ρ.prod ρ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hm : MeasurableSet ((fun a : A × A => (Y a.1, Z a.2)) ⁻¹' t) := ((hy.comp (measurable_fst (β := A))).prodMk (hz.comp measurable_snd)) ht
  have hm' : MeasurableSet ((fun a : A × A => X a.1) ⁻¹' s) := (hx.comp measurable_fst) hs
  rw [Measure.prod_apply_symm (hm'.inter hm),
    show (fun a : A × A => X a.1) ⁻¹' s = (X ⁻¹' s) ×ˢ univ by ext; simp,
    Measure.prod_prod, measure_univ, mul_one, Measure.prod_apply_symm hm,
    ← lintegral_const_mul _ (measurable_measure_prodMk_right hm)]
  refine lintegral_congr fun a => ?_
  rw [preimage_inter, show (fun x => (x, a)) ⁻¹' ((X ⁻¹' s) ×ˢ univ) = X ⁻¹' s by ext; simp]
  exact hi.measure_inter_preimage_eq_mul s ((fun y => (y, Z a)) ⁻¹' t) hs
    ((measurable_id.prodMk measurable_const) ht)

theorem row_indep_info [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    Indep (MeasurableSpace.comap (fun w : Driver k × Driver k => row i u h w.1) inferInstance)
      (info i u h μ) (μ.prod μ) := by
  have H : IndepFun (fun w : Driver k × Driver k => row i u h w.1) (reveal i u h)
      (μ.prod μ) := extend_indep (row_meas i u h) (rest_meas i u h) (row_meas i u h)
        (row_rest_indep i u h ha)
  rw [Indep_iff]
  rintro a b ha' ⟨c, hc, e⟩
  rw [measure_congr (Filter.EventuallyEqSet.inter (show a =ᵐ[μ.prod μ] a from .rfl) e),
    measure_congr e]
  exact (Indep_iff _ _ _).mp H a c ha' hc

def replaced (w : Driver k × Driver k) : Driver k :=
  ⟨fun t => WithLp.toLp 2 fun p =>
    (rest i u h w.1 p).2 t + row i u h w.2 p t, by
    apply (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).comp
    apply continuous_pi
    intro p
    change Continuous fun t => (rest i u h w.1 p).2 t + row i u h w.2 p t
    by_cases e : p.1 = i <;> simp [rest, visible, row, target, e, window, cells] <;> fun_prop⟩

lemma replaced_apply (w : Driver k × Driver k) (p : Cell k) {t : ℝ≥0} (ht : t ≤ h) :
    replaced i u h w t p =
      if p.1 = i then w.2 (u+t) p - w.2 u p else w.1 (u+t) p - w.1 u p := by
  by_cases e : p.1 = i <;> simp [replaced, rest, visible, row, target, e, window, cells, min_eq_left ht]

def path (S : NormalMap k k) (x : V k) (w : Driver k × Driver k) : Path k :=
  S.X (S.X (x, freezeDriver u w.1) u, replaced i u h w)

lemma path_eq (S : NormalMap k k) {x : V k} (hx : x ∈ relativeBody k k)
    (w : Driver k × Driver k) :
    path i u h S x w = S.X (S.X (x,w.1) u, replaced i u h w) := by
  unfold path
  rw [(S.causal x hx (freezeDriver u w.1) w.1 u
    (fun t ht => by simp [freezeDriver, min_eq_left ht.2])).1]

theorem path_meas (μ : Measure (Driver k)) (S : NormalMap k k) (x : V k) :
    Measurable[info i u h μ] (path i u h S x) := by
  have m : Measurable[info i u h μ] (reveal i u h) :=
    (Measurable.of_comap_le le_rfl).mono le_eventuallyMeasurableSpace le_rfl
  let : MeasurableSpace (Driver k × Driver k) := info i u h μ
  have m1 : Measurable[info i u h μ] (fun w : Driver k × Driver k => freezeDriver u w.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have mp (p : Cell k) : Measurable[info i u h μ]
        (fun w : Driver k × Driver k => w.1 (min t u) p) :=
      (measurable_pi_apply t).comp (((measurable_pi_apply p).comp m.fst).fst)
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ) |>.measurable).comp (Measurable.of_eval mp)
  have m2 : Measurable[info i u h μ] (replaced i u h) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ) |>.measurable).comp (Measurable.of_eval fun p =>
      ((measurable_pi_apply t).comp (((measurable_pi_apply p).comp m.fst).snd)).add
        ((measurable_pi_apply t).comp ((measurable_pi_apply p).comp m.snd)))
  have me := (show Continuous (fun b : Path k => b u) by fun_prop).measurable
  exact S.measurable.comp ((me.comp (S.measurable.comp
    ((measurable_const (a := x)).prodMk m1))).prodMk m2)

def threshold (k : ℕ) : ℝ := (k : ℝ) ^ (3 / 2 : ℝ)

private lemma threshold_large :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ threshold k ∧ 8 * (k : ℝ) * h ≤ threshold k := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max 1 (8 * (h : ℝ)))),
    eventually_gt_atTop 0] with k hk hk0
  have he : threshold k = (k : ℝ) * (k : ℝ) ^ (1/2:ℝ) := by
    rw [threshold, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  rw [he]
  obtain ⟨ha,hb⟩ := max_le_iff.mp (show max 1 (8 * (h:ℝ)) ≤ (k:ℝ) ^ (1/2:ℝ) from hk)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

private lemma tail_le (hh : 0 < h) {b : ℝ} (hk : 0 < k)
    (hl : (k : ℝ) ≤ b) (hb : 8 * (k : ℝ) * h ≤ b) :
    -(b - 4 * (k : ℝ) * h)^2 / (32 * h * b) ≤ -(1 / (128 * (h : ℝ))) * k := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hl
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl hb'.le,
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ b/2)
      (by linarith : b/2 ≤ b - 4 * (k:ℝ) * h) 2]

/-- No joint independence across windows is needed for this step. -/
theorem simultaneous {Start Ω J : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, Fintype (J n)] (P : (n : ℕ) → Start n → Measure (Ω n))
    (U : (n : ℕ) → Start n → J n → ℝ≥0 → Ω n → ℝ)
    (hh : 0 < h) {C : ℝ} (hc : 0 ≤ C)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n : ℝ)^2)
    (tail : ∀ᶠ n : ℕ in atTop, ∀ x j, 4 * (n : ℝ) * h < threshold n →
      P n x {ω | ∃ t ≤ h, threshold n < U n x j t ω} ≤ ENNReal.ofReal
        (Real.exp (-(threshold n - 4 * (n : ℝ) * h)^2 / (32 * h * threshold n)))) :
    HighProb P (fun n x => {ω | ∀ j, ∀ t ≤ h, U n x j t ω ≤ threshold n}) := by
  let c := 1 / (128 * (h : ℝ))
  have hc' : 0 < c := by positivity
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
      (C * (n : ℝ)^2 * Real.exp (-c * n))) atTop (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r ^ (2 : ℝ) * Real.exp (-c * r)) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc'
    simpa only [Real.rpow_two, Function.comp_def, mul_assoc, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_mul C)
  intro ε hε
  filter_upwards [card, tail, threshold_large h, eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds hε)] with n hn ht hb hn0 hl x
  let F (j : J n) := {ω | ∃ t ≤ h, threshold n < U n x j t ω}
  have hf (j : J n) : P n x (F j) ≤ ENNReal.ofReal (Real.exp (-c * n)) :=
    (ht x j (by nlinarith [hb.2, show 0 < (n:ℝ) * h by positivity])).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (tail_le h hh hn0 hb.1 hb.2)))
  refine le_trans ?_ (le_of_lt hl)
  refine (measure_mono (t := ⋃ j, F j) ?_).trans ((measure_iUnion_fintype_le _ F).trans
    ((Finset.sum_le_sum fun j _ => hf j).trans ?_))
  · simp [F, subset_def]
  · rw [ENNReal.ofReal_mul (by positivity)]
    simpa [nsmul_eq_mul] using mul_le_mul_left (ENNReal.ofReal_le_ofReal hn)
      (ENNReal.ofReal (Real.exp (-c * n)))

private lemma energy_step (x y a l : E k) (hy : y ∈ V k)
    (he : y - x = «Π» k a + «Π» k l) :
    ‖y‖^2 - ‖x‖^2 ≤ 2 * ⟪x,a⟫ + ‖a‖^2 + 2 * ⟪y,l⟫ := by
  have hi := congrArg (fun z => ⟪y,z⟫) he
  simp only [inner_sub_right, inner_add_right, ← proj_symmetric,
    show «Π» k y = y from Submodule.starProjection_eq_self_iff.mpr hy,
    real_inner_self_eq_norm_sq] at hi
  have h := sq_nonneg ‖y - (x+a)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right] at h
  linarith

variable (S : NormalMap k k) (x : V k)

def delta (t : ℝ≥0) (w : Pair k) : E k :=
  (S.X (x,w.1) (u+t)).val - (path i u h S x w t).val

lemma delta_cont (w : Pair k) : Continuous (delta i u h S x · w) := by
  unfold delta
  fun_prop

lemma delta_zero (hx : x ∈ relativeBody k k) (w : Pair k) : delta i u h S x 0 w = 0 := by
  rw [delta, path_eq i u h S hx, add_zero,
    (S.normal (_,_) ((S.normal (x,w.1) hx).inside u)).initial]
  simp

def freeze (t : ℝ≥0) (w : Pair k) : Pair k := (freezeDriver t w.1, freezeDriver t w.2)

lemma delta_meas (hx : x ∈ relativeBody k k) (t : ℝ≥0) : Measurable (delta i u h S x t) := by
  have mr : Measurable (replaced i u h) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).measurable.comp (Measurable.of_eval fun p =>
      ((measurable_pi_apply s).comp (((measurable_pi_apply p).comp
        ((rest_meas i u h).comp measurable_fst)).snd)).add
      ((measurable_pi_apply s).comp ((measurable_pi_apply p).comp
        ((row_meas i u h).comp measurable_snd))))
  have me (s) := (show Continuous (fun b : Path k => b s) by fun_prop).measurable
  have my : Measurable (fun w : Pair k => S.X (x,w.1)) := S.measurable.comp ((measurable_const (a := x)).prodMk (measurable_fst (β := Driver k)))
  have mz := S.measurable.comp (((me u).comp my).prodMk mr)
  unfold delta
  simp_rw [path_eq i u h S hx]
  exact (measurable_subtype_coe.comp ((me (u+t)).comp my)).sub
    (measurable_subtype_coe.comp ((me t).comp mz))

omit i h S x in
theorem freeze_measurable (r : ℝ≥0) : Measurable (freeze (k := k) r) := by
  have m : Measurable (freezeDriver (k := k) r) :=
    (freezeDriver_measurable k r).mono ((driverFiltration k).le r) le_rfl
  exact (m.comp measurable_fst).prodMk (m.comp measurable_snd)

/-- The difference at time `t` of the window only depends on both samples up to `u + t`. -/
theorem delta_freeze (hx : x ∈ relativeBody k k) {t r : ℝ≥0} (hr : u + t ≤ r) (w : Pair k) :
    delta i u h S x t (freeze r w) = delta i u h S x t w := by
  have hy (s : ℝ≥0) (hs : s ≤ u+t) :
      S.X (x,(freeze r w).1) s = S.X (x,w.1) s :=
    (S.causal x hx _ _ s fun q hq => by
      simp [freeze, freezeDriver, min_eq_left ((hq.2.trans hs).trans hr)]).1
  simp only [delta, path_eq i u h S hx]
  rw [hy _ le_rfl, hy u le_self_add]
  have er : EqOn (replaced i u h (freeze r w)) (replaced i u h w) (Icc 0 t) := by
    intro q hq
    have hl : u + min q h ≤ r := (add_le_add_right ((min_le_left _ _).trans hq.2) _).trans hr
    have hu : u ≤ r := le_self_add.trans hr
    ext p
    by_cases e : p.1 = i <;> simp [replaced,rest,row,visible,target,cells,window,freeze,
      freezeDriver,e,min_eq_left hl,min_eq_left hu]
  rw [(S.causal _ ((S.normal (x,w.1) hx).inside u) _ _ t er).1]

/-- Difference of the two driving increments over a piece of the window. -/
def diffInc (s t : ℝ≥0) (w : Pair k) : E k := WithLp.toLp 2 fun p =>
  if p.1 = i then (w.1 (u+t) p - w.1 (u+s) p) - (w.2 (u+t) p - w.2 (u+s) p) else 0

lemma diffInc_eq (w : Pair k) {s t : ℝ≥0} (hs : s ≤ h) (ht : t ≤ h) :
    (increments w.1 u t - replaced i u h w t) - (increments w.1 u s - replaced i u h w s) =
      diffInc i u s t w := by
  ext p
  simp only [PiLp.sub_apply, replaced_apply i u h w p hs, replaced_apply i u h w p ht, diffInc,
    increments, ContinuousMap.coe_mk]
  split_ifs <;> ring

omit h S x in
lemma diffInc_meas (s t : ℝ≥0) : Measurable (diffInc i u s t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Cell k => ℝ)).measurable.comp (Measurable.of_eval fun p => ?_)
  have m1 (r) : Measurable (fun w : Pair k => w.1 r p) :=
    (driver_eval_measurable r p).comp measurable_fst
  have m2 (r) : Measurable (fun w : Pair k => w.2 r p) :=
    (driver_eval_measurable r p).comp measurable_snd
  by_cases e : p.1 = i
  · simp only [e, ite_true]
    exact ((m1 _).sub (m1 _)).sub ((m2 _).sub (m2 _))
  · simp only [e, ite_false]
    exact measurable_const

omit h S x in
lemma diffInc_freeze {s t r : ℝ≥0} (hs : u + s ≤ r) (ht : u + t ≤ r) (w : Pair k) :
    diffInc i u s t (freeze r w) = diffInc i u s t w := by
  simp [diffInc, freeze, freezeDriver, min_eq_left hs, min_eq_left ht]

section Drift
variable (b : ℝ) (δ : ℝ≥0)

/-- The squared distance has stayed below `b` up to grid index `j`. -/
def running (j : ℕ) : Set (Pair k) := {w | ∀ l ≤ j, ‖delta i u h S x (l*δ) w‖^2 ≤ b}

/-- Left-point sums of the noise, switched off once the squared distance exceeds `b`. -/
def drift (n : ℕ) (w : Pair k) : ℝ := ∑ j ∈ Finset.range n,
  (running i u h S x b δ j).indicator
    (fun w => 2 * ⟪delta i u h S x (j*δ) w, diffInc i u (j*δ) ((j+1 : ℕ)*δ) w⟫) w

variable {b δ}

lemma running_meas (hx : x ∈ relativeBody k k) (j : ℕ) :
    MeasurableSet (running i u h S x b δ j) := by
  have e : running i u h S x b δ j = ⋂ l ∈ Finset.range (j+1),
      {w | ‖delta i u h S x (l*δ) w‖^2 ≤ b} := by
    ext w; simp [running]
  rw [e]
  exact Finset.measurableSet_biInter _ fun l _ =>
    measurableSet_le ((delta_meas i u h S x hx _).norm.pow_const 2) measurable_const

lemma drift_meas (hx : x ∈ relativeBody k k) (n : ℕ) : Measurable (drift i u h S x b δ n) := by
  unfold drift
  exact Finset.measurable_fun_sum _ fun j _ => (((delta_meas i u h S x hx _).inner
    (diffInc_meas i u _ _)).const_mul 2).indicator (running_meas i u h S x hx j)

lemma running_freeze (hx : x ∈ relativeBody k k) (j : ℕ) (w : Pair k) :
    freeze (u + j*δ) w ∈ running i u h S x b δ j ↔ w ∈ running i u h S x b δ j := by
  simp only [running, mem_ofPred_eq]
  refine forall₂_congr fun l hl => ?_
  rw [delta_freeze i u h S x hx (by gcongr)]

lemma drift_freeze (hx : x ∈ relativeBody k k) (n : ℕ) (w : Pair k) :
    drift i u h S x b δ n (freeze (u + n*δ) w) = drift i u h S x b δ n w := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
  have h1 : u + (j:ℝ≥0)*δ ≤ u + n*δ := by gcongr; omega
  have h2 : u + ((j+1 : ℕ):ℝ≥0)*δ ≤ u + n*δ := by gcongr
  have hr : freeze (u + n*δ) w ∈ running i u h S x b δ j ↔ w ∈ running i u h S x b δ j := by
    simp only [running, mem_ofPred_eq]
    refine forall₂_congr fun l hl => ?_
    rw [delta_freeze i u h S x hx (le_trans (by gcongr) h1)]
  by_cases hw : w ∈ running i u h S x b δ j
  · rw [indicator_of_mem hw, indicator_of_mem (hr.mpr hw), delta_freeze i u h S x hx h1,
      diffInc_freeze i u h1 h2]
  · rw [indicator_of_notMem hw, indicator_of_notMem (mt hr.mp hw)]

/-- The increments of both samples after `s`, as functions on the cells. -/
def after (s t : ℝ≥0) (w : Driver k) (p : Cell k) : ℝ := w t p - w s p

omit i u h S x in
lemma after_meas (s t : ℝ≥0) : Measurable (after (k := k) s t) :=
  Measurable.of_eval fun p => (driver_eval_measurable t p).sub (driver_eval_measurable s p)

omit i u h S x in
lemma freeze_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) {s t : ℝ≥0}
    (hst : s ≤ t) :
    IndepFun (freeze (k := k) s) (fun w => (after s t w.1, after s t w.2)) (μ.prod μ) := by
  have m : Measurable (freezeDriver (k := k) s) :=
    (freezeDriver_measurable k s).mono ((driverFiltration k).le s) le_rfl
  refine pair_indep (Q := freezeDriver s) (G := after s t) m (after_meas s t) ?_
  exact indep_of_indep_of_le_left (ha.indep_increment hst).symm (freezeDriver_measurable k s).comap_le

/-- Exponential moment of the switched-off noise sums. -/
theorem drift_exp (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) (hb : 0 ≤ b) (l : ℝ) (n : ℕ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (l * drift i u h S x b δ n w)) ∂(μ.prod μ) ≤
      ENNReal.ofReal (Real.exp (n * (8 * l^2 * δ * b))) := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    let s := u + (n:ℝ≥0)*δ
    let t := u + ((n+1 : ℕ):ℝ≥0)*δ
    have hst : s ≤ t := by unfold s t; gcongr; omega
    have hts : (t:ℝ) - s = δ := by unfold s t; push_cast; ring
    let c (q : Pair k) (p : Cell k) : ℝ :=
      if p.1 = i then 2 * l * delta i u h S x (n*δ) q p else 0
    have mc (p) : Measurable (fun q => c q p) := by
      have m := ((PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).measurable.comp
        (delta_meas i u h S x hx (n*δ))).const_mul (2*l)
      by_cases e : p.1 = i
      · simp only [c, e, ite_true]; exact m
      · simp only [c, e, ite_false]; exact measurable_const
    let R := running i u h S x b δ n
    let φ (q : Pair k) := ENNReal.ofReal (Real.exp (l * drift i u h S x b δ n q))
    let F (z : Pair k × ((Cell k → ℝ) × (Cell k → ℝ))) : ℝ :=
      ∑ p, c z.1 p * z.2.1 p + ∑ p, (-c z.1 p) * z.2.2 p
    let ψ (z : Pair k × ((Cell k → ℝ) × (Cell k → ℝ))) :=
      ENNReal.ofReal (Real.exp ((R ×ˢ univ).indicator F z))
    have hφ : Measurable φ := ((drift_meas i u h S x hx n).const_mul l).exp.ennreal_ofReal
    have mF : Measurable F := by
      have m1 (p) : Measurable fun z : Pair k × ((Cell k → ℝ) × (Cell k → ℝ)) => c z.1 p :=
        (mc p).comp measurable_fst
      unfold F
      fun_prop
    have hψ : Measurable ψ := (mF.indicator
      ((running_meas i u h S x hx n).prod MeasurableSet.univ)).exp.ennreal_ofReal
    have hK (q : Pair k) : ∫⁻ w : Pair k, ψ (q, (after s t w.1, after s t w.2)) ∂(μ.prod μ) ≤
        ENNReal.ofReal (Real.exp (8 * l^2 * δ * b)) := by
      by_cases hq : q ∈ R
      · have e (w : Pair k) : ψ (q, (after s t w.1, after s t w.2)) =
            ENNReal.ofReal (Real.exp (∑ p, c q p * (w.1 t p - w.1 s p))) *
            ENNReal.ofReal (Real.exp (∑ p, (-c q p) * (w.2 t p - w.2 s p))) := by
          have hm : (q, (after s t w.1, after s t w.2)) ∈ R ×ˢ (univ : Set ((Cell k → ℝ) × (Cell k → ℝ))) := ⟨hq, mem_univ _⟩
          simp only [ψ]
          rw [indicator_of_mem hm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          rfl
        have mm (d : Cell k → ℝ) : Measurable (fun w : Driver k =>
            ENNReal.ofReal (Real.exp (∑ p, d p * (w t p - w s p)))) := by
          have := after_meas (k := k) s t
          exact (Finset.measurable_fun_sum _ fun p _ =>
            ((measurable_pi_apply p).comp this).const_mul (d p)).exp.ennreal_ofReal
        simp_rw [e]
        rw [lintegral_prod_mul (mm _).aemeasurable (mm _).aemeasurable, increment_exp ha hst,
          increment_exp ha hst, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hts]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hc : ∑ p, c q p ^ 2 ≤ 4 * l^2 * b := by
          have hD := hq n le_rfl
          rw [PiLp.norm_sq_eq_of_L2] at hD
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4*l^2))
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Real.norm_eq_abs, sq_abs]
          by_cases e : p.1 = i
          · simp only [c, e, ite_true]; exact le_of_eq (by ring)
          · simp only [c, e, ite_false]; rw [zero_pow two_ne_zero]; positivity
        simp only [neg_sq]
        nlinarith [mul_le_mul_of_nonneg_left hc δ.coe_nonneg]
      · have e (w : Pair k) : ψ (q, (after s t w.1, after s t w.2)) = 1 := by
          have hm : (q, (after s t w.1, after s t w.2)) ∉ R ×ˢ (univ : Set ((Cell k → ℝ) × (Cell k → ℝ))) := fun hh => hq hh.1
          simp only [ψ]
          rw [indicator_of_notMem hm, Real.exp_zero, ENNReal.ofReal_one]
        simp_rw [e]
        rw [lintegral_one, measure_univ, ← ENNReal.ofReal_one]
        have h0 : 0 ≤ 8 * l^2 * δ * b := by positivity
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp h0)
    have key := lintegral_past_le (freeze_measurable s)
      (((after_meas s t).comp measurable_fst).prodMk ((after_meas s t).comp measurable_snd))
      (freeze_indep ha hst) hφ hψ hK
    have eq (w : Pair k) : ENNReal.ofReal (Real.exp (l * drift i u h S x b δ (n+1) w)) =
        φ (freeze s w) * ψ (freeze s w, (after s t w.1, after s t w.2)) := by
      simp only [φ, ψ]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, drift_freeze i u h S x hx,
        drift, Finset.sum_range_succ, ← drift, mul_add]
      congr 3
      by_cases hw : w ∈ running i u h S x b δ n
      · have hm : (freeze s w, (after s t w.1, after s t w.2)) ∈
            R ×ˢ (univ : Set ((Cell k → ℝ) × (Cell k → ℝ))) :=
          ⟨(running_freeze i u h S x hx n w).mpr hw, mem_univ _⟩
        rw [indicator_of_mem hw, indicator_of_mem hm]
        simp only [F, c]
        rw [delta_freeze i u h S x hx le_rfl, PiLp.inner_apply, ← Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases e : p.1 = i
        · simp only [diffInc, e, ite_true, after, s, t, RCLike.inner_apply, conj_trivial]; ring
        · simp [diffInc, e]
      · have hm : (freeze s w, (after s t w.1, after s t w.2)) ∉
            R ×ˢ (univ : Set ((Cell k → ℝ) × (Cell k → ℝ))) :=
          fun hh => hw ((running_freeze i u h S x hx n w).mp hh.1)
        rw [indicator_of_notMem hw, indicator_of_notMem hm, mul_zero]
    have hφ' : ∫⁻ w, φ (freeze s w) ∂(μ.prod μ) ≤
        ENNReal.ofReal (Real.exp (n * (8 * l^2 * δ * b))) := by
      simp only [φ, s, drift_freeze i u h S x hx]
      exact ih
    simp_rw [eq]
    refine key.trans ((mul_le_mul_left hφ' _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    push_cast
    ring_nf

end Drift


section Quadratic
variable (δ : ℝ≥0)

/-- One squared increment of the difference of the two drivers. -/
def square (j : ℕ) (w : Pair k) : ℝ := ‖diffInc i u (j*δ) ((j+1 : ℕ)*δ) w‖^2

omit h S x in
lemma square_eq (j : ℕ) (w : Pair k) : square i u δ j w =
    ∑ c, (after (u + j*δ) (u + (j+1 : ℕ)*δ) w.1 (i,c) -
      after (u + j*δ) (u + (j+1 : ℕ)*δ) w.2 (i,c))^2 := by
  rw [square, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [diffInc, after]
  · intro r _ hr
    simp [diffInc, hr]
  · simp

omit h S x in
lemma square_meas (j : ℕ) : Measurable (square i u δ j) :=
  (diffInc_meas i u _ _).norm.pow_const 2

omit i u h S x in
private lemma grid_step (u δ : ℝ≥0) (j : ℕ) : u + (j:ℝ≥0)*δ ≤ u + ((j+1 : ℕ):ℝ≥0)*δ := by
  gcongr
  exact Nat.le_succ j

omit i u h S x in
private lemma grid_diff (u δ : ℝ≥0) (j : ℕ) :
    ((u + ((j+1 : ℕ):ℝ≥0)*δ : ℝ≥0) : ℝ) - ((u + (j:ℝ≥0)*δ : ℝ≥0) : ℝ) = δ := by
  push_cast
  ring

omit h S x in
lemma square_mean [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) (j : ℕ) :
    ∫ w, square i u δ j w ∂(μ.prod μ) = 4 * k * δ := by
  let G : Driver k → Cell k → ℝ := after (u + j*δ) (u + (j+1 : ℕ)*δ)
  have h2 (p) : MemLp (fun w => G w p) 2 μ := ha.increment_memLp _ _ p (by simp)
  have a1 (p) : MemLp (fun w : Pair k => G w.1 p) 2 (μ.prod μ) :=
    (h2 p).comp_measurePreserving measurePreserving_fst
  have a2 (p) : MemLp (fun w : Pair k => G w.2 p) 2 (μ.prod μ) :=
    (h2 p).comp_measurePreserving measurePreserving_snd
  have m0 (p) : ∫ w, G w p ∂μ = 0 := ha.increment_mean _ _ p
  have m2 (p) : ∫ w, G w p ^ 2 ∂μ = 2 * δ := by
    have := ha.increment_mul (grid_step u δ j) p p
    rw [grid_diff] at this
    simp only [ite_true] at this
    simp only [sq]
    exact this
  have one (p) : ∫ w : Pair k, (G w.1 p - G w.2 p)^2 ∂(μ.prod μ) = 4 * δ := by
    have e : (fun w : Pair k => (G w.1 p - G w.2 p)^2) = fun w =>
        (G w.1 p ^ 2 + G w.2 p ^ 2) - 2 * (G w.1 p * G w.2 p) := by funext w; ring
    have i12 : Integrable (fun w : Pair k => 2 * (G w.1 p * G w.2 p)) (μ.prod μ) :=
      ((a1 p).integrable_mul (a2 p)).const_mul 2
    have ia : Integrable (fun w : Pair k => G w.1 p ^ 2 + G w.2 p ^ 2) (μ.prod μ) :=
      (a1 p).integrable_sq.add (a2 p).integrable_sq
    rw [e, integral_sub ia i12,
      integral_add (a1 p).integrable_sq (a2 p).integrable_sq, integral_const_mul,
      integral_prod_mul (fun w => G w p) (fun w => G w p), m0,
      integral_fun_fst (μ := μ) (ν := μ) (fun w => G w p ^ 2),
      integral_fun_snd (μ := μ) (ν := μ) (fun w => G w p ^ 2), m2]
    simp
    ring
  have is (c : Fin k) : Integrable (fun w : Pair k => (G w.1 (i,c) - G w.2 (i,c))^2) (μ.prod μ) :=
    ((a1 (i,c)).sub (a2 (i,c))).integrable_sq
  simp only [square_eq]
  change ∫ w : Pair k, ∑ c, (G w.1 (i,c) - G w.2 (i,c))^2 ∂(μ.prod μ) = _
  rw [integral_finsetSum _ fun c _ => is c]
  simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Crude constant for the fourth moments. -/
def fourth (k : ℕ) : ℝ := k * (k * (64 * ∫ x, x ^ 4 ∂gaussianReal 0 1))

omit h S x in
lemma square_sq [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) (j : ℕ) :
    MemLp (square i u δ j) 2 (μ.prod μ) ∧
      ∫ w, square i u δ j w ^ 2 ∂(μ.prod μ) ≤ fourth k * δ^2 := by
  let G : Driver k → Cell k → ℝ := after (u + j*δ) (u + (j+1 : ℕ)*δ)
  have h4 (p) : Integrable (fun w => G w p ^ 4) μ := by
    have := (ha.increment_memLp (u + j*δ) (u + (j+1 : ℕ)*δ) p (r := 4) (by simp)).integrable_norm_pow
      (by norm_num)
    refine this.congr (ae_of_all _ fun w => ?_)
    change |_| ^ 4 = _
    exact Even.pow_abs (by decide) _
  have i4 (p) : ∫ w, G w p ^ 4 ∂μ = 4 * (δ:ℝ)^2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
    have := ha.increment_fourth (grid_step u δ j) p
    rwa [grid_diff] at this
  have b1 (p) : Integrable (fun w : Pair k => G w.1 p ^ 4) (μ.prod μ) :=
    measurePreserving_fst.integrable_comp_of_integrable (h4 p)
  have b2 (p) : Integrable (fun w : Pair k => G w.2 p ^ 4) (μ.prod μ) :=
    measurePreserving_snd.integrable_comp_of_integrable (h4 p)
  have hS : Integrable (fun w : Pair k => (k:ℝ) * ∑ c, 8 * (G w.1 (i,c) ^ 4 + G w.2 (i,c) ^ 4))
      (μ.prod μ) :=
    (integrable_finsetSum _ fun c _ => ((b1 _).add (b2 _)).const_mul 8).const_mul _
  have hle (w : Pair k) : square i u δ j w ^ 2 ≤
      (k:ℝ) * ∑ c, 8 * (G w.1 (i,c) ^ 4 + G w.2 (i,c) ^ 4) := by
    rw [square_eq]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (Nat.cast_nonneg k)
    change ((G w.1 (i,c) - G w.2 (i,c))^2)^2 ≤ _
    generalize G w.1 (i,c) = a
    generalize G w.2 (i,c) = d
    nlinarith [sq_nonneg ((a+d)^2), sq_nonneg (a^2-d^2), sq_nonneg (a+d), sq_nonneg (a-d),
      mul_nonneg (sq_nonneg (a+d)) (sq_nonneg (a-d)), sq_nonneg (a*d),
      mul_nonneg (sq_nonneg (a+d)) (add_nonneg (sq_nonneg a) (sq_nonneg d))]
  have hsq : Integrable (fun w => square i u δ j w ^ 2) (μ.prod μ) :=
    hS.mono' ((square_meas i u δ j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle w)
  refine ⟨(memLp_two_iff_integrable_sq (square_meas i u δ j).aestronglyMeasurable).mpr hsq,
    (integral_mono hsq hS hle).trans_eq ?_⟩
  have ib (c : Fin k) : Integrable (fun w : Pair k => 8 * (G w.1 (i,c) ^ 4 + G w.2 (i,c) ^ 4))
      (μ.prod μ) := ((b1 _).add (b2 _)).const_mul 8
  rw [integral_const_mul, integral_finsetSum _ fun c _ => ib c]
  have one (c) : ∫ w : Pair k, 8 * (G w.1 (i,c) ^ 4 + G w.2 (i,c) ^ 4) ∂(μ.prod μ) =
      64 * (δ:ℝ)^2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
    rw [integral_const_mul, integral_add (b1 _) (b2 _),
      integral_fun_fst (μ := μ) (ν := μ) (fun w => G w (i,c) ^ 4),
      integral_fun_snd (μ := μ) (ν := μ) (fun w => G w (i,c) ^ 4), i4]
    simp
    ring
  simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, fourth]
  ring

omit h S x in
lemma square_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) {l j : ℕ}
    (hlj : l < j) : IndepFun (square i u δ l) (square i u δ j) (μ.prod μ) := by
  have h0 := freeze_indep ha (grid_step u δ j)
  have hf : Measurable fun g : (Cell k → ℝ) × (Cell k → ℝ) => ∑ c, (g.1 (i,c) - g.2 (i,c))^2 := by
    fun_prop
  have := h0.comp (square_meas i u δ l) hf
  convert this using 1
  · funext w
    have h1 : u + (l:ℝ≥0)*δ ≤ u + j*δ := by gcongr
    have h2 : u + ((l+1 : ℕ):ℝ≥0)*δ ≤ u + j*δ := by gcongr; omega
    simp only [Function.comp_apply, square]
    rw [diffInc_freeze i u h1 h2]
  · funext w
    rw [square_eq]
    rfl

omit h S x in
/-- Chebyshev for the quadratic variation of the replaced row. -/
theorem square_tail [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) (n : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    μ.prod μ {w | 4 * k * (n * δ) + ε ≤ ∑ j ∈ Finset.range n, square i u δ j w} ≤
      ENNReal.ofReal (n * (fourth k * δ^2) / ε^2) := by
  have hL (j) := (square_sq i u δ ha j).1
  have hSL : MemLp (∑ j ∈ Finset.range n, square i u δ j) 2 (μ.prod μ) :=
    memLp_finsetSum' _ fun j _ => hL j
  have hv : Var[∑ j ∈ Finset.range n, square i u δ j; μ.prod μ] ≤ n * (fourth k * δ^2) := by
    rw [IndepFun.variance_sum (fun j _ => hL j) (fun a _ b _ hab => by
      rcases lt_or_gt_of_ne hab with hab | hab
      · exact square_indep i u δ ha hab
      · exact (square_indep i u δ ha hab).symm)]
    refine (Finset.sum_le_sum (g := fun _ => fourth k * (δ:ℝ)^2) fun j _ => ?_).trans_eq (by simp)
    exact (variance_le_expectation_sq (hL j).aestronglyMeasurable).trans (square_sq i u δ ha j).2
  have hm : ∫ w, (∑ j ∈ Finset.range n, square i u δ j) w ∂(μ.prod μ) = 4 * k * (n * δ) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (hL j).integrable one_le_two]
    simp only [square_mean i u δ ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine (measure_mono fun w hw => ?_).trans ((meas_ge_le_variance_div_sq hSL he).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  simp only [mem_ofPred_eq] at hw ⊢
  rw [hm, Finset.sum_apply]
  exact le_trans (by linarith) (le_abs_self _)

end Quadratic

section Push

/-- Right-point sums of a function against a push that is flat away from its zeros. -/
private theorem push_zero {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Monotone g)
    (hflat : ∀ s t, s ≤ t → (∀ u ∈ Ioc s t, f u ≠ 0) → g t = g s) (T : ℝ≥0) :
    Tendsto (fun m => ∑ j ∈ Finset.range (2^m), |f ((j+1 : ℕ) * mesh T m)| *
      (g ((j+1 : ℕ) * mesh T m) - g (j * mesh T m))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := g T - g 0
  have hb : 0 ≤ b := sub_nonneg.mpr (hg bot_le)
  let a := ε / (b + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hf.continuousOn) a ha
  have ht : Tendsto (fun m => (mesh T m : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr (mesh_tendsto T)
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
  have hstep (j : ℕ) : (j:ℝ≥0) * mesh T m ≤ (j+1 : ℕ) * mesh T m := by
    gcongr; exact Nat.le_succ j
  have hT : ((2^m : ℕ) : ℝ≥0) * mesh T m = T := by unfold mesh; push_cast; field_simp
  have hle {j : ℕ} (hj : j ≤ 2^m) : (j:ℝ≥0) * mesh T m ≤ T := by
    refine le_trans ?_ hT.le
    gcongr
  have hnn : 0 ≤ ∑ j ∈ Finset.range (2^m), |f ((j+1 : ℕ) * mesh T m)| *
      (g ((j+1 : ℕ) * mesh T m) - g (j * mesh T m)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hg (hstep j)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc
    _ ≤ ∑ j ∈ Finset.range (2^m), a * (g ((j+1 : ℕ) * mesh T m) - g (j * mesh T m)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j + 1 ≤ 2^m := Finset.mem_range.mp hj
      by_cases he : g ((j+1 : ℕ) * mesh T m) = g (j * mesh T m)
      · rw [he, sub_self, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hg (hstep j)))
      have hx := mt (hflat _ _ (hstep j)) he
      push Not at hx
      obtain ⟨u, hu, hz⟩ := hx
      have hd : dist (((j+1 : ℕ):ℝ≥0) * mesh T m) u < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2))]
        refine lt_of_le_of_lt ?_ hm
        have := NNReal.coe_le_coe.mpr hu.1.le
        push_cast at this ⊢
        linarith
      have hm := hmod _ ⟨bot_le, hle hj'⟩ u ⟨bot_le, hu.2.trans (hle hj')⟩ hd
      rw [Real.dist_eq, hz, sub_zero] at hm
      exact hm.le
    _ = a * b := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => g (j * mesh T m)), hT]
      simp [b]
    _ < ε := by
      have he : a * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith

/-- Every partial sum of the reflection terms is at most one error that tends to zero. The
cross terms are nonpositive and each self term vanishes by flatness. -/
theorem reflection_partial {a : ℝ} {w v : Driver k} {X Y : Path k} {L M : ℝ≥0 → E k}
    (hx : Regulates a w X L) (hy : Regulates a v Y M) (T : ℝ≥0) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ m, ∀ n : ℕ, n ≤ 2^m → (∑ j ∈ Finset.range n,
      ⟪(X ((j+1 : ℕ) * mesh T m)).val - (Y ((j+1 : ℕ) * mesh T m)).val,
        (L ((j+1 : ℕ) * mesh T m) - M ((j+1 : ℕ) * mesh T m)) -
          (L (j * mesh T m) - M (j * mesh T m))⟫) ≤ B m := by
  let f (p : Cell k) (t : ℝ≥0) := translate a (X t) p
  let g (p : Cell k) (t : ℝ≥0) := translate a (Y t) p
  let A (m j : ℕ) (p : Cell k) : ℝ :=
    |f p ((j+1 : ℕ) * mesh T m)| * (L ((j+1 : ℕ) * mesh T m) p - L (j * mesh T m) p) +
    |g p ((j+1 : ℕ) * mesh T m)| * (M ((j+1 : ℕ) * mesh T m) p - M (j * mesh T m) p)
  have hstep (m j : ℕ) : (j:ℝ≥0) * mesh T m ≤ (j+1 : ℕ) * mesh T m := by
    gcongr; exact Nat.le_succ j
  have hA (m j p) : 0 ≤ A m j p := add_nonneg
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.mono p (hstep m j))))
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hy.mono p (hstep m j))))
  refine ⟨fun m => ∑ p, ∑ j ∈ Finset.range (2^m), A m j p, ?_, fun m n hn => ?_⟩
  · have H (p : Cell k) := (push_zero (f := f p)
      (by unfold f translate; fun_prop) (hx.mono p) (hx.flat p) T).add
        (push_zero (f := g p) (by unfold g translate; fun_prop) (hy.mono p) (hy.flat p) T)
    simpa [A, Finset.sum_add_distrib] using
      tendsto_finsetSum (Finset.univ : Finset (Cell k)) fun p _ => H p
  · dsimp only
    rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hn) fun j _ _ => Finset.sum_nonneg fun p _ => hA m j p)
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [PiLp.inner_apply, Real.inner_apply]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp (t : ℝ≥0) : (X t).val p - (Y t).val p = f p t - g p t := by simp [f,g,translate]
    simp only [PiLp.sub_apply, hp, A]
    have f0 (t : ℝ≥0) : 0 ≤ f p t := (hx.inside _).1 p
    have g0 (t : ℝ≥0) : 0 ≤ g p t := (hy.inside _).1 p
    rw [abs_of_nonneg (f0 _), abs_of_nonneg (g0 _)]
    have h1 := mul_nonneg (f0 ((j+1 : ℕ) * mesh T m)) (sub_nonneg.mpr (hy.mono p (hstep m j)))
    have h2 := mul_nonneg (g0 ((j+1 : ℕ) * mesh T m)) (sub_nonneg.mpr (hx.mono p (hstep m j)))
    dsimp only at h1 h2
    nlinarith

end Push

/-- The noise part of the energy after `n` steps of mesh `δ`. -/
def noisePart (δ : ℝ≥0) (n : ℕ) (w : Pair k) : ℝ := ∑ j ∈ Finset.range n,
  (2 * ⟪delta i u h S x (j*δ) w, diffInc i u (j*δ) ((j+1 : ℕ)*δ) w⟫ + square i u δ j w)

/-- Discrete energy comparison along all dyadic grids, at every grid index. The discarded square
absorbs the projection. -/
theorem grid_bound (hx : x ∈ relativeBody k k) (w : Pair k) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧ ∀ m, ∀ n : ℕ, n ≤ 2^m →
      ‖delta i u h S x (n * mesh h m) w‖^2 ≤ noisePart i u h S x (mesh h m) n w + B m := by
  let X := tailPath (S.X (x,w.1)) u
  let Y := path i u h S x w
  let L := fun t : ℝ≥0 => S.L (x,w.1) (u+t : ℝ≥0)
  let M := fun t : ℝ≥0 => S.L (S.X (x,w.1) u,replaced i u h w) t
  have hX : Regulates k (increments w.1 u) X L := (S.regulates hx w.1).shift u
  have hY : Regulates k (replaced i u h w) Y M := by
    unfold Y
    rw [path_eq i u h S hx]
    exact S.regulates ((S.normal (x,w.1) hx).inside u) _
  let D := fun t => delta i u h S x t w
  let F := fun t => L t - M t
  have step (s t : ℝ≥0) (hs : s ≤ h) (ht' : t ≤ h) :
      ‖D t‖^2 - ‖D s‖^2 ≤ 2 * ⟪D s, diffInc i u s t w⟫ + ‖diffInc i u s t w‖^2 +
        2 * ⟪D t, F t - F s⟫ := by
    rw [← diffInc_eq i u h w hs ht']
    apply energy_step _ _ _ _ ((V k).sub_mem (X t).property (Y t).property)
    change ((X t).val - (Y t).val) - ((X s).val - (Y s).val) = _
    rw [sub_sub_sub_comm, hX.inc, hY.inc]
    simp only [F,map_sub]
    abel
  obtain ⟨B, hB, hb⟩ := reflection_partial hX hY h
  refine ⟨fun m => 2 * B m, by simpa using hB.const_mul 2, fun m n hn => ?_⟩
  have hT : ((2^m : ℕ) : ℝ≥0) * mesh h m = h := by unfold mesh; push_cast; field_simp
  have hle {j : ℕ} (hj : j ≤ 2^m) : (j:ℝ≥0) * mesh h m ≤ h := by
    refine le_trans ?_ hT.le
    gcongr
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j hj =>
    step (j * mesh h m) ((j+1 : ℕ) * mesh h m)
      (hle ((Finset.mem_range.mp hj).le.trans hn))
      (hle ((Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hn))
  rw [Finset.sum_range_sub (fun j : ℕ => ‖D (j * mesh h m)‖^2), Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  have h0 : D ((0:ℕ) * mesh h m) = 0 := by simp [D, delta_zero i u h S x hx]
  rw [h0, norm_zero] at hs
  have := hb m n hn
  change ‖D (n * mesh h m)‖^2 ≤ _
  have e : noisePart i u h S x (mesh h m) n w = ∑ j ∈ Finset.range n,
      (2 * ⟪D (j * mesh h m), diffInc i u (j * mesh h m) ((j+1 : ℕ) * mesh h m) w⟫ +
        ‖diffInc i u (j * mesh h m) ((j+1 : ℕ) * mesh h m) w‖^2) := rfl
  rw [e]
  have hb' : (∑ j ∈ Finset.range n, ⟪D ((j+1 : ℕ) * mesh h m),
      F ((j+1 : ℕ) * mesh h m) - F (j * mesh h m)⟫) ≤ B m := this
  linarith

lemma noisePart_meas (hx : x ∈ relativeBody k k) (δ : ℝ≥0) (n : ℕ) :
    Measurable (noisePart i u h S x δ n) := by
  unfold noisePart
  exact Finset.measurable_fun_sum _ fun j _ => (((delta_meas i u h S x hx _).inner
    (diffInc_meas i u _ _)).const_mul 2).add (square_meas i u δ j)

/-- Tail of the switched-off noise at the end of the window. -/
theorem drift_tail (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) {b z : ℝ} (hh : 0 < h) (hb : 0 < b) (hz : 0 < z) {δ : ℝ≥0}
    {n : ℕ} (hn : (n:ℝ≥0) * δ = h) :
    μ.prod μ {w | z ≤ drift i u h S x b δ n w} ≤
      ENNReal.ofReal (Real.exp (-z^2 / (32 * h * b))) := by
  let l := z / (16 * h * b)
  have hl : 0 < l := by unfold l; positivity
  have hm : Measurable fun w => ENNReal.ofReal (Real.exp (l * drift i u h S x b δ n w)) :=
    ((drift_meas i u h S x hx n).const_mul l).exp.ennreal_ofReal
  have h1 := mul_meas_ge_le_lintegral (μ := μ.prod μ) hm (ENNReal.ofReal (Real.exp (l * z)))
  have h2 := h1.trans (drift_exp i u h S x hx ha hb.le l n)
  have hs : {w | z ≤ drift i u h S x b δ n w} ⊆ {w | ENNReal.ofReal (Real.exp (l * z)) ≤
      ENNReal.ofReal (Real.exp (l * drift i u h S x b δ n w))} := fun w hw =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hl.le))
  refine (measure_mono hs).trans ?_
  have hc : ENNReal.ofReal (Real.exp (l * z)) ≠ 0 := by simp [Real.exp_pos]
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl hc) (.inl ENNReal.ofReal_ne_top)] at h2
  refine h2.trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  congr 2
  have hn' : (n:ℝ) * δ = h := by exact_mod_cast congrArg NNReal.toReal hn
  rw [show (n:ℝ) * (8 * l^2 * δ * b) = 8 * l^2 * (n*δ) * b by ring, hn']
  have : (0:ℝ) < h := hh
  unfold l
  field_simp
  ring

/-- The tail of Lemma `lem:copy` for one copy, with the constant of the paper. -/
theorem copy_tail (hx : x ∈ relativeBody k k) [IsProbabilityMeasure μ]
    (ha : RawBM μ (fun t w => w t)) {b : ℝ} (hh : 0 < h) (hb : 4 * (k : ℝ) * h < b) :
    μ.prod μ {w | ∃ t ≤ h, b < ‖delta i u h S x t w‖^2} ≤
      ENNReal.ofReal (Real.exp (-(b - 4 * (k : ℝ) * h)^2 / (32 * h * b))) := by
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb
  let z := b - 4 * (k:ℝ) * h
  have hz : 0 < z := sub_pos.mpr hb
  let U := fun (t : ℝ≥0) (w : Pair k) => ‖delta i u h S x t w‖^2
  have hUc (w : Pair k) : Continuous (U · w) := (delta_cont i u h S x w).norm.pow 2
  have hUm (t : ℝ≥0) : Measurable (U t) := (delta_meas i u h S x hx t).norm.pow_const 2
  have hT (m : ℕ) : ((2^m : ℕ) : ℝ≥0) * mesh h m = h := by unfold mesh; push_cast; field_simp
  let Em (m : ℕ) : Set (Pair k) := {w | ∃ j : ℕ, j ≤ 2^m ∧ b < U (j * mesh h m) w}
  -- one fixed grid is contained in all finer ones
  have hEm : Monotone Em := by
    refine monotone_nat_of_le_succ fun m w => ?_
    rintro ⟨j, hj, hw⟩
    refine ⟨2*j, by rw [pow_succ]; omega, ?_⟩
    have : ((2*j : ℕ):ℝ≥0) * mesh h (m+1) = j * mesh h m := by
      unfold mesh; rw [pow_succ]; push_cast; field_simp
    rwa [this]
  have hU : {w | ∃ t ≤ h, b < U t w} ⊆ ⋃ m, Em m := by
    rintro w ⟨t, ht, hw⟩
    let q : ℕ → ℝ≥0 := fun m => (⌊t / mesh h m⌋₊ : ℝ≥0) * mesh h m
    have hmp (m) : 0 < mesh h m := by unfold mesh; positivity
    have hq1 (m) : q m ≤ t := (le_div_iff₀ (hmp m)).mp (Nat.floor_le (by positivity))
    have hq2 (m) : t ≤ q m + mesh h m := by
      have := ((div_lt_iff₀ (hmp m)).mp (Nat.lt_floor_add_one (t / mesh h m))).le
      rwa [add_mul, one_mul] at this
    have hq : Tendsto q atTop (𝓝 t) := by
      have hl : Tendsto (fun m => t - mesh h m) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub (mesh_tendsto h)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun m => tsub_le_iff_right.mpr (hq2 m)) hq1
    obtain ⟨m, hm⟩ := (((hUc w).tendsto t).comp hq |>.eventually (lt_mem_nhds hw)).exists
    refine mem_iUnion.mpr ⟨m, ⌊t / mesh h m⌋₊, ?_, hm⟩
    refine Nat.floor_le_of_le ((div_le_iff₀ (hmp m)).mpr ?_)
    rw [hT]
    exact ht
  -- the three sources of a large value on a fine grid
  have hthree {ε : ℝ} (he : 0 < ε) (hez : 2*ε < z) (m₀ : ℕ) :
      μ.prod μ (Em m₀) ≤ ENNReal.ofReal (Real.exp (-(z - 2*ε)^2 / (32 * h * b))) := by
    let A (m : ℕ) : Set (Pair k) := {w | z - 2*ε ≤ drift i u h S x b (mesh h m) (2^m) w}
    let Q (m : ℕ) : Set (Pair k) := {w | 4 * k * ((2^m : ℕ) * mesh h m) + ε ≤
      ∑ j ∈ Finset.range (2^m), square i u (mesh h m) j w}
    let R (m : ℕ) : Set (Pair k) := {w | ∃ n : ℕ, n ≤ 2^m ∧
      noisePart i u h S x (mesh h m) n w + ε < U (n * mesh h m) w}
    have hR : Tendsto (fun m => μ.prod μ (R m)) atTop (𝓝 0) := by
      have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ.prod μ) atTop
        (A := ∅) (As := R) MeasurableSet.empty (fun m => by
          have : R m = ⋃ n ∈ Finset.range (2^m+1),
              {w | noisePart i u h S x (mesh h m) n w + ε < U (n * mesh h m) w} := by
            ext w; simp [R]
          rw [this]
          exact Finset.measurableSet_biUnion _ fun n _ => measurableSet_lt
            ((noisePart_meas i u h S x hx _ n).add_const ε) (hUm _))
        (ae_of_all _ fun w => by
          obtain ⟨B, hB, hBb⟩ := grid_bound i u h S x hx w
          filter_upwards [hB.eventually (gt_mem_nhds he)] with m hm
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨n, hn, hw⟩
          have := hBb m n hn
          change _ < ‖delta i u h S x (n * mesh h m) w‖^2 at hw
          linarith)
      simpa using this
    have hQ : Tendsto (fun m => μ.prod μ (Q m)) atTop (𝓝 0) := by
      have h1 (m) := square_tail i u (mesh h m) ha (2^m) he
      have hl : Tendsto (fun m => ENNReal.ofReal (((2^m : ℕ):ℝ) * (fourth k * (mesh h m:ℝ)^2) / ε^2))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun m => (h:ℝ) * fourth k / ε^2 * (mesh h m : ℝ)) atTop (𝓝 0) := by
          simpa using (NNReal.tendsto_coe.mpr (mesh_tendsto h)).const_mul ((h:ℝ) * fourth k / ε^2)
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (h2.congr fun m => ?_)
        have : ((2^m : ℕ):ℝ) * mesh h m = h := by exact_mod_cast congrArg NNReal.toReal (hT m)
        rw [← this]
        ring
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) h1
    have hsub (m) : Em m ⊆ A m ∪ (Q m ∪ R m) := by
      intro w hw
      by_contra hc
      simp only [mem_union, not_or] at hc
      obtain ⟨hA, hQ, hR⟩ := hc
      classical
      let n := Nat.find hw
      obtain ⟨hn, hbn⟩ : n ≤ 2^m ∧ b < U (n * mesh h m) w := Nat.find_spec hw
      have hbefore (l : ℕ) (hl : l < n) : U (l * mesh h m) w ≤ b := by
        have := Nat.find_min hw hl
        push Not at this
        exact this (hl.le.trans hn)
      have hdr : drift i u h S x b (mesh h m) (2^m) w = ∑ j ∈ Finset.range n,
          2 * ⟪delta i u h S x (j * mesh h m) w,
            diffInc i u (j * mesh h m) ((j+1 : ℕ) * mesh h m) w⟫ := by
        rw [drift, ← Finset.sum_subset (Finset.range_subset_range.mpr hn)]
        · refine Finset.sum_congr rfl fun j hj => indicator_of_mem ?_ _
          exact fun l hl => hbefore l (hl.trans_lt (Finset.mem_range.mp hj))
        · intro j _ hj
          refine indicator_of_notMem (fun hr => ?_) _
          exact absurd (hr n (not_lt.mp (mt Finset.mem_range.mpr hj))) (not_le.mpr hbn)
      have hsq : ∑ j ∈ Finset.range n, square i u (mesh h m) j w ≤
          ∑ j ∈ Finset.range (2^m), square i u (mesh h m) j w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn)
          fun j _ _ => sq_nonneg _
      have hR' : U (n * mesh h m) w ≤ noisePart i u h S x (mesh h m) n w + ε := by
        by_contra! h'
        exact hR ⟨n, hn, h'⟩
      rw [noisePart, Finset.sum_add_distrib, ← hdr] at hR'
      have hA' : drift i u h S x b (mesh h m) (2^m) w < z - 2*ε := not_le.mp hA
      have hQ' : ∑ j ∈ Finset.range (2^m), square i u (mesh h m) j w <
          4 * k * ((2^m : ℕ) * mesh h m) + ε := not_le.mp hQ
      have : ((2^m : ℕ):ℝ) * mesh h m = h := by exact_mod_cast congrArg NNReal.toReal (hT m)
      rw [this] at hQ'
      unfold z at hA'
      linarith
    have hbound (m) (hm : m₀ ≤ m) : μ.prod μ (Em m₀) ≤
        ENNReal.ofReal (Real.exp (-(z - 2*ε)^2 / (32 * h * b))) +
          (μ.prod μ (Q m) + μ.prod μ (R m)) :=
      (measure_mono ((hEm hm).trans (hsub m))).trans ((measure_union_le _ _).trans
        (add_le_add (drift_tail i u h S x hx ha hh hb' (sub_pos.mpr hez) (hT m))
          (measure_union_le _ _)))
    have hl := (tendsto_const_nhds (x := ENNReal.ofReal
      (Real.exp (-(z - 2*ε)^2 / (32 * h * b))))).add (hQ.add hR)
    simp only [add_zero] at hl
    exact ge_of_tendsto hl ((eventually_ge_atTop m₀).mono hbound)
  refine (measure_mono hU).trans ?_
  rw [hEm.measure_iUnion]
  refine iSup_le fun m₀ => ?_
  have hc : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-(z - 2*ε)^2 / (32 * h * b))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (-z^2 / (32 * h * b))))) := by
    have : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (-(z - 2*ε)^2 / (32 * h * b))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < z/2 by positivity)] with ε hε
  exact hthree hε.1 (by linarith [hε.2]) m₀

/-- The common driver and one independent replacement sample per requested copy.
Only the selected row of each replacement is used. -/
abbrev Samples (k : ℕ) (J : Type*) := Driver k × (J → Driver k)

def sampleLaw (μ : Measure (Driver k)) (J : Type*) [Fintype J] : Measure (Samples k J) :=
  μ.prod (Measure.pi fun _ : J => μ)

def select {J : Type*} (j : J) (w : Samples k J) : Pair k := (w.1,w.2 j)

lemma select_preserving [IsProbabilityMeasure μ] {J : Type*} [Fintype J] (j : J) :
    MeasurePreserving (select (k := k) j) (sampleLaw μ J) (μ.prod μ) := by
  have hp := measurePreserving_eval (fun _ : J => μ) j
  refine ⟨measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd), ?_⟩
  change (μ.prod (Measure.pi fun _ : J => μ)).map (Prod.map id (Function.eval j)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hp.measurable, hp.map_eq, Measure.map_id]

/-- Simultaneous squared-distance estimate of local.tex, Lemma copy. Each index
chooses a row and a window start, with arbitrary overlap between windows. -/
theorem allCopiesClose {Start J : ℕ → Type*} [∀ n, Fintype (J n)]
    (P : (n : ℕ) → Start n → Measure (Driver n)) [∀ n z, IsProbabilityMeasure (P n z)]
    (A : (n : ℕ) → Start n → NormalMap n n) (y : (n : ℕ) → Start n → V n)
    (r : (n : ℕ) → J n → Fin n) (a : (n : ℕ) → J n → ℝ≥0)
    (hh : 0 < h) {C : ℝ} (hc : 0 ≤ C)
    (card : ∀ᶠ n in atTop, (Fintype.card (J n) : ℝ) ≤ C * (n : ℝ)^2)
    (init : ∀ᶠ n in atTop, ∀ z, y n z ∈ relativeBody n n)
    (noise : ∀ᶠ n in atTop, ∀ z, RawBM (P n z) (fun t w => w t)) :
    HighProb (fun n z => sampleLaw (P n z) (J n))
      (fun n z => {w | ∀ j, ∀ t ≤ h,
        ‖delta (r n j) (a n j) h (A n z) (y n z) t (select j w)‖^2 ≤ threshold n}) := by
  refine simultaneous h _ (fun n z j t w =>
    ‖delta (r n j) (a n j) h (A n z) (y n z) t (select j w)‖^2) hh hc card ?_
  filter_upwards [init,noise] with n hn ha z j hb
  exact ((select_preserving (μ := P n z) j).measure_preimage_le _).trans
    (copy_tail (r n j) (a n j) h (A n z) (y n z) (hn z) (ha z) hh hb)

section Family
variable {J : Type*} [Fintype J] (j : J)

instance sampleLaw_prob [IsProbabilityMeasure μ] : IsProbabilityMeasure (sampleLaw μ J) := by
  unfold sampleLaw
  infer_instance

/-- Completed information for just one index on the common sample space. -/
@[instance_reducible] def familyInfo (μ : Measure (Driver k)) (j : J) : MeasurableSpace (Samples k J) :=
  eventuallyMeasurableSpace (MeasurableSpace.comap (reveal i u h ∘ select j) inferInstance)
    (ae (sampleLaw μ J))

theorem family_path_meas [IsProbabilityMeasure μ] :
    Measurable[familyInfo i u h μ j] (path i u h S x ∘ select j) := by
  have mp : @Measurable _ _ (familyInfo i u h μ j) (info i u h μ) (select j) := by
    rintro s ⟨t, ⟨v,hv,rfl⟩,he⟩
    exact ⟨_, ⟨v,hv,rfl⟩, (select_preserving j).quasiMeasurePreserving.preimage_ae_eq he⟩
  exact (path_meas i u h μ S x).comp mp

theorem family_row_indep [IsProbabilityMeasure μ] (ha : RawBM μ (fun t w => w t)) :
    Indep (MeasurableSpace.comap (fun w : Samples k J => row i u h w.1) inferInstance)
      (familyInfo i u h μ j) (sampleLaw μ J) := by
  let R := fun w : Pair k => row i u h w.1
  have mr : Measurable R := (row_meas i u h).comp measurable_fst
  have mv : Measurable (reveal i u h) :=
    ((rest_meas i u h).comp measurable_fst).prodMk ((row_meas i u h).comp measurable_snd)
  have mp := select_preserving (μ := μ) j
  rw [Indep_iff]
  rintro _ b ⟨s,hs,rfl⟩ ⟨c,⟨t,ht,rfl⟩,he⟩
  have eq := (Indep_iff _ _ _).mp (row_indep_info i u h ha)
    (R ⁻¹' s) (reveal i u h ⁻¹' t) ⟨s,hs,rfl⟩ ⟨_,⟨t,ht,rfl⟩,.rfl⟩
  let a := select j ⁻¹' (R ⁻¹' s)
  change sampleLaw μ J (a ∩ b) = sampleLaw μ J a * sampleLaw μ J b
  rw [measure_congr (Filter.EventuallyEqSet.inter (show a =ᵐ[sampleLaw μ J] a from .rfl) he),
    measure_congr he]
  change sampleLaw μ J (select j ⁻¹' (R ⁻¹' s ∩ reveal i u h ⁻¹' t)) =
    sampleLaw μ J (select j ⁻¹' (R ⁻¹' s)) * sampleLaw μ J (select j ⁻¹' (reveal i u h ⁻¹' t))
  rwa [mp.measure_preimage ((mr hs).inter (mv ht)).nullMeasurableSet,
    mp.measure_preimage (mr hs).nullMeasurableSet, mp.measure_preimage (mv ht).nullMeasurableSet]

end Family
end ReflectedFiber.SquareForces.Copy
