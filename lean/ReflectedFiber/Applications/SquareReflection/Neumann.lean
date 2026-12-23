/- Adapted from satoof2/sharp-mixing-birkhoff 23f9bca3c1492cffa34dc6cb49937f84a3aa4876
BirkhoffMix/Neumann.lean, up to `exists_neumannSpec_stationaryNormalLaw`. The boundary charts, the
Donsker construction of the driver and the later surface and local time sections are omitted; the
driver is constructed in Wiener.lean. Used with permission. -/
module
public import ReflectedFiber.Applications.SquareReflection.HeatAPI
public import ReflectedFiber.Applications.SquareReflection.Reflect
import ReflectedFiber.Applications.SquareReflection.Skorokhod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import ReflectedFiber.Applications.SquareReflection.TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import ReflectedFiber.Applications.SquareReflection.TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import ReflectedFiber.Applications.SquareReflection.TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.TietzeExtension

/-!
# Neumann heat flow and stationary normal reflection on the Birkhoff polytope

All spatial variables are centered in `V k`. The reference probability is
`relativeUniform k a` and the Brownian coordinates have variance rate two.

* The graph closure of smooth pairs gives a symmetric resolvent and the
  contraction semigroup. Interior tests identify the weak gradient uniquely.
* Convex dilations and comparison with the free Gaussian give the Feller
  representative and the strictly positive continuous density `neumannDensity`.
* Gaussian time partitions and the causal Skorokhod map identify the law
  from every initial point. The cell coefficients in `Regulates` multiply the
  projected coordinate vectors of length `1 - 1/k`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace ReflectedFiber.SquareReflection
open ReflectedFiber.SquareBridge

variable {k : ℕ} {a : ℝ}

private theorem relativeBody_subset_closure_interior (hk : 0 < k) (ha : 0 < a) :
    relativeBody k a ⊆ closure (interior (relativeBody k a)) := by
  rw [(convex_relativeBody k a).closure_interior_eq_closure_of_nonempty_interior
    ⟨0, zero_mem_interior_relativeBody hk ha⟩]
  exact subset_closure

private theorem ae_relativeBody : ∀ᵐ x ∂relativeUniform k a, x ∈ relativeBody k a :=
  Measure.ae_smul_measure (ae_restrict_mem (compact_relativeBody k a).measurableSet) _

/-- Equality in normalized volume determines a continuous representative on the
entire closed body. -/
theorem relativeUniform_eqOn_of_ae_eq (hk : 0 < k) (ha : 0 < a)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : V k → Y}
    (hf : ContinuousOn f (relativeBody k a)) (hg : ContinuousOn g (relativeBody k a))
    (heq : f =ᵐ[relativeUniform k a] g) : EqOn f g (relativeBody k a) := by
  rw [relativeUniform, Measure.ae_ennreal_smul_measure_eq
    (ENNReal.inv_ne_zero.mpr (relative_volume_lt_top k a).ne)] at heq
  exact Measure.eqOn_of_ae_eq heq hf hg (relativeBody_subset_closure_interior hk ha)

/-- A disintegrated kernel equality extends to every starting point when both
kernels act continuously on bounded continuous functions. -/
theorem NeumannSpec.eqOn_kernel_of_ae_eq (hk : 0 < k) (ha : 0 < a)
    {P Q : HeatKernel k} (hP : NeumannSpec k a P) (t : ℝ≥0)
    [IsMarkovKernel (Q t)]
    (hQ : ∀ f : BoundedContinuousFunction (V k) ℝ,
      ContinuousOn (fun x => ∫ y, f y ∂Q t x) (relativeBody k a))
    (heq : (P t : V k → Measure (V k)) =ᵐ[relativeUniform k a] Q t) :
    EqOn (P t : V k → Measure (V k)) (Q t) (relativeBody k a) := by
  have := hP.markov t
  intro x hx
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hcont := (hP.weak f).spatial (t : ℝ) t.property
  rw [Real.toNNReal_coe] at hcont
  exact relativeUniform_eqOn_of_ae_eq hk ha hcont (hQ f)
    (heq.mono fun _ hy => congrArg (fun μ => ∫ z, f z ∂μ) hy) hx

private theorem heatSobolev_const [IsFiniteMeasure (relativeUniform k a)] (c : ℝ) :
    HeatSobolev a (fun _ : V k => c) (fun _ => 0) := by
  refine ⟨memLp_const c, memLp_const 0, fun _ _ => c, fun _ _ => 0,
    fun _ => ⟨continuous_const, fun x => ?_⟩, ?_, ?_⟩
  · simpa using hasFDerivAt_const c x
  · simp
  · simp

/-- Testing with the constant function preserves the normalized spatial mean. -/
theorem WeakNeumann.integral_eq_initial (hk : 0 < k) (ha : 0 < a)
    {f : V k → ℝ} {u : ℝ → V k → ℝ} (h : WeakNeumann a f u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, u t x ∂relativeUniform k a) = ∫ x, f x ∂relativeUniform k a := by
  have := relativeUniform_prob hk ha
  obtain ⟨g, _, heq⟩ := h.gradient
  let I := fun s => ∫ x, u s x ∂relativeUniform k a
  have hweak := heq (fun _ => 1) (fun _ => 0) (heatSobolev_const (k := k) (a := a) 1)
  have hc : ContinuousOn I (Ici 0) := by simpa [I] using hweak.1
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt I 0 s := by
    simpa [I] using hweak.2 s hs
  have hpos : EqOn I (fun _ => I 1) (Ioi 0) := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hs (by norm_num)
  have hall : EqOn I (fun _ => I 1) (Ici 0) :=
    hpos.of_subset_closure hc continuousOn_const Ioi_subset_Ici_self
      (by rw [closure_Ioi])
  calc
    I t = I 0 := (hall ht).trans (hall le_rfl).symm
    _ = _ := integral_congr_ae (ae_relativeBody.mono h.initial)

/-- Intrinsic normalized volume is invariant for every kernel satisfying the
weak Neumann specification. -/
theorem NeumannSpec.stationary (hk : 0 < k) (ha : 0 < a)
    {P : HeatKernel k} (hP : NeumannSpec k a P) (t : ℝ≥0) :
    P t ∘ₘ relativeUniform k a = relativeUniform k a := by
  have := relativeUniform_prob hk ha
  have := hP.markov t
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hw := (hP.weak f).integral_eq_initial hk ha (t : ℝ) t.property
  rw [Real.toNNReal_coe] at hw
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simpa only [Kernel.const_apply] using hw
  · rw [← Measure.comp_eq_comp_const_apply]
    exact f.integrable _

private def pairEval (p q : Cell k) : V k →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x.val p, x.val q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cellNormal (p : Cell k) : V k :=
  ⟨«Π» k (cellUnit p.1 p.2), proj_mem (cellUnit p.1 p.2)⟩

private theorem normal_self (p : Cell k) :
    (cellNormal p).val p = (1 - 1 / (k : ℝ)) ^ 2 := by
  rcases p with ⟨i,j⟩
  simp [cellNormal, proj_cellUnit]

private theorem normal_symm (p q : Cell k) : (cellNormal p).val q = (cellNormal q).val p := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨l,m⟩
  simp only [cellNormal, proj_cellUnit]
  by_cases hi : l = i <;> by_cases hj : m = j
  · simp [hi, hj]
  · simp [hi, hj, Ne.symm hj]
  · simp [hi, Ne.symm hi, hj]
  · simp [hi, Ne.symm hi, hj, Ne.symm hj]

private theorem coeff_order (hk : 2 < k) :
    1 / (k : ℝ)^2 < |-((k : ℝ)-1) / (k : ℝ)^2| ∧
    |-((k : ℝ)-1) / (k : ℝ)^2| < (1 - 1 / (k : ℝ))^2 := by
  have h : (2 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < k - 1 by linarith),
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ)^2)]
  constructor <;> field_simp <;> nlinarith

private theorem normal_off_lt (hk : 2 < k) {p q : Cell k} (hpq : p ≠ q) :
    |(cellNormal p).val q| < (1 - 1 / (k : ℝ)) ^ 2 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨l,m⟩
  have h := coeff_order hk
  change |«Π» k (cellUnit i j) (l,m)| < _
  rw [proj_cellUnit]
  split_ifs with hi hj hj
  · exact (hpq (Prod.ext hi.symm hj.symm)).elim
  · exact h.2
  · exact h.2
  · rw [abs_of_nonneg (by positivity)]
    exact h.1.trans h.2

private theorem pairEval_surjective (hk : 2 < k) {p q : Cell k} (hpq : p ≠ q) :
    Function.Surjective (pairEval p q) := by
  let D := (1 - 1 / (k : ℝ)) ^ 2
  let C := (cellNormal p).val q
  have hC : |C| < D := normal_off_lt hk hpq
  have hdet : D ^ 2 - C ^ 2 ≠ 0 := by
    have hpos : 0 < D := (abs_nonneg C).trans_lt hC
    have hm := (abs_lt.mp hC)
    have := mul_pos (sub_pos.mpr hm.2) (by linarith [hm.1] : 0 < D + C)
    nlinarith
  rintro ⟨x,y⟩
  let α := (D * x - C * y) / (D ^ 2 - C ^ 2)
  let β := (D * y - C * x) / (D ^ 2 - C ^ 2)
  refine ⟨α • cellNormal p + β • cellNormal q, Prod.ext ?_ ?_⟩
  · change α * (cellNormal p).val p + β * (cellNormal q).val p = x
    rw [normal_self, ← normal_symm p q]
    change α * D + β * C = x
    simp only [α, β]
    field_simp
    ring
  · change α * (cellNormal p).val q + β * (cellNormal q).val q = y
    rw [normal_self]
    change α * C + β * D = y
    simp only [α, β]
    field_simp
    ring

/-- For k ≥ 3 the intersection of two distinct zero-cell faces has zero
intrinsic surface measure. The exponent is the affine dimension minus one. -/
theorem ridge_surface_null (hk : 2 < k) (p q : Cell k) (hpq : p ≠ q) :
    μH[(d k - 1 : ℕ)] {x ∈ relativeBody k a | translate a x p = 0 ∧ translate a x q = 0} = 0 := by
  let L := pairEval p q
  let z : ℝ × ℝ := (-(a / k), -(a / k))
  let S := relativeBody k a ∩ L ⁻¹' {z}
  have hs : {x ∈ relativeBody k a | translate a x p = 0 ∧ translate a x q = 0} = S := by
    ext x
    constructor
    · rintro ⟨hx, hp, hq⟩
      refine ⟨hx, ?_⟩
      change (x.val p, x.val q) = z
      change a / (k : ℝ) + x.val p = 0 at hp
      change a / (k : ℝ) + x.val q = 0 at hq
      exact Prod.ext (by dsimp [z]; linarith) (by dsimp [z]; linarith)
    · rintro ⟨hx, h⟩
      change (x.val p, x.val q) = z at h
      refine ⟨hx, ?_, ?_⟩
      · change a / (k : ℝ) + x.val p = 0
        have he := congrArg Prod.fst h
        dsimp [z] at he
        linarith
      · change a / (k : ℝ) + x.val q = 0
        have he := congrArg Prod.snd h
        dsimp [z] at he
        linarith
  rw [hs]
  by_cases hn : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hn
    have hker : vectorSpan ℝ S ≤ L.ker := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have h₀ : L x₀ = z := hx₀.2
      have hx' : L x = z := hx.2
      change L (x - x₀) = 0
      rw [map_sub, h₀, hx', sub_self]
    have hcv : Convex ℝ S := (convex_relativeBody k a).inter
      ((convex_singleton z).linear_preimage L)
    have hrank := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (pairEval_surjective hk hpq), finrank_top,
      Module.finrank_prod, Module.finrank_self, finrank_V] at hrank
    have hdim := Submodule.finrank_mono hker
    have hlt : Module.finrank ℝ (vectorSpan ℝ S) < d k - 1 := by omega
    apply hausdorffMeasure_of_dimH_lt (d := ((d k - 1 : ℕ) : ℝ≥0))
    rw [Real.Convex.dimH_eq_finrank_vectorSpan hcv ⟨x₀, hx₀⟩]
    exact_mod_cast hlt
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty]

/-- A zero-cell face of the centered polytope. Equal faces can have different
cell labels in dimension one. -/
def zeroCellFace (a : ℝ) (p : Cell k) : Set (V k) :=
  {x ∈ relativeBody k a | translate a x p = 0}

private theorem translate_two_apply (v : V 2) (p : Cell 2) :
    translate a v p = a / 2 + if p.1 = p.2 then v.val (0, 0) else -v.val (0, 0) := by
  have h0 := v.property.1 0
  have h1 := v.property.1 1
  have h2 := v.property.2 0
  simp only [Fin.sum_univ_two] at h0 h1 h2
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;>
    change a / (2 : ℝ) + _ = _ <;> simp <;> linarith

private theorem zeroCellFace_two_inter_empty (ha : 0 < a) {p q : Cell 2}
    (hne : zeroCellFace a p ≠ zeroCellFace a q) :
    zeroCellFace a p ∩ zeroCellFace a q = ∅ := by
  have hcases : ¬ (p.1 = p.2 ↔ q.1 = q.2) := by
    intro h
    apply hne
    ext x
    simp only [zeroCellFace, mem_ofPred_eq, translate_two_apply, h]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
  rw [translate_two_apply] at hp hq
  by_cases H : p.1 = p.2 <;> by_cases J : q.1 = q.2
  · exact hcases (iff_of_true H J)
  · simp only [H, J, ite_true, ite_false] at hp hq
    linarith
  · simp only [H, J, ite_true, ite_false] at hp hq
    linarith
  · exact hcases (iff_of_false H J)

/-- Intersections of geometrically distinct faces have zero intrinsic surface
measure, also in the segment case where coincident labels are identified. -/
theorem zeroCellFace_inter_surface_null (hk : 2 ≤ k) (ha : 0 < a) {p q : Cell k}
    (hne : zeroCellFace a p ≠ zeroCellFace a q) :
    μH[(d k - 1 : ℕ)] (zeroCellFace a p ∩ zeroCellFace a q) = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [zeroCellFace_two_inter_empty ha hne, measure_empty]
  · have hpq : p ≠ q := fun h => hne (congrArg (zeroCellFace a) h)
    convert ridge_surface_null (a := a) hk p q hpq using 2
    ext x
    simp only [zeroCellFace, mem_inter_iff, mem_ofPred_eq]
    tauto

/-- The union of intersections of geometrically distinct zero-cell faces. -/
def relativeRidges (k : ℕ) (a : ℝ) : Set (V k) :=
  ⋃ p : Cell k, ⋃ q : Cell k, ⋃ (_ : zeroCellFace a p ≠ zeroCellFace a q),
    zeroCellFace a p ∩ zeroCellFace a q

/-- Intrinsic Hausdorff surface measure on the boundary in centered coordinates. -/
def relativeSurface (k : ℕ) (a : ℝ) : Measure (V k) :=
  (μH[(d k - 1 : ℕ)] : Measure (V k)).restrict (frontier (relativeBody k a))

theorem relativeRidges_surface_null (hk : 2 ≤ k) (ha : 0 < a) :
    relativeSurface k a (relativeRidges k a) = 0 := by
  have hm : μH[(d k - 1 : ℕ)] (relativeRidges k a) = 0 :=
    measure_iUnion_null fun _ => measure_iUnion_null fun _ =>
      measure_iUnion_null fun h => zeroCellFace_inter_surface_null hk ha h
  apply nonpos_iff_eq_zero.mp
  calc
    relativeSurface k a (relativeRidges k a) ≤ μH[(d k - 1 : ℕ)] (relativeRidges k a) :=
      Measure.restrict_le_self _
    _ = 0 := hm

/-- Once the stationary Revuz identity is available, the accumulated
boundary charge assigns zero mass to ridges almost surely. -/
theorem ae_boundaryCharge_ridges_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (hk : 2 ≤ k) (ha : 0 < a) (law : Measure Ω) (charge : Kernel Ω (V k))
    (c : ℝ≥0∞) (hRevuz : charge ∘ₘ law = c • relativeSurface k a) :
    ∀ᵐ ω ∂law, charge ω (relativeRidges k a) = 0 := by
  have hface (p : Cell k) : MeasurableSet (zeroCellFace a p) := by
    have hcoord : Continuous (fun v : E k => v p) := PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p
    have htranslate : Continuous (translate (k := k) a) := continuous_translate
    exact ((compact_relativeBody k a).isClosed.inter
      (isClosed_eq (hcoord.comp htranslate) (continuous_const (y := (0 : ℝ))))).measurableSet
  have hs : MeasurableSet (relativeRidges k a) :=
    MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      MeasurableSet.iUnion fun _ => (hface p).inter (hface q)
  apply (lintegral_eq_zero_iff (charge.measurable_coe hs)).mp
  rw [← Measure.bind_apply hs charge.aemeasurable]
  change (charge ∘ₘ law) (relativeRidges k a) = 0
  rw [hRevuz, smul_apply, smul_eq_mul, relativeRidges_surface_null hk ha, mul_zero]

/-- Real square-integrable functions for the intrinsic normalized volume. -/
abbrev HeatL2 (k : ℕ) (a : ℝ) := Lp ℝ 2 (relativeUniform k a)

/-- The Hilbert product for a function and its spatial gradient. -/
abbrev HeatGraphSpace (k : ℕ) (a : ℝ) :=
  WithLp 2 (HeatL2 k a × Lp (V k) 2 (relativeUniform k a))

/-- A pair of (L^2) equivalence classes formed from given representatives. -/
def heatGraphPair {f : V k → ℝ} {g : V k → V k}
    (hf : MemLp f 2 (relativeUniform k a)) (hg : MemLp g 2 (relativeUniform k a)) :
    HeatGraphSpace k a := WithLp.toLp 2 (hf.toLp f, hg.toLp g)

private theorem smoothGradient_add {f h : V k → ℝ} {g j : V k → V k}
    (hf : SmoothGradient f g) (hh : SmoothGradient h j) :
    SmoothGradient (f + h) (g + j) := by
  refine ⟨hf.1.add hh.1, fun x => ?_⟩
  simpa only [Pi.add_apply, map_add] using (hf.2 x).add (hh.2 x)

private theorem smoothGradient_smul (c : ℝ) {f : V k → ℝ} {g : V k → V k}
    (hf : SmoothGradient f g) : SmoothGradient (c • f) (c • g) := by
  refine ⟨hf.1.const_smul c, fun x => ?_⟩
  have hm : innerSL ℝ (c • g x) = c • innerSL ℝ (g x) := by
    ext v
    exact real_inner_smul_left (g x) v c
  simpa only [Pi.smul_apply, hm] using (hf.2 x).const_smul c

/-- Smooth pairs represented in the two normalized-volume (L^2) spaces. -/
def smoothHeatGraph (k : ℕ) (a : ℝ) : Submodule ℝ (HeatGraphSpace k a) where
  carrier := {z | ∃ (f : V k → ℝ) (g : V k → V k)
    (hf : MemLp f 2 (relativeUniform k a)) (hg : MemLp g 2 (relativeUniform k a)),
    SmoothGradient f g ∧ z = heatGraphPair hf hg}
  zero_mem' := by
    refine ⟨0, 0, MemLp.zero, MemLp.zero, ⟨continuous_const, fun x => ?_⟩, ?_⟩
    · change HasFDerivAt (fun _ : V k => (0 : ℝ)) (innerSL ℝ 0) x
      simpa using hasFDerivAt_const (0 : ℝ) x
    · apply WithLp.ofLp_injective 2
      simp [heatGraphPair, MemLp.toLp_zero, Prod.zero_eq_mk]
  add_mem' := by
    rintro _ _ ⟨f, g, hf, hg, hs, rfl⟩ ⟨f', g', hf', hg', hs', rfl⟩
    exact ⟨f + f', g + g', hf.add hf', hg.add hg', smoothGradient_add hs hs',
      by
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_add]
        simp only [heatGraphPair, WithLp.ofLp_toLp]
        rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, g, hf, hg, hs, rfl⟩
    exact ⟨c • f, c • g, hf.const_smul c, hg.const_smul c, smoothGradient_smul c hs,
      by
        apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_smul]
        simp only [heatGraphPair, WithLp.ofLp_toLp]
        rfl⟩

/-- Closure of the smooth function-gradient pairs in the Hilbert product. -/
def neumannGraph (k : ℕ) (a : ℝ) : ClosedSubmodule ℝ (HeatGraphSpace k a) :=
  (smoothHeatGraph k a).closure

private theorem continuous_memLp_relativeUniform {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (hk : 0 < k) (ha : 0 < a) {f : V k → F} (hf : Continuous f) :
    MemLp f 2 (relativeUniform k a) := by
  have := relativeUniform_prob hk ha
  obtain ⟨C, hC⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (ae_relativeBody.mono hC)

private theorem tendsto_heatGraphPair_iff {f : V k → ℝ} {g : V k → V k}
    {fs : ℕ → V k → ℝ} {gs : ℕ → V k → V k}
    (hf : MemLp f 2 (relativeUniform k a)) (hg : MemLp g 2 (relativeUniform k a))
    (hfs : ∀ n, MemLp (fs n) 2 (relativeUniform k a))
    (hgs : ∀ n, MemLp (gs n) 2 (relativeUniform k a)) :
    Tendsto (fun n => heatGraphPair (hfs n) (hgs n)) atTop (𝓝 (heatGraphPair hf hg)) ↔
      Tendsto (fun n => eLpNorm (fs n - f) 2 (relativeUniform k a)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (gs n - g) 2 (relativeUniform k a)) atTop (𝓝 0) := by
  have hcoords :
      Tendsto (fun n => heatGraphPair (hfs n) (hgs n)) atTop (𝓝 (heatGraphPair hf hg)) ↔
        Tendsto (fun n => ((hfs n).toLp (fs n), (hgs n).toLp (gs n))) atTop
          (𝓝 (hf.toLp f, hg.toLp g)) := by
    constructor
    · intro h
      have h' := ((WithLp.prod_continuous_ofLp 2 (HeatL2 k a)
        (Lp (V k) 2 (relativeUniform k a))).tendsto (heatGraphPair hf hg)).comp h
      simpa only [Function.comp_def, heatGraphPair, WithLp.ofLp_toLp] using h'
    · intro h
      exact ((WithLp.prod_continuous_toLp 2 (HeatL2 k a)
        (Lp (V k) 2 (relativeUniform k a))).tendsto (hf.toLp f, hg.toLp g)).comp h
  rw [hcoords, Prod.tendsto_iff _ _]
  simp only [tendsto_iff_edist_tendsto_0, Lp.edist_toLp_toLp]

/-- The closed Hilbert graph and the sequential Sobolev specification of HeatAPI
describe the same pairs of (L^2) representatives. -/
theorem neumannGraph_mem_iff_heatSobolev (hk : 0 < k) (ha : 0 < a)
    {f : V k → ℝ} {g : V k → V k}
    (hf : MemLp f 2 (relativeUniform k a)) (hg : MemLp g 2 (relativeUniform k a)) :
    heatGraphPair hf hg ∈ neumannGraph k a ↔ HeatSobolev a f g := by
  change heatGraphPair hf hg ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨zs, hzs, ht⟩
    choose fs gs hfs hgs hs hz using hzs
    have hseq : Tendsto (fun n => heatGraphPair (hfs n) (hgs n)) atTop
        (𝓝 (heatGraphPair hf hg)) := by
      simpa only [← hz] using ht
    obtain ⟨h₁, h₂⟩ := (tendsto_heatGraphPair_iff hf hg hfs hgs).mp hseq
    exact ⟨hf, hg, fs, gs, hs, h₁, h₂⟩
  · rintro ⟨_, _, fs, gs, hs, ht, ht'⟩
    have hfs (n) := continuous_memLp_relativeUniform hk ha
      (continuous_iff_continuousAt.mpr fun x => ((hs n).2 x).continuousAt)
    have hgs (n) := continuous_memLp_relativeUniform hk ha (hs n).1
    refine ⟨fun n => heatGraphPair (hfs n) (hgs n), fun n => ?_, ?_⟩
    · exact ⟨fs n, gs n, hfs n, hgs n, hs n, rfl⟩
    · exact (tendsto_heatGraphPair_iff hf hg hfs hgs).mpr ⟨ht, ht'⟩

/-- Embedding of a source function as a pair with gradient component zero. -/
def heatGraphInput (k : ℕ) (a : ℝ) : HeatL2 k a →L[ℝ] HeatGraphSpace k a :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (HeatL2 k a)
    (Lp (V k) 2 (relativeUniform k a))).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (HeatL2 k a)).prod 0)

/-- The unit resolvent pair solves the shifted weak Neumann problem via
orthogonal projection of ((f,0)) onto the graph. -/
def neumannResolventPair (k : ℕ) (a : ℝ) : HeatL2 k a →L[ℝ] HeatGraphSpace k a :=
  (neumannGraph k a).toSubmodule.starProjection.comp (heatGraphInput k a)

/-- The function component of the shifted weak Neumann resolvent. -/
def neumannResolventL2 (k : ℕ) (a : ℝ) : HeatL2 k a →L[ℝ] HeatL2 k a :=
  (WithLp.fstL 2 ℝ _ _).comp (neumannResolventPair k a)

theorem neumannResolventPair_mem (f : HeatL2 k a) :
    neumannResolventPair k a f ∈ neumannGraph k a :=
  (neumannGraph k a).toSubmodule.starProjection_apply_mem (heatGraphInput k a f)

theorem neumannResolventPair_form (f : HeatL2 k a)
    {v : HeatGraphSpace k a} (hv : v ∈ neumannGraph k a) :
    ⟪neumannResolventPair k a f, v⟫_ℝ = ⟪f, v.fst⟫_ℝ := by
  have h := (neumannGraph k a).toSubmodule.starProjection_inner_eq_zero (heatGraphInput k a f) v hv
  rw [inner_sub_left, sub_eq_zero] at h
  rw [neumannResolventPair, ContinuousLinearMap.comp_apply, ← h]
  simp [heatGraphInput]

theorem neumannResolventPair_unique (f : HeatL2 k a) {u : HeatGraphSpace k a}
    (hu : u ∈ neumannGraph k a)
    (hform : ∀ v ∈ neumannGraph k a, ⟪u, v⟫_ℝ = ⟪f, v.fst⟫_ℝ) :
    neumannResolventPair k a f = u := by
  rw [neumannResolventPair, ContinuousLinearMap.comp_apply]
  apply (neumannGraph k a).toSubmodule.eq_starProjection_of_mem_of_inner_eq_zero hu
  intro v hv
  rw [inner_sub_left, hform v hv, sub_eq_zero]
  simp [heatGraphInput]

theorem neumannResolventL2_symmetric (f g : HeatL2 k a) :
    ⟪neumannResolventL2 k a f, g⟫_ℝ = ⟪f, neumannResolventL2 k a g⟫_ℝ := by
  calc
    _ = ⟪neumannResolventPair k a g, neumannResolventPair k a f⟫_ℝ := by
      rw [neumannResolventPair_form g (neumannResolventPair_mem f), real_inner_comm]
      rfl
    _ = ⟪neumannResolventPair k a f, neumannResolventPair k a g⟫_ℝ := real_inner_comm _ _
    _ = _ := neumannResolventPair_form f (neumannResolventPair_mem g)

theorem neumannResolventL2_norm_le (f : HeatL2 k a) :
    ‖neumannResolventL2 k a f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖neumannResolventPair k a f‖ := by
      change ‖(neumannResolventPair k a f).fst‖ ≤ ‖neumannResolventPair k a f‖
      exact WithLp.norm_fst_le (p := 2) (β := Lp (V k) 2 (relativeUniform k a)) (HeatL2 k a)
        (neumannResolventPair k a f)
    _ ≤ ‖heatGraphInput k a f‖ := by
      rw [neumannResolventPair, ContinuousLinearMap.comp_apply]
      exact (neumannGraph k a).toSubmodule.norm_starProjection_apply_le (heatGraphInput k a f)
    _ = _ := by simp [heatGraphInput]

/-- The projected pair has representatives in the Sobolev space used by HeatAPI. -/
theorem neumannResolventPair_heatSobolev (hk : 0 < k) (ha : 0 < a) (f : HeatL2 k a) :
    HeatSobolev a (neumannResolventPair k a f).fst (neumannResolventPair k a f).snd := by
  let u := neumannResolventPair k a f
  apply (neumannGraph_mem_iff_heatSobolev hk ha (Lp.memLp u.fst) (Lp.memLp u.snd)).mp
  have h : heatGraphPair (Lp.memLp u.fst) (Lp.memLp u.snd) = u := by
    change WithLp.toLp 2 ((Lp.memLp u.fst).toLp u.fst, (Lp.memLp u.snd).toLp u.snd) = u
    rw [Lp.toLp_coeFn, Lp.toLp_coeFn]
    rfl
  rw [h]
  exact neumannResolventPair_mem f

/-- Variational equation for (I-Δ), with the same normalized volume and test
pairs as in the heat equation. -/
theorem neumannResolventPair_integral (hk : 0 < k) (ha : 0 < a) (f : HeatL2 k a)
    {v : V k → ℝ} {w : V k → V k} (hv : HeatSobolev a v w) :
    (∫ x, (neumannResolventPair k a f).fst x * v x ∂relativeUniform k a) +
      (∫ x, ⟪(neumannResolventPair k a f).snd x, w x⟫_ℝ ∂relativeUniform k a) =
        ∫ x, f x * v x ∂relativeUniform k a := by
  let ψ := heatGraphPair hv.1 hv.2.1
  have hψ : ψ ∈ neumannGraph k a :=
    (neumannGraph_mem_iff_heatSobolev hk ha hv.1 hv.2.1).mpr hv
  have h := neumannResolventPair_form f hψ
  rw [WithLp.prod_inner_apply] at h
  change ⟪(neumannResolventPair k a f).fst, hv.1.toLp v⟫_ℝ +
    ⟪(neumannResolventPair k a f).snd, hv.2.1.toLp w⟫_ℝ = ⟪f, hv.1.toLp v⟫_ℝ at h
  rw [L2.inner_def, L2.inner_def, L2.inner_def] at h
  have hv' := hv.1.coeFn_toLp
  have hw' := hv.2.1.coeFn_toLp
  have hleft :
      (∫ x, ⟪(neumannResolventPair k a f).fst x, hv.1.toLp v x⟫_ℝ ∂relativeUniform k a) =
        ∫ x, (neumannResolventPair k a f).fst x * v x ∂relativeUniform k a :=
    integral_congr_ae (hv'.mono fun x hx =>
      (congrArg (fun z : ℝ => ⟪(neumannResolventPair k a f).fst x, z⟫_ℝ) hx).trans
        (Real.inner_apply _ _))
  have hgrad :
      (∫ x, ⟪(neumannResolventPair k a f).snd x, hv.2.1.toLp w x⟫_ℝ ∂relativeUniform k a) =
        ∫ x, ⟪(neumannResolventPair k a f).snd x, w x⟫_ℝ ∂relativeUniform k a :=
    integral_congr_ae (hw'.mono fun x hx =>
      congrArg (fun z : V k => ⟪(neumannResolventPair k a f).snd x, z⟫_ℝ) hx)
  have hright : (∫ x, ⟪f x, hv.1.toLp v x⟫_ℝ ∂relativeUniform k a) =
      ∫ x, f x * v x ∂relativeUniform k a :=
    integral_congr_ae (hv'.mono fun x hx =>
      (congrArg (fun z : ℝ => ⟪f x, z⟫_ℝ) hx).trans (Real.inner_apply _ _))
  exact (congrArg₂ (· + ·) hleft hgrad).symm.trans (h.trans hright)

private theorem exists_smoothGradient_of_contDiff {f : V k → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ g, SmoothGradient f g := by
  let D := InnerProductSpace.toDual ℝ (V k)
  refine ⟨fun x => D.symm (fderiv ℝ f x),
    D.symm.continuous.comp (hf.continuous_fderiv (by simp)), fun x => ?_⟩
  have h : innerSL ℝ (D.symm (fderiv ℝ f x)) = fderiv ℝ f x := by
    ext v
    rw [innerSL_apply_apply]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := fderiv ℝ f x)
  rw [h]
  exact (hf.differentiable (by simp) x).hasFDerivAt

/-- Function components of graph pairs are dense in normalized (L^2). -/
theorem neumannGraph_dense_fst (hk : 0 < k) (ha : 0 < a) :
    DenseRange (fun u : neumannGraph k a => (u : HeatGraphSpace k a).fst) := by
  have := relativeUniform_prob hk ha
  change Dense (range (fun u : neumannGraph k a => (u : HeatGraphSpace k a).fst))
  refine (Lp.dense_hasCompactSupport_contDiff (E := V k) (F := ℝ)
    (μ := relativeUniform k a) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mono ?_
  rintro u ⟨f, heq, _, hf⟩
  obtain ⟨g, hg⟩ := exists_smoothGradient_of_contDiff (hf.of_le (by norm_num))
  have hfm := continuous_memLp_relativeUniform hk ha hf.continuous
  have hgm := continuous_memLp_relativeUniform hk ha hg.1
  have hmem : heatGraphPair hfm hgm ∈ neumannGraph k a := by
    change heatGraphPair hfm hgm ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a))
    exact subset_closure ⟨f, g, hfm, hgm, hg, rfl⟩
  refine ⟨⟨heatGraphPair hfm hgm, hmem⟩, ?_⟩
  change hfm.toLp f = u
  exact (hfm.toLp_congr (Lp.memLp u) heq.symm).trans (Lp.toLp_coeFn u _)

/-- The unit resolvent determines its source uniquely. -/
theorem neumannResolventL2_injective (hk : 0 < k) (ha : 0 < a) :
    Function.Injective (neumannResolventL2 k a) := by
  refine (injective_iff_map_eq_zero (neumannResolventL2 k a)).mpr fun f hf => ?_
  have hp := neumannResolventPair_form f (neumannResolventPair_mem f)
  have hf' : (neumannResolventPair k a f).fst = 0 := hf
  rw [hf', inner_zero_right] at hp
  have hzero : neumannResolventPair k a f = 0 := inner_self_eq_zero.mp hp
  have heq : EqOn (fun u : HeatL2 k a => ⟪f, u⟫_ℝ) (fun _ => 0)
      (range (fun u : neumannGraph k a => (u : HeatGraphSpace k a).fst)) := by
    rintro _ ⟨v, rfl⟩
    have h := neumannResolventPair_form f v.property
    rw [hzero, inner_zero_left] at h
    exact h.symm
  exact inner_self_eq_zero.mp
    (heq.closure (continuous_const.inner continuous_id) continuous_const
      (neumannGraph_dense_fst hk ha f))

/-- The domain determined by the unit resolvent is dense in normalized (L^2). -/
theorem neumannResolventL2_denseRange (hk : 0 < k) (ha : 0 < a) :
    DenseRange (neumannResolventL2 k a) := by
  let R := neumannResolventL2 k a
  have horth : R.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hz := (Submodule.mem_orthogonal' R.range x).mp hx (R (R x)) ⟨R x, rfl⟩
    apply (neumannResolventL2_injective hk ha)
    rw [map_zero]
    exact inner_self_eq_zero.mp ((neumannResolventL2_symmetric x (R x)).trans hz)
  have hcl : R.range.topologicalClosure = ⊤ := by
    have : CompleteSpace R.range.topologicalClosure :=
      R.range.isClosed_topologicalClosure.completeSpace_coe
    exact Submodule.orthogonal_eq_bot_iff.mp ((Submodule.orthogonal_closure _).trans horth)
  intro f
  change f ∈ R.range.topologicalClosure
  rw [hcl]
  trivial

/-- The weak Laplacian on the range of the unit resolvent, with generator
convention Δ. -/
def neumannLaplacianL2 (hk : 0 < k) (ha : 0 < a) :
    (neumannResolventL2 k a).range →ₗ[ℝ] HeatL2 k a :=
  (neumannResolventL2 k a).range.subtype -
    (LinearEquiv.ofInjective (neumannResolventL2 k a).toLinearMap
      (neumannResolventL2_injective hk ha)).symm.toLinearMap

theorem neumannLaplacianL2_apply_resolvent (hk : 0 < k) (ha : 0 < a) (f : HeatL2 k a) :
    neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩ =
      neumannResolventL2 k a f - f := by
  let e := LinearEquiv.ofInjective (neumannResolventL2 k a).toLinearMap
    (neumannResolventL2_injective hk ha)
  change neumannResolventL2 k a f - e.symm (e f) = _
  rw [e.symm_apply_apply]

theorem neumannLaplacianL2_form (hk : 0 < k) (ha : 0 < a) (f : HeatL2 k a)
    {v : HeatGraphSpace k a} (hv : v ∈ neumannGraph k a) :
    ⟪neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩, v.fst⟫_ℝ =
      -⟪(neumannResolventPair k a f).snd, v.snd⟫_ℝ := by
  have h := neumannResolventPair_form f hv
  rw [WithLp.prod_inner_apply] at h
  change ⟪(neumannResolventPair k a f).fst, v.fst⟫_ℝ +
    ⟪(neumannResolventPair k a f).snd, v.snd⟫_ℝ = ⟪f, v.fst⟫_ℝ at h
  rw [neumannLaplacianL2_apply_resolvent, inner_sub_left]
  change ⟪(neumannResolventPair k a f).fst, v.fst⟫_ℝ - ⟪f, v.fst⟫_ℝ = _
  linarith

theorem neumannLaplacianL2_symmetric (hk : 0 < k) (ha : 0 < a)
    (u v : (neumannResolventL2 k a).range) :
    ⟪neumannLaplacianL2 hk ha u, (v : HeatL2 k a)⟫_ℝ =
      ⟪(u : HeatL2 k a), neumannLaplacianL2 hk ha v⟫_ℝ := by
  obtain ⟨u, f, rfl⟩ := u
  obtain ⟨v, g, rfl⟩ := v
  change ⟪neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩,
    (neumannResolventPair k a g).fst⟫_ℝ =
    ⟪(neumannResolventPair k a f).fst,
      neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a g, ⟨g, rfl⟩⟩⟫_ℝ
  calc
    _ = -⟪(neumannResolventPair k a f).snd, (neumannResolventPair k a g).snd⟫_ℝ :=
      neumannLaplacianL2_form hk ha f (neumannResolventPair_mem g)
    _ = -⟪(neumannResolventPair k a g).snd, (neumannResolventPair k a f).snd⟫_ℝ :=
      congrArg Neg.neg (real_inner_comm _ _)
    _ = ⟪neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a g, ⟨g, rfl⟩⟩,
        (neumannResolventPair k a f).fst⟫_ℝ :=
      (neumannLaplacianL2_form hk ha g (neumannResolventPair_mem f)).symm
    _ = _ := real_inner_comm _ _

theorem neumannLaplacianL2_dissipative (hk : 0 < k) (ha : 0 < a)
    (u : (neumannResolventL2 k a).range) :
    ⟪neumannLaplacianL2 hk ha u, (u : HeatL2 k a)⟫_ℝ ≤ 0 := by
  obtain ⟨u, f, rfl⟩ := u
  change ⟪neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩,
    (neumannResolventPair k a f).fst⟫_ℝ ≤ 0
  rw [neumannLaplacianL2_form hk ha f (neumannResolventPair_mem f),
    real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Surjectivity of the unit shift of the densely defined dissipative
Laplacian. -/
theorem neumannLaplacianL2_shift_surjective (hk : 0 < k) (ha : 0 < a) :
    Function.Surjective (fun u : (neumannResolventL2 k a).range =>
      (u : HeatL2 k a) - neumannLaplacianL2 hk ha u) := by
  intro f
  refine ⟨⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩, ?_⟩
  change neumannResolventL2 k a f -
    neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩ = f
  rw [neumannLaplacianL2_apply_resolvent, sub_sub_cancel]

/-- The graph of the weak Laplacian is closed in the product of two L² spaces. -/
theorem neumannLaplacianL2_graph_closed (hk : 0 < k) (ha : 0 < a) :
    IsClosed (range fun u : (neumannResolventL2 k a).range =>
      ((u : HeatL2 k a), neumannLaplacianL2 hk ha u)) := by
  let R := neumannResolventL2 k a
  have heq : (range fun u : R.range => ((u : HeatL2 k a), neumannLaplacianL2 hk ha u)) =
      {p : HeatL2 k a × HeatL2 k a | R (p.1 - p.2) = p.1} := by
    ext p
    rcases p with ⟨u,v⟩
    constructor
    · rintro ⟨⟨_, f, rfl⟩, h⟩
      rw [← h]
      change R (R f - neumannLaplacianL2 hk ha ⟨R f, ⟨f, rfl⟩⟩) = R f
      rw [neumannLaplacianL2_apply_resolvent hk ha f]
      change R (R f - (R f - f)) = R f
      rw [sub_sub_cancel]
    · intro hp
      change R (u - v) = u at hp
      refine ⟨⟨R (u - v), ⟨u - v, rfl⟩⟩, Prod.ext hp ?_⟩
      exact (neumannLaplacianL2_apply_resolvent hk ha (u - v)).trans
        (by change R (u - v) - (u - v) = v; rw [hp, sub_sub_cancel])
  rw [heq]
  exact isClosed_eq (R.continuous.comp (continuous_fst.sub continuous_snd)) continuous_fst

open TauCeti.Semigroups

/-- The weak Neumann Laplacian as a densely defined partial linear map. -/
def neumannGeneratorL2 (hk : 0 < k) (ha : 0 < a) :
    HeatL2 k a →ₗ.[ℝ] HeatL2 k a :=
  ⟨(neumannResolventL2 k a).range, neumannLaplacianL2 hk ha⟩

theorem neumannGeneratorL2_dense (hk : 0 < k) (ha : 0 < a) :
    Dense ((neumannGeneratorL2 hk ha).domain : Set (HeatL2 k a)) :=
  neumannResolventL2_denseRange hk ha

theorem neumannGeneratorL2_mDissipative (hk : 0 < k) (ha : 0 < a) :
    IsMDissipative (neumannGeneratorL2 hk ha) := by
  refine IsDissipative.isMDissipative (lambda := 1) ?_ one_pos ?_
  · rw [isDissipative_iff_real_inner_nonpos]
    exact neumannLaplacianL2_dissipative hk ha
  · simp only [one_smul]
    exact neumannLaplacianL2_shift_surjective hk ha

/-- The strongly continuous (L^2) contraction semigroup for the weak
Neumann Laplacian. -/
def neumannSemigroupL2 (hk : 0 < k) (ha : 0 < a) : ContractionSemigroup (HeatL2 k a) :=
  (neumannGeneratorL2_mDissipative hk ha).yosidaLimitSemigroup
    (neumannGeneratorL2_dense hk ha)

@[simp]
theorem neumannSemigroupL2_generator (hk : 0 < k) (ha : 0 < a) :
    (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup.generator =
      neumannGeneratorL2 hk ha :=
  (neumannGeneratorL2_mDissipative hk ha).yosidaLimitSemigroup_generator
    (neumannGeneratorL2_dense hk ha)

/-- Each positive-parameter resolvent of the same generator is symmetric. -/
theorem neumannGeneratorL2_resolvent_symmetric (hk : 0 < k) (ha : 0 < a)
    {lam : ℝ} (hlam : 0 < lam) (f g : HeatL2 k a) :
    ⟪LinearPMap.resolvent (neumannGeneratorL2 hk ha) lam f, g⟫_ℝ =
      ⟪f, LinearPMap.resolvent (neumannGeneratorL2 hk ha) lam g⟫_ℝ := by
  let A := neumannGeneratorL2 hk ha
  let R := LinearPMap.resolvent A lam
  have h := (neumannGeneratorL2_mDissipative hk ha).mem_resolventSet hlam
  let u : A.domain := ⟨R f, LinearPMap.resolvent_mem_domain h f⟩
  let v : A.domain := ⟨R g, LinearPMap.resolvent_mem_domain h g⟩
  have hu : lam • R f - A u = f := LinearPMap.smul_sub_apply_resolvent h f
  have hv : lam • R g - A v = g := LinearPMap.smul_sub_apply_resolvent h g
  have hs : ⟪A u, R g⟫_ℝ = ⟪R f, A v⟫_ℝ :=
    neumannLaplacianL2_symmetric hk ha u v
  calc
    ⟪R f, g⟫_ℝ = ⟪R f, lam • R g - A v⟫_ℝ := congrArg _ hv.symm
    _ = ⟪lam • R f - A u, R g⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, hs]
    _ = ⟪f, R g⟫_ℝ := congrArg (fun x => ⟪x, R g⟫_ℝ) hu

private theorem neumannGeneratorL2_exp_yosida_symmetric (hk : 0 < k) (ha : 0 < a)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ((NormedSpace.exp (t • LinearPMap.yosidaApproximation (neumannGeneratorL2 hk ha) lam) :
      HeatL2 k a →L[ℝ] HeatL2 k a) : HeatL2 k a →ₗ[ℝ] HeatL2 k a).IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  apply IsSelfAdjoint.exp
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  have hR : ((LinearPMap.resolvent (neumannGeneratorL2 hk ha) lam :
      HeatL2 k a →L[ℝ] HeatL2 k a) : HeatL2 k a →ₗ[ℝ] HeatL2 k a).IsSymmetric :=
    neumannGeneratorL2_resolvent_symmetric hk ha hlam
  have hI : (LinearMap.id : HeatL2 k a →ₗ[ℝ] HeatL2 k a).IsSymmetric :=
    LinearMap.IsSymmetric.id
  rw [LinearPMap.yosidaApproximation_def]
  exact ((hR.smul (c := lam ^ 2) (by simp)).sub (hI.smul (c := lam) (by simp))).smul
    (c := t) (by simp)

theorem neumannSemigroupL2_symmetric (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0)
    (f g : HeatL2 k a) :
    ⟪neumannSemigroupL2 hk ha t f, g⟫_ℝ = ⟪f, neumannSemigroupL2 hk ha t g⟫_ℝ := by
  have hm := neumannGeneratorL2_mDissipative hk ha
  have hd := neumannGeneratorL2_dense hk ha
  apply tendsto_nhds_unique
    (((continuous_id.inner continuous_const).tendsto _).comp
      (hm.tendsto_yosidaLimitSemigroup hd t f))
  apply (((continuous_const.inner continuous_id).tendsto _).comp
    (hm.tendsto_yosidaLimitSemigroup hd t g)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (neumannGeneratorL2_exp_yosida_symmetric hk ha hlam t f g).symm

private theorem generator_apply_congr {A B : HeatL2 k a →ₗ.[ℝ] HeatL2 k a}
    (h : A = B) (f : HeatL2 k a) (hf : f ∈ A.domain) (hf' : f ∈ B.domain) :
    A ⟨f, hf⟩ = B ⟨f, hf'⟩ := by
  subst B
  rfl

/-- The semigroup orbit of domain data satisfies the weak equation in the
Hilbert form at every positive time. -/
theorem neumannSemigroupL2_orbit_form (hk : 0 < k) (ha : 0 < a)
    (f : (neumannGeneratorL2 hk ha).domain) {t : ℝ} (ht : 0 < t)
    {v : HeatGraphSpace k a} (hv : v ∈ neumannGraph k a) :
    ∃ g : Lp (V k) 2 (relativeUniform k a),
      WithLp.toLp 2 (neumannSemigroupL2 hk ha t.toNNReal (f : HeatL2 k a), g) ∈
        neumannGraph k a ∧
      HasDerivAt (fun s : ℝ => ⟪neumannSemigroupL2 hk ha s.toNNReal (f : HeatL2 k a),
        v.fst⟫_ℝ) (-⟪g, v.snd⟫_ℝ) t := by
  let S := (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup
  have hgen : S.generator = neumannGeneratorL2 hk ha := neumannSemigroupL2_generator hk ha
  let x : S.domain := ⟨f, by
    rw [← S.generator_domain, hgen]
    exact f.property⟩
  let y := S.realOperator t (f : HeatL2 k a)
  have hyS : y ∈ S.generator.domain := by
    rw [S.generator_domain]
    exact S.realOperator_mem_domain x.property
  have hy : y ∈ (neumannGeneratorL2 hk ha).domain := by
    rwa [hgen] at hyS
  obtain ⟨z, hz⟩ : y ∈ (neumannResolventL2 k a).range := hy
  have hyA : y ∈ (neumannGeneratorL2 hk ha).domain := ⟨z, hz⟩
  let p := neumannResolventPair k a z
  have hy' : p.fst = y := hz
  refine ⟨p.snd, ?_, ?_⟩
  · have hp : WithLp.toLp 2 (y, p.snd) ∈ neumannGraph k a := by
      rw [← hy']
      exact neumannResolventPair_mem z
    simpa only [y, S, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hp
  have hd := (S.realOperator_hasDerivWithinAt_Ici x ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hA : S.generator ⟨y, hyS⟩ = neumannLaplacianL2 hk ha ⟨y, hyA⟩ :=
    generator_apply_congr hgen y hyS hyA
  have heq : ⟪S.generator ⟨y, hyS⟩, v.fst⟫_ℝ = -⟪p.snd, v.snd⟫_ℝ := by
    calc
      _ = ⟪neumannLaplacianL2 hk ha ⟨y, hyA⟩, v.fst⟫_ℝ :=
        congrArg (fun q => ⟪q, v.fst⟫_ℝ) hA
      _ = ⟪neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a z, ⟨z, rfl⟩⟩, v.fst⟫_ℝ := by
        congr 1
        exact congrArg (neumannLaplacianL2 hk ha) (Subtype.ext hz.symm)
      _ = _ := neumannLaplacianL2_form hk ha z hv
  have hpair := HasDerivAt.inner ℝ hd (hasDerivAt_const t v.fst)
  rw [inner_zero_right, zero_add, heq] at hpair
  simpa only [x, S, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hpair

/-- A constant function as an element of normalized (L^2). -/
def heatL2Const (hk : 0 < k) (ha : 0 < a) (c : ℝ) : HeatL2 k a := by
  have := relativeUniform_prob hk ha
  exact (memLp_const c).toLp (fun _ => c)

/-- The Neumann semigroup preserves each constant equivalence class. -/
theorem neumannSemigroupL2_const (hk : 0 < k) (ha : 0 < a) (c : ℝ) (t : ℝ≥0) :
    neumannSemigroupL2 hk ha t (heatL2Const hk ha c) = heatL2Const hk ha c := by
  have := relativeUniform_prob hk ha
  have hc := heatSobolev_const (k := k) (a := a) c
  let u : HeatL2 k a := hc.1.toLp (fun _ => c)
  change neumannSemigroupL2 hk ha t u = u
  let S := (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup
  have hgen : S.generator = neumannGeneratorL2 hk ha := neumannSemigroupL2_generator hk ha
  have hmem : heatGraphInput k a u ∈ neumannGraph k a := by
    have h := (neumannGraph_mem_iff_heatSobolev hk ha hc.1 hc.2.1).mpr hc
    simpa [heatGraphPair, heatGraphInput, u, MemLp.toLp_zero] using h
  have hfix : neumannResolventL2 k a u = u := by
    have h := (neumannGraph k a).toSubmodule.starProjection_eq_self_iff.mpr hmem
    exact congrArg WithLp.fst h
  have huA : u ∈ (neumannGeneratorL2 hk ha).domain :=
    ⟨u, hfix⟩
  let x : S.domain := ⟨u, by rw [← S.generator_domain, hgen]; exact huA⟩
  have hxG : (x : HeatL2 k a) ∈ S.generator.domain := by
    rw [S.generator_domain]
    exact x.property
  have hzero : S.generator ⟨x, hxG⟩ = 0 := by
    calc
      _ = neumannLaplacianL2 hk ha ⟨u, huA⟩ :=
        generator_apply_congr hgen u hxG huA
      _ = neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a u, ⟨u, rfl⟩⟩ := by
        exact congrArg (neumannLaplacianL2 hk ha) (Subtype.ext hfix.symm)
      _ = 0 := (neumannLaplacianL2_apply_resolvent hk ha u).trans (sub_eq_zero.mpr hfix)
  have hd (s : ℝ) (hs : s ∈ Ico 0 (t : ℝ)) :
      HasDerivWithinAt (fun r : ℝ => S.realOperator r u) 0 (Ici s) s := by
    have h := S.realOperator_hasDerivWithinAt_Ici x hs.1
    rw [S.realOperator_generator_map x, hzero, map_zero] at h
    exact h.mono (Ici_subset_Ici.mpr hs.1)
  have ht := constant_of_has_deriv_right_zero
    (S.continuous_realOperator_apply u).continuousOn hd _ (right_mem_Icc.mpr t.property)
  simpa [S, u, StronglyContinuousSemigroup.realOperator_def] using ht

/-- The symmetric Neumann semigroup preserves the normalized spatial integral. -/
theorem neumannSemigroupL2_integral (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0) (f : HeatL2 k a) :
    (∫ x, neumannSemigroupL2 hk ha t f x ∂relativeUniform k a) =
      ∫ x, f x ∂relativeUniform k a := by
  have := relativeUniform_prob hk ha
  have hcoe : heatL2Const hk ha 1 =ᵐ[relativeUniform k a] (fun _ => (1 : ℝ)) :=
    (memLp_const (μ := relativeUniform k a) (p := 2) 1).coeFn_toLp
  have hpair (v : HeatL2 k a) :
      ⟪v, heatL2Const hk ha 1⟫_ℝ = ∫ x, v x ∂relativeUniform k a := by
    rw [L2.inner_def]
    exact integral_congr_ae (hcoe.mono fun x hx =>
      (congrArg (fun r : ℝ => ⟪v x, r⟫_ℝ) hx).trans (by simp))
  rw [← hpair, neumannSemigroupL2_symmetric, neumannSemigroupL2_const, hpair]

private def heatL2Abs (f : HeatL2 k a) : HeatL2 k a :=
  f + (2 : ℝ) • Lp.negPart f

private theorem heatL2Abs_coe (f : HeatL2 k a) :
    heatL2Abs f =ᵐ[relativeUniform k a] fun x => |f x| := by
  unfold heatL2Abs
  filter_upwards [Lp.coeFn_add f ((2 : ℝ) • Lp.negPart f),
    Lp.coeFn_smul (2 : ℝ) (Lp.negPart f), Lp.coeFn_negPart_eq_max f] with x h₁ h₂ h₃
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  rcases le_total 0 (f x) with h | h
  · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]
    ring

private theorem smooth_abs_bounds (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |x| ≤ √(x ^ 2 + ε ^ 2) ∧ √(x ^ 2 + ε ^ 2) ≤ |x| + ε := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩

/-- The smooth absolute value has derivative of modulus at most one. -/
private theorem smooth_abs_gradient {f : V k → ℝ} {g : V k → V k}
    (hs : SmoothGradient f g) {ε : ℝ} (hε : 0 < ε) :
    SmoothGradient (fun x => √(f x ^ 2 + ε ^ 2))
      (fun x => (f x / √(f x ^ 2 + ε ^ 2)) • g x) := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hs.2 x).continuousAt
  have hp (x) : 0 < f x ^ 2 + ε ^ 2 := by positivity
  refine ⟨(hf.div ((hf.pow 2).add continuous_const).sqrt
    (fun x => (Real.sqrt_pos.mpr (hp x)).ne')).smul hs.1, fun x => ?_⟩
  have hd := (((hs.2 x).pow 2).add_const (ε ^ 2)).sqrt (hp x).ne'
  convert hd using 1
  ext v
  simp only [innerSL_apply_apply, real_inner_smul_left, smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private def smoothPositiveHeatGraph (k : ℕ) (a : ℝ) : Set (HeatGraphSpace k a) :=
  {z | ∃ (f : V k → ℝ) (g : V k → V k)
    (hf : MemLp f 2 (relativeUniform k a)) (hg : MemLp g 2 (relativeUniform k a)),
    SmoothGradient f g ∧ (∀ x, 0 ≤ f x) ∧ z = heatGraphPair hf hg}

private theorem smoothPositiveHeatGraph_mem {z : HeatGraphSpace k a}
    (hz : z ∈ smoothPositiveHeatGraph k a) : z ∈ neumannGraph k a := by
  obtain ⟨f, g, hf, hg, hs, _, rfl⟩ := hz
  change heatGraphPair hf hg ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a))
  exact subset_closure ⟨f, g, hf, hg, hs, rfl⟩

private theorem smoothHeatGraph_abs_approx (hk : 0 < k) (ha : 0 < a)
    {v : HeatGraphSpace k a} (hv : v ∈ smoothHeatGraph k a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ smoothPositiveHeatGraph k a, ‖z.fst - heatL2Abs v.fst‖ ≤ ε ∧
      ‖z.snd‖ ≤ ‖v.snd‖ := by
  have := relativeUniform_prob hk ha
  obtain ⟨f, g, hf, hg, hs, rfl⟩ := hv
  let F := fun x => √(f x ^ 2 + ε ^ 2)
  let G := fun x => (f x / √(f x ^ 2 + ε ^ 2)) • g x
  have hFG : SmoothGradient F G := smooth_abs_gradient hs hε
  have hF := continuous_memLp_relativeUniform hk ha
    (continuous_iff_continuousAt.mpr fun x => (hFG.2 x).continuousAt)
  have hG := continuous_memLp_relativeUniform hk ha hFG.1
  refine ⟨heatGraphPair hF hG, ?_, ?_, ?_⟩
  · exact ⟨F, G, hF, hG, hFG, fun _ => Real.sqrt_nonneg _, rfl⟩
  · change ‖hF.toLp F - heatL2Abs (hf.toLp f)‖ ≤ ε
    have hbound : ∀ᵐ x ∂relativeUniform k a,
        ‖(hF.toLp F - heatL2Abs (hf.toLp f)) x‖ ≤ ε := by
      filter_upwards [Lp.coeFn_sub (hF.toLp F) (heatL2Abs (hf.toLp f)), hF.coeFn_toLp,
        heatL2Abs_coe (hf.toLp f), hf.coeFn_toLp] with x h₁ h₂ h₃ h₄
      simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, Real.norm_eq_abs, F]
      obtain ⟨hl, hu⟩ := smooth_abs_bounds (f x) hε
      rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hε.le hbound
  · change ‖hG.toLp G‖ ≤ ‖hg.toLp g‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hG.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂, show G x = _ from rfl, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (div_le_one (by positivity)).mpr (smooth_abs_bounds (f x) hε).1

/-- Testing the form against smooth absolute values, followed by closure in
both graph coordinates. No chain rule for weak derivatives is assumed. -/
private theorem heatL2Abs_form_lower (hk : 0 < k) (ha : 0 < a)
    {b : HeatL2 k a} {g : Lp (V k) 2 (relativeUniform k a)}
    (hform : ∀ z ∈ neumannGraph k a, ⟪b, z.fst⟫_ℝ = -⟪g, z.snd⟫_ℝ)
    {v : HeatGraphSpace k a} (hv : v ∈ neumannGraph k a) :
    -(‖g‖ * ‖v.snd‖) ≤ ⟪b, heatL2Abs v.fst⟫_ℝ := by
  have hcont : Continuous (heatL2Abs (k := k) (a := a)) :=
    continuous_id.add (Lp.continuous_negPart.const_smul (2 : ℝ))
  have hclosed : IsClosed {z : HeatGraphSpace k a |
      -(‖g‖ * ‖z.snd‖) ≤ ⟪b, heatL2Abs z.fst⟫_ℝ} :=
    isClosed_le (continuous_const.mul (WithLp.continuous_snd 2 _ _).norm).neg
      (continuous_const.inner (hcont.comp (WithLp.continuous_fst 2 _ _)))
  change v ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a)) at hv
  refine closure_minimal ?_ hclosed hv
  intro w hw
  change -(‖g‖ * ‖w.snd‖) ≤ ⟪b, heatL2Abs w.fst⟫_ℝ
  have ht : Tendsto (fun ε : ℝ => -(‖g‖ * ‖w.snd‖) - ‖b‖ * ε) (𝓝[>] 0)
      (𝓝 (-(‖g‖ * ‖w.snd‖))) := by
    have ht' : Continuous (fun ε : ℝ => -(‖g‖ * ‖w.snd‖) - ‖b‖ * ε) := by fun_prop
    simpa only [mul_zero, sub_zero] using (ht'.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨z, hz, he, hn⟩ := smoothHeatGraph_abs_approx hk ha hw (show 0 < ε from hε)
  have hb := (le_abs_self _).trans ((abs_real_inner_le_norm b (z.fst - heatL2Abs w.fst)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)))
  have hg := (le_abs_self _).trans ((abs_real_inner_le_norm g z.snd).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  rw [inner_sub_right, hform z (smoothPositiveHeatGraph_mem hz)] at hb
  linarith

/-- The negative part pairs nonnegatively with the weak Laplacian. -/
theorem neumannGeneratorL2_inner_negPart (hk : 0 < k) (ha : 0 < a)
    (u : (neumannGeneratorL2 hk ha).domain) :
    0 ≤ ⟪neumannGeneratorL2 hk ha u, Lp.negPart (u : HeatL2 k a)⟫_ℝ := by
  obtain ⟨u, f, rfl⟩ := u
  let b := neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a f, ⟨f, rfl⟩⟩
  let p := neumannResolventPair k a f
  have hform (z) (hz : z ∈ neumannGraph k a) :
      ⟪b, z.fst⟫_ℝ = -⟪p.snd, z.snd⟫_ℝ := neumannLaplacianL2_form hk ha f hz
  have hp : p ∈ neumannGraph k a := neumannResolventPair_mem f
  have h := heatL2Abs_form_lower hk ha hform hp
  rw [heatL2Abs, inner_add_right, real_inner_smul_right, hform p hp,
    real_inner_self_eq_norm_sq] at h
  change 0 ≤ ⟪b, Lp.negPart p.fst⟫_ℝ
  nlinarith

private theorem heatL2_nonneg_iff_negPart_eq_zero (f : HeatL2 k a) :
    (∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) ↔ Lp.negPart f = 0 := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_negPart_eq_max f,
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := relativeUniform k a)] with x hx h₁ h₂
    exact h₁.trans ((max_eq_right (neg_nonpos.mpr hx)).trans h₂.symm)
  · intro h
    have he := Lp.coeFn_negPart_eq_max f
    rw [h] at he
    filter_upwards [he, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := relativeUniform k a)]
      with x h₁ h₂
    exact neg_nonpos.mp ((le_max_left _ _).trans (h₁.symm.trans h₂).le)

private theorem heatL2_inner_negPart_self (f : HeatL2 k a) :
    ⟪f, Lp.negPart f⟫_ℝ = -‖Lp.negPart f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_neg_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_negPart_eq_max f, Lp.coeFn_neg (Lp.negPart f)] with x h₁ h₂
  simp only [h₂, Pi.neg_apply, h₁]
  rcases le_total 0 (f x) with h | h
  · simp [max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_left (neg_nonneg.mpr h)]

/-- Every positive-parameter Neumann resolvent preserves almost-everywhere
nonnegativity for normalized volume. -/
theorem neumannGeneratorL2_resolvent_nonneg (hk : 0 < k) (ha : 0 < a)
    {lam : ℝ} (hlam : 0 < lam) {f : HeatL2 k a}
    (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) :
    ∀ᵐ x ∂relativeUniform k a, 0 ≤ LinearPMap.resolvent (neumannGeneratorL2 hk ha) lam f x := by
  let A := neumannGeneratorL2 hk ha
  let u := LinearPMap.resolvent A lam f
  have h := (neumannGeneratorL2_mDissipative hk ha).mem_resolventSet hlam
  let v : A.domain := ⟨u, LinearPMap.resolvent_mem_domain h f⟩
  have heq : lam • u - A v = f := LinearPMap.smul_sub_apply_resolvent h f
  have hpos : 0 ≤ ⟪f, Lp.negPart u⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf, Lp.coeFn_negPart_eq_max u] with x hx hx'
    rw [Real.inner_apply, hx']
    exact mul_nonneg hx (le_max_right _ _)
  rw [← heq, inner_sub_left, real_inner_smul_left, heatL2_inner_negPart_self] at hpos
  have hd : 0 ≤ ⟪A v, Lp.negPart u⟫_ℝ := neumannGeneratorL2_inner_negPart hk ha v
  apply (heatL2_nonneg_iff_negPart_eq_zero u).mpr
  by_contra hne
  have hlt := mul_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith

private theorem heatL2_nonneg_isClosed (k : ℕ) (a : ℝ) :
    IsClosed {f : HeatL2 k a | ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x} := by
  simp only [heatL2_nonneg_iff_negPart_eq_zero]
  exact isClosed_eq Lp.continuous_negPart continuous_const

private theorem heatL2_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {f : HeatL2 k a}
    (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) :
    ∀ᵐ x ∂relativeUniform k a, 0 ≤ (c • f) x := by
  filter_upwards [hf, Lp.coeFn_smul c f] with x hx he
  rw [he]
  exact mul_nonneg hc hx

private theorem exp_mem_closed_cone {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {C : Set H} (hc : IsClosed C)
    (h0 : (0 : H) ∈ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C)
    (B : H →L[ℝ] H) (hB : ∀ x ∈ C, B x ∈ C) {f : H} (hf : f ∈ C) :
    NormedSpace.exp B f ∈ C := by
  have hpow (n : ℕ) : (B ^ n) f ∈ C := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hB _ ih
  let v := fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (B ^ n) f
  have hv (n : ℕ) : v n ∈ C := hsmul _ (by positivity) _ (hpow n)
  have hsum : HasSum v (NormedSpace.exp B f) := by
    simpa only [v, ContinuousLinearMap.apply_apply, smul_apply] using
      (ContinuousLinearMap.apply ℝ H f).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  apply hc.mem_of_tendsto hsum.tendsto_sum_nat
  refine Eventually.of_forall fun n => ?_
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact hadd _ ih _ (hv n)

private theorem heatL2_exp_nonneg (B : HeatL2 k a →L[ℝ] HeatL2 k a)
    (hB : ∀ f : HeatL2 k a, (∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) →
      ∀ᵐ x ∂relativeUniform k a, 0 ≤ B f x)
    {f : HeatL2 k a} (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) :
    ∀ᵐ x ∂relativeUniform k a, 0 ≤ NormedSpace.exp B f x := by
  refine exp_mem_closed_cone (heatL2_nonneg_isClosed k a) ?_ ?_
    (fun _ hc _ hx => heatL2_smul_nonneg hc hx) B hB hf
  · exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := relativeUniform k a)).mono
      fun _ he => he.ge
  · intro u hu v hv
    change ∀ᵐ x ∂relativeUniform k a, 0 ≤ (u + v) x
    filter_upwards [hu, hv, Lp.coeFn_add u v] with x hx hy he
    rw [he]
    exact add_nonneg hx hy

/-- The Neumann semigroup preserves almost-everywhere nonnegativity. -/
theorem neumannSemigroupL2_nonneg (hk : 0 < k) (ha : 0 < a)
    (t : ℝ≥0) {f : HeatL2 k a} (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x) :
    ∀ᵐ x ∂relativeUniform k a, 0 ≤ neumannSemigroupL2 hk ha t f x := by
  have hm := neumannGeneratorL2_mDissipative hk ha
  have hd := neumannGeneratorL2_dense hk ha
  apply (heatL2_nonneg_isClosed k a).mem_of_tendsto (hm.tendsto_yosidaLimitSemigroup hd t f)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [exp_yosidaApproximation, ← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one,
    mul_apply_eq_comp, smul_apply, one_apply_eq_self]
  apply heatL2_smul_nonneg (Real.exp_nonneg _)
  refine heatL2_exp_nonneg _ (fun v hv => ?_) hf
  rw [smul_apply]
  exact heatL2_smul_nonneg (by positivity)
    (neumannGeneratorL2_resolvent_nonneg hk ha hlam hv)

/-- Comparison for arbitrary normalized L² data. -/
theorem neumannSemigroupL2_mono (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0)
    {f g : HeatL2 k a} (hfg : ∀ᵐ x ∂relativeUniform k a, f x ≤ g x) :
    ∀ᵐ x ∂relativeUniform k a, neumannSemigroupL2 hk ha t f x ≤
      neumannSemigroupL2 hk ha t g x := by
  have h : ∀ᵐ x ∂relativeUniform k a, 0 ≤ (g - f) x := by
    filter_upwards [Lp.coeFn_sub g f, hfg] with x he hx
    rw [he, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have h' := neumannSemigroupL2_nonneg hk ha t h
  rw [map_sub] at h'
  filter_upwards [Lp.coeFn_sub (neumannSemigroupL2 hk ha t g) (neumannSemigroupL2 hk ha t f),
    h'] with x he hx
  rw [he, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

/-- Preservation of any constant interval, in particular the Markov interval
[0,1], follows from comparison and conservation of constants. -/
theorem neumannSemigroupL2_mem_Icc (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0)
    {f : HeatL2 k a} {c d : ℝ} (hf : ∀ᵐ x ∂relativeUniform k a, f x ∈ Icc c d) :
    ∀ᵐ x ∂relativeUniform k a, neumannSemigroupL2 hk ha t f x ∈ Icc c d := by
  have := relativeUniform_prob hk ha
  have hc (r : ℝ) : heatL2Const hk ha r =ᵐ[relativeUniform k a] fun _ => r :=
    (memLp_const (μ := relativeUniform k a) (p := 2) r).coeFn_toLp
  have hl := neumannSemigroupL2_mono hk ha t (f := heatL2Const hk ha c) (g := f)
    (by filter_upwards [hc c, hf] with x hx hy; exact hx.le.trans hy.1)
  have hu := neumannSemigroupL2_mono hk ha t (f := f) (g := heatL2Const hk ha d)
    (by filter_upwards [hc d, hf] with x hx hy; exact hy.2.trans hx.ge)
  rw [neumannSemigroupL2_const] at hl hu
  filter_upwards [hc c, hc d, hl, hu] with x hx hy hl' hu'
  exact ⟨hx.ge.trans hl', hu'.trans hy.le⟩

section WeakEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A weakly continuous velocity is bounded on compact intervals. Scalar
mean-value estimates then control the strong increments of the curve. -/
private theorem weak_orbit_lipschitz {y z : ℝ → H}
    (hy : ∀ v, ContinuousOn (fun t => ⟪y t, v⟫_ℝ) (Ici 0))
    (hz : ∀ v, ContinuousOn (fun t => ⟪z t, v⟫_ℝ) (Ici 0))
    (hd : ∀ v t, 0 < t → HasDerivAt (fun s => ⟪y s, v⟫_ℝ) ⟪z t, v⟫_ℝ t)
    {T : ℝ} (hT : 0 ≤ T) : ∃ C, LipschitzOnWith C y (Icc 0 T) := by
  let A : Icc 0 T → H →L[ℝ] ℝ := fun t => innerSL ℝ (z t)
  have hbd (v : H) : ∃ C : ℝ, ∀ t, ‖A t v‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      ((hz v).mono Icc_subset_Ici_self)
    exact ⟨C, fun t => hC t t.property⟩
  obtain ⟨B, hB⟩ := banach_steinhaus hbd
  have hB' (t : ℝ) (ht : t ∈ Icc 0 T) : ‖z t‖ ≤ B := by
    simpa only [A, innerSL_apply_norm] using hB ⟨t, ht⟩
  have hB₀ := (norm_nonneg _).trans (hB' 0 (left_mem_Icc.mpr hT))
  have hinc (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
      dist (y t) (y s) ≤ B * dist t s := by
    let v := y t - y s
    have hdiff (r) (hr : r ∈ interior (Icc 0 T)) :
        HasDerivAt (fun q => ⟪y q, v⟫_ℝ) ⟪z r, v⟫_ℝ r := by
      rw [interior_Icc] at hr
      exact hd v r hr.1
    have hle := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le
      ((hy v).mono Icc_subset_Ici_self)
      (fun r hr => (hdiff r hr).differentiableAt.differentiableWithinAt)
      (C := B * ‖v‖) (fun r hr => by
        rw [(hdiff r hr).deriv]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm (z r) v).trans
          (mul_le_mul_of_nonneg_right (hB' r (interior_subset hr)) (norm_nonneg _))))
      s hs t ht hst
    rw [← inner_sub_left, show y t - y s = v from rfl, real_inner_self_eq_norm_sq] at hle
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
    change ‖v‖ ≤ B * (t - s)
    rcases (norm_nonneg v).eq_or_lt with hv | hv
    · rw [← hv]
      exact mul_nonneg hB₀ (sub_nonneg.mpr hst)
    · exact (mul_le_mul_iff_left₀ hv).mp (by nlinarith)
  refine ⟨⟨B, hB₀⟩, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs t ht
  rcases le_total t s with h | h
  · exact hinc t ht s hs h
  · rw [dist_comm, dist_comm s t]
    exact hinc s hs t ht h

omit [CompleteSpace H] in
private theorem weak_orbit_energy_deriv {y z : ℝ → H} {T t : ℝ} {C : ℝ≥0}
    (hlip : LipschitzOnWith C y (Icc 0 T))
    (hd : ∀ v, HasDerivAt (fun s => ⟪y s, v⟫_ℝ) ⟪z t, v⟫_ℝ t)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ‖y s‖ ^ 2) (2 * ⟪z t, y t⟫_ℝ) t := by
  have herr : Tendsto (fun s => ‖y s - y t‖ ^ 2 / (s - t)) (𝓝[≠] t) (𝓝 0) := by
    have h0 : Tendsto (fun s => (C : ℝ) ^ 2 * |s - t|) (𝓝[≠] t) (𝓝 0) := by
      have hcont : Continuous (fun s => (C : ℝ) ^ 2 * |s - t|) := by fun_prop
      simpa using (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))
    apply squeeze_zero_norm' _ h0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      self_mem_nhdsWithin] with s hs hst
    have hb := hlip.dist_le_mul s hs t (Ioo_subset_Icc_self ht)
    rw [dist_eq_norm, Real.dist_eq] at hb
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _)]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (show s ≠ t from hst)))).mpr
    calc
      _ ≤ ((C : ℝ) * |s - t|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := by ring
  rw [hasDerivAt_iff_tendsto_slope]
  have h := ((hd (y t)).tendsto_slope.const_mul (2 : ℝ)).add herr
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with s
  simp only [slope_def_field, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

private theorem weak_orbit_zero {y z : ℝ → H}
    (hy : ∀ v, ContinuousOn (fun t => ⟪y t, v⟫_ℝ) (Ici 0))
    (hz : ∀ v, ContinuousOn (fun t => ⟪z t, v⟫_ℝ) (Ici 0))
    (hd : ∀ v t, 0 < t → HasDerivAt (fun s => ⟪y s, v⟫_ℝ) ⟪z t, v⟫_ℝ t)
    (hdis : ∀ t, 0 < t → ⟪z t, y t⟫_ℝ ≤ 0)
    (hzero : y 0 = 0) (T : ℝ) (hT : 0 ≤ T) : y T = 0 := by
  obtain ⟨C, hC⟩ := weak_orbit_lipschitz hy hz hd hT
  have hd' (t) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt (fun s => ‖y s‖ ^ 2) (2 * ⟪z t, y t⟫_ℝ) t := by
    rw [interior_Icc] at ht
    exact weak_orbit_energy_deriv hC (fun v => hd v t ht.1) ht
  have ha : AntitoneOn (fun s => ‖y s‖ ^ 2) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hC.continuousOn.norm.pow 2)
      (fun t ht => (hd' t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd' t ht).deriv]
        rw [interior_Icc] at ht
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdis t ht.1))
  have hn := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change ‖y T‖ ^ 2 ≤ ‖y 0‖ ^ 2 at hn
  rw [hzero, norm_zero] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (y T)])

end WeakEnergy

/-- Testing only with unit-resolvent data suffices for uniqueness. This
formulation also makes sense for the semigroup before proving smoothing. -/
private def ResolvedOrbit (u : ℝ → HeatL2 k a) : Prop :=
  ∀ v : HeatL2 k a,
    ContinuousOn (fun t => ⟪neumannResolventL2 k a (u t), v⟫_ℝ) (Ici 0) ∧
    ∀ t > 0, HasDerivAt (fun s => ⟪neumannResolventL2 k a (u s), v⟫_ℝ)
      ⟪neumannResolventL2 k a (u t) - u t, v⟫_ℝ t

private theorem ResolvedOrbit.sub {u v : ℝ → HeatL2 k a}
    (hu : ResolvedOrbit u) (hv : ResolvedOrbit v) :
    ResolvedOrbit (fun t => u t - v t) := by
  intro w
  simp only [map_sub]
  have heq (t) : neumannResolventL2 k a (u t) - neumannResolventL2 k a (v t) -
      (u t - v t) = (neumannResolventL2 k a (u t) - u t) -
        (neumannResolventL2 k a (v t) - v t) := by abel
  simp only [heq, inner_sub_left]
  refine ⟨(hu w).1.sub (hv w).1, fun t ht => ?_⟩
  have hd := ((hu w).2 t ht).sub ((hv w).2 t ht)
  simp only [inner_sub_left] at hd
  exact hd

private theorem ResolvedOrbit.eq_zero (hk : 0 < k) (ha : 0 < a)
    {u : ℝ → HeatL2 k a} (hu : ResolvedOrbit u) (h0 : u 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) : u t = 0 := by
  let R := neumannResolventL2 k a
  let y := fun s => R (R (u s))
  let z := fun s => y s - R (u s)
  have hy (v) : ContinuousOn (fun s => ⟪y s, v⟫_ℝ) (Ici 0) := by
    apply (hu (R v)).1.congr
    intro s _
    exact neumannResolventL2_symmetric (R (u s)) v
  have hz (v) : ContinuousOn (fun s => ⟪z s, v⟫_ℝ) (Ici 0) := by
    simp only [z, inner_sub_left]
    exact (hy v).sub (hu v).1
  have hd (v) (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r => ⟪y r, v⟫_ℝ) ⟪z s, v⟫_ℝ s := by
    have hval : ⟪z s, v⟫_ℝ = ⟪R (u s) - u s, R v⟫_ℝ := by
      rw [← neumannResolventL2_symmetric (R (u s) - u s) v, map_sub]
    rw [hval]
    exact ((hu (R v)).2 s hs).congr_of_eventuallyEq
      (Eventually.of_forall (fun r => neumannResolventL2_symmetric (R (u r)) v))
  have hdis (s : ℝ) (_ : 0 < s) : ⟪z s, y s⟫_ℝ ≤ 0 := by
    have h := neumannLaplacianL2_dissipative hk ha ⟨R (R (u s)), ⟨R (u s), rfl⟩⟩
    rw [neumannLaplacianL2_apply_resolvent hk ha (R (u s))] at h
    exact h
  have he := weak_orbit_zero hy hz hd hdis (by simp [y, h0]) t ht
  apply neumannResolventL2_injective hk ha
  apply neumannResolventL2_injective hk ha
  rw [map_zero, map_zero]
  exact he

private theorem neumannSemigroupL2_resolvedOrbit (hk : 0 < k) (ha : 0 < a)
    (f : HeatL2 k a) :
    ResolvedOrbit (fun t => neumannSemigroupL2 hk ha t.toNNReal f) := by
  let S := (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup
  let R := neumannResolventL2 k a
  have hgen : S.generator = neumannGeneratorL2 hk ha := neumannSemigroupL2_generator hk ha
  intro v
  have heq (s : ℝ) : ⟪R (neumannSemigroupL2 hk ha s.toNNReal f), v⟫_ℝ =
      ⟪f, S.realOperator s (R v)⟫_ℝ := by
    rw [neumannResolventL2_symmetric, neumannSemigroupL2_symmetric, S.realOperator_def]
    simp only [S, R, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  refine ⟨(continuous_const.inner (S.continuous_realOperator_apply (R v))).continuousOn.congr
    (fun s _ => heq s), fun t ht => ?_⟩
  have hxA : R v ∈ (neumannGeneratorL2 hk ha).domain := ⟨v, rfl⟩
  let x : S.domain := ⟨R v, by rw [← S.generator_domain, hgen]; exact hxA⟩
  have hx : (x : HeatL2 k a) ∈ S.generator.domain := by
    rw [S.generator_domain]
    exact x.property
  have hA : S.generator ⟨x, hx⟩ = R v - v :=
    (generator_apply_congr hgen (R v) hx hxA).trans
      (neumannLaplacianL2_apply_resolvent hk ha v)
  have hd := (S.realOperator_hasDerivWithinAt_Ici x ht.le).hasDerivAt (Ici_mem_nhds ht)
  rw [S.realOperator_generator_map x, hA] at hd
  have hd' := HasDerivAt.inner ℝ (hasDerivAt_const t f) hd
  rw [inner_zero_left, add_zero] at hd'
  have hv : ⟪neumannResolventL2 k a (neumannSemigroupL2 hk ha t.toNNReal f) -
      neumannSemigroupL2 hk ha t.toNNReal f, v⟫_ℝ = ⟪f, S.realOperator t (R v - v)⟫_ℝ := by
    rw [inner_sub_left, neumannResolventL2_symmetric, ← inner_sub_right,
      neumannSemigroupL2_symmetric, S.realOperator_def]
    simp only [S, R, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hv]
  exact hd'.congr_of_eventuallyEq (Eventually.of_forall heq)

private theorem WeakNeumann.resolvedOrbit (hk : 0 < k) (ha : 0 < a)
    {f : V k → ℝ} {u : ℝ → V k → ℝ} (hu : WeakNeumann a f u)
    {U : ℝ → HeatL2 k a} (hU : ∀ t ≥ 0, U t =ᵐ[relativeUniform k a] u t) :
    ResolvedOrbit U := by
  obtain ⟨g, hg, hweak⟩ := hu.gradient
  intro v
  let p := neumannResolventPair k a v
  have hp : HeatSobolev a p.fst p.snd := neumannResolventPair_heatSobolev hk ha v
  have heq (s : ℝ) (hs : 0 ≤ s) :
      ⟪neumannResolventL2 k a (U s), v⟫_ℝ =
        ∫ x, u s x * p.fst x ∂relativeUniform k a := by
    rw [neumannResolventL2_symmetric, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU s hs] with x hx
    rw [hx, Real.inner_apply]
    rfl
  have h := hweak p.fst p.snd hp
  refine ⟨h.1.congr (fun s hs => heq s hs), fun t ht => ?_⟩
  have hval : ⟪neumannResolventL2 k a (U t) - U t, v⟫_ℝ =
      -(∫ x, ⟪g t x, p.snd x⟫_ℝ ∂relativeUniform k a) := by
    have hform := neumannResolventPair_integral hk ha v (hg t ht)
    have hv : ⟪U t, v⟫_ℝ = ∫ x, v x * u t x ∂relativeUniform k a := by
      rw [real_inner_comm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hU t ht.le] with x hx
      rw [hx, Real.inner_apply]
    rw [inner_sub_left, heq t ht.le, hv]
    simp only [mul_comm (u t _), real_inner_comm _ (g t _), p]
    linarith
  rw [hval]
  apply (h.2 t ht).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ht] with s hs
  exact heq s hs

/-- The scalar weak equation of HeatAPI determines the L² orbit, with no
additional assumption of strong time continuity or time integrability. -/
theorem WeakNeumann.ae_eq_semigroupL2 (hk : 0 < k) (ha : 0 < a)
    {f : V k → ℝ} {u : ℝ → V k → ℝ} (hu : WeakNeumann a f u)
    (hf : MemLp f 2 (relativeUniform k a)) (t : ℝ) (ht : 0 ≤ t) :
    u t =ᵐ[relativeUniform k a] neumannSemigroupL2 hk ha t.toNNReal (hf.toLp f) := by
  classical
  have hu0 : u 0 =ᵐ[relativeUniform k a] f := ae_relativeBody.mono hu.initial
  have hmem (s : ℝ) (hs : 0 ≤ s) : MemLp (u s) 2 (relativeUniform k a) := by
    rcases hs.eq_or_lt with rfl | hs
    · exact (memLp_congr_ae hu0).mpr hf
    · obtain ⟨g, hg, _⟩ := hu.gradient
      exact (hg s hs).1
  let U := fun s => if h : 0 ≤ s then (hmem s h).toLp (u s) else (0 : HeatL2 k a)
  have hU (s) (hs : 0 ≤ s) : U s =ᵐ[relativeUniform k a] u s := by
    dsimp only [U]
    rw [dite_eq_left hs]
    exact (hmem s hs).coeFn_toLp
  let Vt := fun s : ℝ => neumannSemigroupL2 hk ha s.toNNReal (hf.toLp f)
  have h0 : U 0 - Vt 0 = 0 := by
    have hv : Vt 0 = hf.toLp f := by
      simpa only [Vt, StronglyContinuousSemigroup.realOperator_def,
        ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
        (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup.realOperator_zero_apply
          (hf.toLp f)
    rw [hv, sub_eq_zero]
    exact Lp.ext (((hU 0 le_rfl).trans hu0).trans hf.coeFn_toLp.symm)
  have hdiff : ResolvedOrbit (fun s => U s - Vt s) :=
    (hu.resolvedOrbit hk ha hU).sub (neumannSemigroupL2_resolvedOrbit hk ha (hf.toLp f))
  have he : U t = Vt t := sub_eq_zero.mp (hdiff.eq_zero hk ha h0 t ht)
  exact (hU t ht).symm.trans (EventuallyEq.of_eq (congrArg (fun w : HeatL2 k a =>
    (w : V k → ℝ)) he))

/-- Uniqueness in the exact weak solution class used for transport and
symmetry, including every boundary point by continuity and full support. -/
theorem neumannUnique (hk : 0 < k) (ha : 0 < a) : NeumannUnique k a := by
  intro f u v hu hv t ht
  have hf := continuous_memLp_relativeUniform hk ha f.continuous
  exact relativeUniform_eqOn_of_ae_eq hk ha (hu.spatial t ht) (hv.spatial t ht)
    ((hu.ae_eq_semigroupL2 hk ha hf t ht).trans (hv.ae_eq_semigroupL2 hk ha hf t ht).symm)

/-- Two Neumann realizations have the same transition law at every starting
point of the closed body. -/
theorem NeumannSpec.eqOn (hk : 0 < k) (ha : 0 < a) {P Q : HeatKernel k}
    (hP : NeumannSpec k a P) (hQ : NeumannSpec k a Q) (t : ℝ≥0) :
    EqOn (P t : V k → Measure (V k)) (Q t) (relativeBody k a) := by
  have := hP.markov t
  have := hQ.markov t
  intro x hx
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  simpa only [Real.toNNReal_coe] using
    neumannUnique hk ha f _ _ (hP.weak f) (hQ.weak f) t t.property hx

section Smoothing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The scalar correlation has a second derivative even if the starting
vector belongs only to the first generator domain. -/
private theorem symmetric_orbit_velocity_bound (S : ContractionSemigroup H)
    (hsym : ∀ (s : ℝ) (f g : H),
      ⟪S.realOperator s f, g⟫_ℝ = ⟪f, S.realOperator s g⟫_ℝ)
    (x : S.generator.domain) {t : ℝ} (ht : 0 < t) :
    t * ‖S.realOperator t (S.generator x)‖ ≤ ‖(x : H)‖ := by
  let x₀ : S.domain := ⟨x, by rw [← S.generator_domain]; exact x.property⟩
  let f := (x : H)
  let b := S.generator x
  let G := fun r => ⟪S.realOperator r f, f⟫_ℝ
  let D := fun r => ⟪S.realOperator r f, b⟫_ℝ
  let DD := fun r => ⟪S.realOperator r b, b⟫_ℝ
  have hcont : Continuous G := (S.continuous_realOperator_apply f).inner continuous_const
  have hdcont : Continuous D := (S.continuous_realOperator_apply f).inner continuous_const
  have hder (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun s => S.realOperator s f) (S.realOperator r b) r := by
    have h := (S.realOperator_hasDerivWithinAt_Ici x₀ hr.le).hasDerivAt (Ici_mem_nhds hr)
    rw [S.realOperator_generator_map x₀] at h
    exact h
  have hG (r : ℝ) (hr : 0 < r) : HasDerivAt G (D r) r := by
    have h := HasDerivAt.inner ℝ (hder r hr) (hasDerivAt_const r f)
    rw [inner_zero_right, zero_add, hsym r b f, real_inner_comm] at h
    exact h
  have hD (r : ℝ) (hr : 0 < r) : HasDerivAt D (DD r) r := by
    have h := HasDerivAt.inner ℝ (hder r hr) (hasDerivAt_const r b)
    rw [inner_zero_right, zero_add] at h
    exact h
  have hcorr (r : ℝ) (hr : 0 ≤ r) (v : H) :
      ⟪S.realOperator r v, v⟫_ℝ = ‖S.realOperator (r / 2) v‖ ^ 2 := by
    have hi := S.realOperator_add_apply (r / 2) (r / 2) (by positivity)
      (by positivity) v
    rw [add_halves] at hi
    rw [hi, hsym, real_inner_self_eq_norm_sq]
  have hdmono : MonotoneOn D (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdcont.continuousOn
    · intro r hr
      rw [interior_Ici] at hr
      exact (hD r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hD r hr).deriv]
      exact (sq_nonneg _).trans_eq (hcorr r (le_of_lt hr) b).symm
  have ht' : t ≤ t + t := le_add_of_nonneg_right ht.le
  have hdend : D (t + t) ≤ 0 := by
    have h := S.real_inner_generator_nonpos
      ⟨S.realOperator t x₀, by rw [S.generator_domain]; exact S.realOperator_mem_domain x₀.property⟩
    rw [S.realOperator_generator_map x₀] at h
    dsimp only [D]
    rw [S.realOperator_add_apply t t ht.le ht.le, hsym, real_inner_comm]
    exact h
  have hfirst : G t - G 0 ≤ D t * (t - 0) := by
    have hd (r : ℝ) (hr : r ∈ interior (Icc 0 t)) : HasDerivAt G (D r) r := by
      rw [interior_Icc] at hr
      exact hG r hr.1
    exact (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le hcont.continuousOn
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(hd r hr).deriv]
        exact hdmono (interior_subset hr).1 ht.le (interior_subset hr).2)
      _ (left_mem_Icc.mpr ht.le) _ (right_mem_Icc.mpr ht.le) ht.le
  have hsecond : ‖S.realOperator t b‖ ^ 2 * (t + t - t) ≤ D (t + t) - D t := by
    have hd (r : ℝ) (hr : r ∈ interior (Icc t (t + t))) : HasDerivAt D (DD r) r :=
      hD r (ht.trans_le (interior_subset hr).1)
    refine (convex_Icc t (t + t)).mul_sub_le_image_sub_of_le_deriv hdcont.continuousOn
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_) _ (left_mem_Icc.mpr ht') _ (right_mem_Icc.mpr ht') ht'
    have hrt : r ∈ Icc t (t + t) := interior_subset hr
    have hr₀ := ht.le.trans hrt.1
    rw [(hd r hr).deriv, show DD r = _ from hcorr r hr₀ b]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hsub : 0 ≤ t - r / 2 := by linarith [hrt.2]
    have hsem := S.realOperator_add_apply (t - r / 2) (r / 2) hsub (by positivity) b
    rw [sub_add_cancel] at hsem
    rw [hsem]
    exact ((S.realOperator _).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real _))
  have hg₀ : G 0 = ‖f‖ ^ 2 := by
    simp only [G, StronglyContinuousSemigroup.realOperator_zero_apply,
      real_inner_self_eq_norm_sq]
  have hgt : 0 ≤ G t := (sq_nonneg _).trans_eq (hcorr t ht.le f).symm
  change t * ‖S.realOperator t b‖ ≤ ‖f‖
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hsecond ht.le, mul_nonpos_of_nonpos_of_nonneg hdend ht.le]

private theorem symmetric_orbit_mem_domain (S : ContractionSemigroup H)
    (hsym : ∀ (s : ℝ) (f g : H),
      ⟪S.realOperator s f, g⟫_ℝ = ⟪f, S.realOperator s g⟫_ℝ)
    (hdense : Dense (S.generator.domain : Set H))
    (hclosed : IsClosed (range fun u : S.generator.domain => ((u : H), S.generator u)))
    {t : ℝ} (ht : 0 < t) (f : H) :
    ∃ h : S.realOperator t f ∈ S.generator.domain,
      t * ‖S.generator ⟨S.realOperator t f, h⟩‖ ≤ ‖f‖ := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  let x := fun n => (⟨u n, hu n⟩ : S.generator.domain)
  let v := fun n => S.realOperator t (S.generator (x n))
  have hbound (i j : ℕ) : t * dist (v i) (v j) ≤ dist (u i) (u j) := by
    have h := symmetric_orbit_velocity_bound S hsym (x i - x j) ht
    rw [LinearPMap.map_sub, map_sub] at h
    rw [dist_eq_norm, dist_eq_norm]
    exact h
  have hcau : CauchySeq v := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (t * ε) (mul_pos ht hε)
    exact ⟨N, fun i hi j hj => (mul_lt_mul_iff_right₀ ht).mp
      ((hbound i j).trans_lt (hN i hi j hj))⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim' : Tendsto (fun n => (S.realOperator t (u n), v n)) atTop
      (𝓝 (S.realOperator t f, g)) :=
    (((S.realOperator t).continuous.tendsto f).comp hlim).prodMk_nhds hg
  have hmem : (S.realOperator t f, g) ∈
      range (fun y : S.generator.domain => ((y : H), S.generator y)) := by
    apply hclosed.mem_of_tendsto hlim'
    refine Eventually.of_forall fun n => ?_
    let x₀ : S.domain := ⟨u n, by rw [← S.generator_domain]; exact hu n⟩
    have hx₀ : S.realOperator t x₀ ∈ S.generator.domain := by
      rw [S.generator_domain]
      exact S.realOperator_mem_domain x₀.property
    exact ⟨⟨S.realOperator t x₀, hx₀⟩, Prod.ext rfl (S.realOperator_generator_map x₀)⟩
  have hnorm : t * ‖g‖ ≤ ‖f‖ := le_of_tendsto_of_tendsto'
    (hg.norm.const_mul t) hlim.norm (fun n => symmetric_orbit_velocity_bound S hsym (x n) ht)
  obtain ⟨⟨w, hw⟩, hwg⟩ := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwg
  exact ⟨hw, hnorm⟩

end Smoothing

/-- For arbitrary normalized L² data, positive time puts the heat orbit in
the weak Laplacian domain, with the bound t ‖Δ S(t) f‖ ≤ ‖f‖. -/
theorem neumannSemigroupL2_smoothing (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) :
    ∃ h : neumannSemigroupL2 hk ha t.toNNReal f ∈ (neumannGeneratorL2 hk ha).domain,
      t * ‖neumannGeneratorL2 hk ha ⟨neumannSemigroupL2 hk ha t.toNNReal f, h⟩‖ ≤ ‖f‖ := by
  let S := neumannSemigroupL2 hk ha
  have hgen : S.generator = neumannGeneratorL2 hk ha := neumannSemigroupL2_generator hk ha
  have hd : Dense (S.generator.domain : Set (HeatL2 k a)) := by
    rw [hgen]
    exact neumannGeneratorL2_dense hk ha
  have hc : IsClosed (range fun u : S.generator.domain =>
      ((u : HeatL2 k a), S.generator u)) := by
    rw [hgen]
    exact neumannLaplacianL2_graph_closed hk ha
  have hs := symmetric_orbit_mem_domain S (fun s u v => by
    rw [S.realOperator_def]
    exact neumannSemigroupL2_symmetric hk ha s.toNNReal u v) hd hc ht f
  rw [hgen, S.realOperator_def] at hs
  exact hs

/-- Every L² orbit has a strong time derivative at positive times. -/
theorem neumannSemigroupL2_hasDerivAt (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a)
    (h : neumannSemigroupL2 hk ha t.toNNReal f ∈ (neumannGeneratorL2 hk ha).domain) :
    HasDerivAt (fun s : ℝ => neumannSemigroupL2 hk ha s.toNNReal f)
      (neumannGeneratorL2 hk ha ⟨neumannSemigroupL2 hk ha t.toNNReal f, h⟩) t := by
  let S := (neumannSemigroupL2 hk ha).toStronglyContinuousSemigroup
  have hgen : S.generator = neumannGeneratorL2 hk ha := neumannSemigroupL2_generator hk ha
  have hs : S.realOperator t f ∈ S.generator.domain := by
    rw [hgen, S.realOperator_def]
    exact h
  have hmid : S.realOperator (t / 2) f ∈ S.domain := by
    rw [← S.generator_domain, hgen, S.realOperator_def]
    exact (neumannSemigroupL2_smoothing hk ha (half_pos ht) f).choose
  let x : S.domain := ⟨S.realOperator (t / 2) f, hmid⟩
  have heq (s : ℝ) (hs : t / 2 ≤ s) :
      S.realOperator (s - t / 2) x = S.realOperator s f := by
    change S.realOperator (s - t / 2) (S.realOperator (t / 2) f) = _
    rw [← S.realOperator_add_apply _ _ (sub_nonneg.mpr hs) (half_pos ht).le, sub_add_cancel]
  have ht' : 0 < t - t / 2 := by linarith
  have hd := (S.realOperator_hasDerivWithinAt_Ici x ht'.le).hasDerivAt (Ici_mem_nhds ht')
  have hgen' : S.generator ⟨S.realOperator (t - t / 2) x, by
      rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩ =
      S.generator ⟨S.realOperator t f, hs⟩ :=
    congrArg S.generator (Subtype.ext (heq t (by linarith)))
  rw [hgen'] at hd
  have hd' : HasDerivAt (fun s => S.realOperator s f) (S.generator ⟨S.realOperator t f, hs⟩) t := by
    apply (hd.comp_sub_const t (t / 2)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds (show t / 2 < t by linarith)] with s hst
    exact (heq s hst).symm
  simp only [S, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply] at hd'
  rw [generator_apply_congr hgen _ _ h] at hd'
  exact hd'

private theorem neumannSemigroupL2_resolvent_data (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) :
    ∃ z : HeatL2 k a, neumannResolventL2 k a z = neumannSemigroupL2 hk ha t.toNNReal f ∧
      HasDerivAt (fun s : ℝ => neumannSemigroupL2 hk ha s.toNNReal f)
        (neumannResolventL2 k a z - z) t := by
  obtain ⟨h, _⟩ := neumannSemigroupL2_smoothing hk ha ht f
  have hd := neumannSemigroupL2_hasDerivAt hk ha ht f h
  obtain ⟨z, hz⟩ : neumannSemigroupL2 hk ha t.toNNReal f ∈ (neumannResolventL2 k a).range := h
  refine ⟨z, hz, ?_⟩
  have heq : neumannGeneratorL2 hk ha ⟨neumannSemigroupL2 hk ha t.toNNReal f, ⟨z, hz⟩⟩ =
      neumannResolventL2 k a z - z := by
    calc
      _ = neumannLaplacianL2 hk ha ⟨neumannResolventL2 k a z, ⟨z, rfl⟩⟩ :=
        congrArg (neumannLaplacianL2 hk ha) (Subtype.ext hz.symm)
      _ = _ := neumannLaplacianL2_apply_resolvent hk ha z
  rw [heq] at hd
  exact hd

/-- Any continuous spatial representatives of the L² semigroup solve the
weak Neumann equation in precisely the test class of HeatAPI. -/
theorem WeakNeumann.of_ae_eq_semigroupL2 (hk : 0 < k) (ha : 0 < a)
    {f : V k → ℝ} {u : ℝ → V k → ℝ} (hf : MemLp f 2 (relativeUniform k a))
    (h0 : EqOn (u 0) f (relativeBody k a))
    (hc : ∀ t ≥ 0, ContinuousOn (u t) (relativeBody k a))
    (he : ∀ t : ℝ, 0 ≤ t →
      u t =ᵐ[relativeUniform k a] neumannSemigroupL2 hk ha t.toNNReal (hf.toLp f)) :
    WeakNeumann a f u := by
  classical
  let F := hf.toLp f
  let U := fun t : ℝ => neumannSemigroupL2 hk ha t.toNNReal F
  have hd (t : ℝ) (ht : 0 < t) := neumannSemigroupL2_resolvent_data hk ha ht F
  let z := fun t : ℝ => if h : 0 < t then (hd t h).choose else (0 : HeatL2 k a)
  have hz (t : ℝ) (ht : 0 < t) : neumannResolventL2 k a (z t) = U t ∧
      HasDerivAt U (neumannResolventL2 k a (z t) - z t) t := by
    simp only [z, dite_eq_left ht]
    exact (hd t ht).choose_spec
  let g := fun t => ((neumannResolventPair k a (z t)).snd : V k → V k)
  refine ⟨h0, hc, g, fun t ht => ?_, fun φ ψ hφ => ?_⟩
  · let p := neumannResolventPair k a (z t)
    have he' : u t =ᵐ[relativeUniform k a] p.fst := by
      have hh : p.fst = U t := (hz t ht).1
      rw [hh]
      exact he t ht.le
    have hu := (memLp_congr_ae he').mpr (Lp.memLp p.fst)
    have hg := Lp.memLp p.snd
    apply (neumannGraph_mem_iff_heatSobolev hk ha hu hg).mp
    have heq : hu.toLp (u t) = p.fst := Lp.ext (hu.coeFn_toLp.trans he')
    change WithLp.toLp 2 (hu.toLp (u t), hg.toLp p.snd) ∈ neumannGraph k a
    rw [heq, Lp.toLp_coeFn]
    exact neumannResolventPair_mem (z t)
  let v := hφ.1.toLp φ
  have hval (t : ℝ) (ht : 0 ≤ t) :
      (∫ x, u t x * φ x ∂relativeUniform k a) = ⟪U t, v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he t ht, hφ.1.coeFn_toLp] with x hx hφx
    rw [Real.inner_apply, hx]
    exact congrArg (U t x * ·) hφx.symm
  have hcont : Continuous U := by
    simpa only [U, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      (neumannSemigroupL2 hk ha).continuous_realOperator_apply F
  refine ⟨(hcont.inner (continuous_const (y := v))).continuousOn.congr
    (fun s hs => hval s hs), fun t ht => ?_⟩
  have hder := HasDerivAt.inner ℝ (hz t ht).2 (hasDerivAt_const t v)
  rw [inner_zero_right, zero_add] at hder
  have hpair (w : HeatL2 k a) :
      ⟪w, v⟫_ℝ = ∫ x, w x * φ x ∂relativeUniform k a := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hφ.1.coeFn_toLp] with x hx
    rw [Real.inner_apply]
    exact congrArg (w x * ·) hx
  have heq : ⟪neumannResolventL2 k a (z t) - z t, v⟫_ℝ =
      -(∫ x, ⟪g t x, ψ x⟫_ℝ ∂relativeUniform k a) := by
    rw [inner_sub_left, hpair, hpair]
    have hform := neumannResolventPair_integral hk ha (z t) hφ
    change (∫ x, neumannResolventL2 k a (z t) x * φ x ∂relativeUniform k a) +
      (∫ x, ⟪g t x, ψ x⟫_ℝ ∂relativeUniform k a) =
        ∫ x, z t x * φ x ∂relativeUniform k a at hform
    linarith
  rw [heq] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds ht] with s hs
  exact hval s hs

section CompactKernel

open scoped CompactlySupported BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
private theorem compact_kernel_measurable (μ : X → Measure X)
    [∀ x, IsProbabilityMeasure (μ x)]
    (hcont : ∀ f : C(X, ℝ), Continuous (fun x => ∫ y, f y ∂μ x)) :
    Measurable μ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (by rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed ?_
  intro F hF
  change IsClosed F at hF
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f : ℕ → C(X, ℝ) := fun n =>
    ⟨fun x => (thickenedIndicator (hδ n) F x : ℝ), by fun_prop⟩
  have hreal : Measurable (fun x => (μ x).real F) := by
    apply measurable_of_tendsto_metrizable (fun n => (hcont (f n)).measurable)
    apply tendsto_pi_nhds.mpr
    intro x
    exact tendsto_integral_thickenedIndicator_of_isClosed (μ x) hF hδ hlim
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    hreal.ennreal_ofReal

/-- The Riesz measures of the evaluation functionals of a positive unital
operator on a compact metric space form a Markov kernel. -/
private theorem compact_kernel_of_positive_map (T : C(X, ℝ) →ₚ[ℝ] C(X, ℝ))
    (h1 : T 1 = 1) :
    ∃ P : Kernel X X, IsMarkovKernel P ∧
      ∀ (x : X) (f : C(X, ℝ)), (∫ y, f y ∂P x) = T f x := by
  let L : X → C_c(X, ℝ) →ₚ[ℝ] ℝ := fun x =>
    { toFun := fun f => T f.toContinuousMap x
      map_add' := fun f g => by
        change T (f.toContinuousMap + g.toContinuousMap) x = _
        rw [map_add]
        rfl
      map_smul' := fun c f => by
        change T (c • f.toContinuousMap) x = _
        rw [map_smul]
        rfl
      monotone' := fun f g hfg =>
        (T.monotone (show f.toContinuousMap ≤ g.toContinuousMap from hfg)) x }
  let μ := fun x => RealRMK.rieszMeasure (L x)
  have htest (x) (f : C(X, ℝ)) : (∫ y, f y ∂μ x) = T f x :=
    RealRMK.integral_rieszMeasure (L x) (CompactlySupportedContinuousMap.continuousMapEquiv f)
  have hprob (x) : IsProbabilityMeasure (μ x) := by
    rw [isProbabilityMeasure_iff_real]
    have hc := htest x 1
    rw [h1] at hc
    simpa using hc
  have hmeas := compact_kernel_measurable μ (fun f =>
    (T f).continuous.congr fun x => (htest x f).symm)
  exact ⟨⟨μ, hmeas⟩, ⟨hprob⟩, htest⟩

end CompactKernel

section Feller

variable (hk : 0 < k) (ha : 0 < a)

include hk ha in
private theorem exists_heatRetract :
    ∃ r : V k → relativeBody k a, Measurable r ∧ ∀ x : relativeBody k a, r x = x :=
  (compact_relativeBody k a).measurableSet.exists_measurable_proj
    ⟨0, interior_subset (zero_mem_interior_relativeBody hk ha)⟩

private def heatRetract (hk : 0 < k) (ha : 0 < a) : V k → relativeBody k a :=
  (exists_heatRetract hk ha).choose

private theorem measurable_heatRetract : Measurable (heatRetract hk ha) :=
  (exists_heatRetract hk ha).choose_spec.1

private theorem heatRetract_eq (x : relativeBody k a) : heatRetract hk ha x = x :=
  (exists_heatRetract hk ha).choose_spec.2 x

private theorem continuousOn_heatRetract :
    ContinuousOn (heatRetract hk ha) (relativeBody k a) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_id.congr (fun x => (heatRetract_eq hk ha x).symm)

private theorem heat_representative_memLp (f : C(relativeBody k a, ℝ)) :
    MemLp (fun x => f (heatRetract hk ha x)) 2 (relativeUniform k a) := by
  have := relativeUniform_prob hk ha
  let : CompactSpace (relativeBody k a) := isCompact_iff_compactSpace.mp (compact_relativeBody k a)
  let F := BoundedContinuousFunction.mkOfCompact f
  exact MemLp.of_bound (f.continuous.measurable.comp
    (measurable_heatRetract hk ha)).aestronglyMeasurable ‖F‖
    (Eventually.of_forall fun x => F.norm_coe_le_norm (heatRetract hk ha x))

/-- A continuous function on the compact body, viewed as a normalized L²
class. The values chosen outside the body do not affect the class. -/
@[no_expose] def heatContinuousL2 (hk : 0 < k) (ha : 0 < a) :
    C(relativeBody k a, ℝ) →ₗ[ℝ] HeatL2 k a where
  toFun f := (heat_representative_memLp hk ha f).toLp _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem heatContinuousL2_coe (f : C(relativeBody k a, ℝ)) :
    heatContinuousL2 hk ha f =ᵐ[relativeUniform k a] fun x => f (heatRetract hk ha x) :=
  (heat_representative_memLp hk ha f).coeFn_toLp

theorem heatContinuousL2_restrict {f : V k → ℝ}
    (hf : MemLp f 2 (relativeUniform k a)) (hc : ContinuousOn f (relativeBody k a)) :
    heatContinuousL2 hk ha ⟨(relativeBody k a).domRestrict f, hc.domRestrict⟩ = hf.toLp f := by
  apply Lp.ext
  refine ((heatContinuousL2_coe hk ha _).trans ?_).trans hf.coeFn_toLp.symm
  filter_upwards [ae_relativeBody] with x hx
  change f (heatRetract hk ha x) = f x
  rw [heatRetract_eq hk ha ⟨x, hx⟩]

theorem heatContinuousL2_le_iff (f g : C(relativeBody k a, ℝ)) :
    (∀ᵐ x ∂relativeUniform k a, heatContinuousL2 hk ha f x ≤ heatContinuousL2 hk ha g x) ↔
      f ≤ g := by
  constructor
  · intro h
    have hf := f.continuous.comp_continuousOn (continuousOn_heatRetract hk ha)
    have hg := g.continuous.comp_continuousOn (continuousOn_heatRetract hk ha)
    have hmin : (f ∘ heatRetract hk ha) ⊓ (g ∘ heatRetract hk ha) =ᵐ[relativeUniform k a]
        (f ∘ heatRetract hk ha) := by
      filter_upwards [h, heatContinuousL2_coe hk ha f, heatContinuousL2_coe hk ha g]
        with x hx h₁ h₂
      exact min_eq_left (h₁.ge.trans (hx.trans h₂.le))
    intro x
    have he := relativeUniform_eqOn_of_ae_eq hk ha (hf.inf hg) hf hmin x.property
    simp only [Function.comp_apply, heatRetract_eq, inf_eq_left] at he
    exact he
  · intro h
    filter_upwards [heatContinuousL2_coe hk ha f, heatContinuousL2_coe hk ha g] with x h₁ h₂
    exact h₁.le.trans ((h _).trans h₂.ge)

theorem heatContinuousL2_injective : Function.Injective (heatContinuousL2 hk ha) := by
  intro f g he
  exact le_antisymm ((heatContinuousL2_le_iff hk ha f g).mp (by rw [he]; exact ae_of_all _ fun _ => le_rfl))
    ((heatContinuousL2_le_iff hk ha g f).mp (by rw [he]; exact ae_of_all _ fun _ => le_rfl))

/-- The remaining Feller regularity property is invariance of continuous
classes under the already constructed L² semigroup. -/
def NeumannFellerL2 (hk : 0 < k) (ha : 0 < a) : Prop :=
  ∀ (t : ℝ≥0) (f : C(relativeBody k a, ℝ)),
    ∃ g : C(relativeBody k a, ℝ),
      heatContinuousL2 hk ha g = neumannSemigroupL2 hk ha t (heatContinuousL2 hk ha f)

private theorem heatContinuousL2_one : heatContinuousL2 hk ha 1 = heatL2Const hk ha 1 := by
  have := relativeUniform_prob hk ha
  apply Lp.ext
  exact (heatContinuousL2_coe hk ha 1).trans
    (memLp_const (μ := relativeUniform k a) (p := 2) (1 : ℝ)).coeFn_toLp.symm

private theorem neumann_continuous_operators (hF : NeumannFellerL2 hk ha) :
    ∃ T : ℝ≥0 → C(relativeBody k a, ℝ) →ₚ[ℝ] C(relativeBody k a, ℝ),
      (∀ t, T t 1 = 1) ∧ ∀ t f, heatContinuousL2 hk ha (T t f) =
        neumannSemigroupL2 hk ha t (heatContinuousL2 hk ha f) := by
  choose A hA using hF
  have hinj := heatContinuousL2_injective hk ha
  let T : ℝ≥0 → C(relativeBody k a, ℝ) →ₚ[ℝ] C(relativeBody k a, ℝ) := fun t =>
    { toFun := A t
      map_add' := fun f g => by
        apply hinj
        rw [hA, map_add, map_add, map_add, hA, hA]
      map_smul' := fun c f => by
        apply hinj
        rw [RingHom.id_apply, hA, map_smul, map_smul, map_smul, hA]
      monotone' := fun f g hfg => by
        apply (heatContinuousL2_le_iff hk ha _ _).mp
        rw [hA, hA]
        exact neumannSemigroupL2_mono hk ha t ((heatContinuousL2_le_iff hk ha f g).mpr hfg) }
  refine ⟨T, fun t => ?_, hA⟩
  change A t 1 = 1
  apply hinj
  rw [hA, heatContinuousL2_one, neumannSemigroupL2_const]

end Feller

/-- The continuous representatives determine the whole kernel, including
its zero-time and composition laws. No order or semigroup laws on the
continuous representatives are additional inputs. -/
theorem NeumannFellerL2.exists_neumannSpec (hk : 0 < k) (ha : 0 < a)
    (hF : NeumannFellerL2 hk ha) : ∃ P : HeatKernel k, NeumannSpec k a P := by
  let : CompactSpace (relativeBody k a) := isCompact_iff_compactSpace.mp (compact_relativeBody k a)
  obtain ⟨T, h1, hT⟩ := neumann_continuous_operators hk ha hF
  have ht0 (f) : T 0 f = f := by
    apply heatContinuousL2_injective hk ha
    rw [hT]
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      (neumannSemigroupL2 hk ha).map_zero_apply (heatContinuousL2 hk ha f)
  have htadd (s t) (f) : T (s + t) f = T s (T t f) := by
    apply heatContinuousL2_injective hk ha
    rw [hT, hT, hT]
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      (neumannSemigroupL2 hk ha).map_add_apply s t (heatContinuousL2 hk ha f)
  choose Q hQ htest using fun t => compact_kernel_of_positive_map (T t) (h1 t)
  let r := heatRetract hk ha
  have hr : Measurable r := measurable_heatRetract hk ha
  let ι : relativeBody k a → V k := Subtype.val
  have hι : Measurable ι := measurable_subtype_coe
  let P : HeatKernel k := fun t => ((Q t).comap r hr).map ι
  have hP (t) : IsMarkovKernel (P t) := by
    have := hQ t
    exact Kernel.IsMarkovKernel.map ((Q t).comap r hr) hι
  have hact (t : ℝ≥0) (x : V k) (f : V k → ℝ) (hf : Measurable f)
      (g : C(relativeBody k a, ℝ)) (heq : ∀ y, f (ι y) = g y) :
      (∫ y, f y ∂P t x) = T t g (r x) := by
    dsimp only [P]
    rw [Kernel.map_apply _ hι, Kernel.comap_apply,
      integral_map hι.aemeasurable hf.aestronglyMeasurable]
    simp_rw [heq]
    exact htest t (r x) g
  let res := fun f : BoundedContinuousFunction (V k) ℝ =>
    (⟨fun y => f y, f.continuous.comp continuous_subtype_val⟩ : C(relativeBody k a, ℝ))
  have hbc (t : ℝ≥0) (x : V k) (f : BoundedContinuousFunction (V k) ℝ) :
      (∫ y, f y ∂P t x) = T t (res f) (r x) :=
    hact t x f f.continuous.measurable (res f) (fun _ => rfl)
  have hzero (x : V k) (hx : x ∈ relativeBody k a) : P 0 x = Measure.dirac x := by
    have := hP 0
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [hbc, ht0, integral_dirac]
    have hrx : r x = ⟨x, hx⟩ := heatRetract_eq hk ha ⟨x, hx⟩
    rw [hrx]
    rfl
  refine ⟨P, hP, hzero, ?_, ?_, ?_⟩
  · intro t x _
    have hempty : ι ⁻¹' (relativeBody k a)ᶜ = ∅ := by
      ext y
      exact iff_of_false (fun h => h y.property) (notMem_empty _)
    dsimp only [P]
    rw [Kernel.map_apply' _ hι _ (compact_relativeBody k a).measurableSet.compl,
      hempty, measure_empty]
  · intro s t x _
    have := hP s
    have := hP t
    have := hP (s + t)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [hbc, htadd, Kernel.integral_comp (f.integrable _)]
    simp_rw [hbc t]
    exact (hact s x _ ((T t (res f)).continuous.measurable.comp hr) (T t (res f))
      (fun y => congrArg (T t (res f)) (heatRetract_eq hk ha y))).symm
  · intro f
    have hf := continuous_memLp_relativeUniform hk ha f.continuous
    apply WeakNeumann.of_ae_eq_semigroupL2 hk ha hf
    · intro x hx
      simp only [Real.toNNReal_zero, hzero x hx, integral_dirac]
    · intro t _
      simp_rw [hbc]
      exact (T t.toNNReal (res f)).continuous.comp_continuousOn (continuousOn_heatRetract hk ha)
    · intro t _
      have hrst : heatContinuousL2 hk ha (res f) = hf.toLp f :=
        heatContinuousL2_restrict hk ha hf f.continuous.continuousOn
      simp_rw [hbc]
      rw [← hrst, ← hT]
      exact (heatContinuousL2_coe hk ha _).symm

/-- Conversely, the weak kernel specification implies Feller regularity
for the constructed semigroup, by uniqueness on the full test class. -/
theorem NeumannSpec.fellerL2 (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) : NeumannFellerL2 hk ha := by
  let : CompactSpace (relativeBody k a) := isCompact_iff_compactSpace.mp (compact_relativeBody k a)
  intro t f
  obtain ⟨F, _, hF⟩ := (BoundedContinuousFunction.mkOfCompact f).exists_norm_eq_domRestrict_eq_of_closed
    (compact_relativeBody k a).isClosed
  have hF' : (⟨(relativeBody k a).domRestrict F,
      F.continuous.continuousOn.domRestrict⟩ : C(relativeBody k a, ℝ)) = f := by
    ext x
    exact DFunLike.congr_fun hF x
  have hmem := continuous_memLp_relativeUniform hk ha F.continuous
  have hres : heatContinuousL2 hk ha f = hmem.toLp F := by
    rw [← hF']
    exact heatContinuousL2_restrict hk ha hmem F.continuous.continuousOn
  let u := fun x => ∫ y, F y ∂P t x
  have hu : ContinuousOn u (relativeBody k a) := by
    have h := (hP.weak F).spatial (t : ℝ) t.property
    rw [Real.toNNReal_coe] at h
    exact h
  have he : u =ᵐ[relativeUniform k a] neumannSemigroupL2 hk ha t (hmem.toLp F) := by
    have h := (hP.weak F).ae_eq_semigroupL2 hk ha hmem t t.property
    rw [Real.toNNReal_coe] at h
    exact h
  let g : C(relativeBody k a, ℝ) := ⟨(relativeBody k a).domRestrict u, hu.domRestrict⟩
  refine ⟨g, ?_⟩
  rw [hres]
  apply Lp.ext
  refine ((heatContinuousL2_coe hk ha g).trans ?_).trans he
  filter_upwards [ae_relativeBody] with x hx
  have hrx : heatRetract hk ha x = ⟨x, hx⟩ := heatRetract_eq hk ha ⟨x, hx⟩
  exact congrArg g hrx

/-- Exact criterion for the existence part of HeatAPI. -/
theorem exists_neumannSpec_iff_fellerL2 (hk : 0 < k) (ha : 0 < a) :
    (∃ P : HeatKernel k, NeumannSpec k a P) ↔ NeumannFellerL2 hk ha :=
  ⟨fun ⟨_, hP⟩ => hP.fellerL2 hk ha, fun hF => hF.exists_neumannSpec hk ha⟩

/-- The normalized form sees no boundary mass. -/
theorem relativeUniform_frontier (k : ℕ) (a : ℝ) :
    relativeUniform k a (frontier (relativeBody k a)) = 0 := by
  rw [relativeUniform, smul_apply, smul_eq_mul,
    Measure.restrict_apply isClosed_frontier.measurableSet]
  have h := (convex_relativeBody k a).addHaar_frontier (volume : Measure (V k))
  rw [measure_mono_null (inter_subset_left (s := frontier (relativeBody k a))
    (t := relativeBody k a)) h, mul_zero]

private theorem continuous_heatCell (a : ℝ) (p : Cell k) :
    Continuous (fun x : V k => translate a x p) :=
  (PiLp.continuous_apply 2 (fun _ : Cell k => ℝ) p).comp continuous_translate

/-- In centered coordinates a point is interior exactly when all its
translated coordinates are strictly positive. -/
theorem mem_interior_relativeBody_iff (hk : 0 < k) (ha : 0 < a) (x : V k) :
    x ∈ interior (relativeBody k a) ↔ ∀ p, 0 < translate a x p := by
  constructor
  · intro hx p
    have h₀ : 0 < a / (k : ℝ) := div_pos ha (Nat.cast_pos.mpr hk)
    have hs : Tendsto (fun r : ℝ => r • x) (𝓝[>] 1) (𝓝 x) := by
      have hcont : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
      simpa using (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    have hgt : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
    have hrx' : ∀ᶠ r : ℝ in 𝓝[>] 1, r • x ∈ relativeBody k a :=
      hs (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨r, hr, hrx⟩ := (hgt.and hrx').exists
    have h := (mem_relativeBody _).mp hrx p
    change 0 ≤ a / (k : ℝ) + r * x.val p at h
    change 0 < a / (k : ℝ) + x.val p
    change 1 < r at hr
    nlinarith
  · intro hx
    have hev : ∀ᶠ y in 𝓝 x, ∀ p, 0 < translate a y p :=
      eventually_all.mpr fun p => (continuous_heatCell a p).continuousAt.eventually
        (lt_mem_nhds (hx p))
    exact mem_interior_iff_mem_nhds.mpr (hev.mono fun y hy =>
      (mem_relativeBody y).mpr fun p => (hy p).le)

/-- Identification of the boundary with the union of the zero-cell faces.
No enumeration of geometrically distinct labels is needed for this union. -/
theorem frontier_relativeBody_eq_iUnion (hk : 0 < k) (ha : 0 < a) :
    frontier (relativeBody k a) = ⋃ p : Cell k, zeroCellFace a p := by
  rw [frontier, (compact_relativeBody k a).isClosed.closure_eq]
  ext x
  rw [Set.mem_sdiff, mem_interior_relativeBody_iff hk ha, mem_iUnion]
  constructor
  · rintro ⟨hx, hn⟩
    push Not at hn
    obtain ⟨p, hp⟩ := hn
    exact ⟨p, hx, le_antisymm hp ((mem_relativeBody _).mp hx p)⟩
  · rintro ⟨p, hx, hp⟩
    exact ⟨hx, fun h => (h p).ne' hp⟩

/-- Each facet is contained in a bounded subset of a translated hyperplane.
Its Hausdorff measure in codimension one is finite. -/
theorem zeroCellFace_surface_lt_top (hk : 0 < k) (ha : 0 < a) (p : Cell k) :
    μH[(d k - 1 : ℕ)] (zeroCellFace a p) < ∞ := by
  by_cases h : (zeroCellFace a p).Nonempty
  · obtain ⟨x, _, hx⟩ := h
    let L : V k →ₗ[ℝ] ℝ :=
      { toFun := fun y => y.val p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change a / (k : ℝ) + L x = 0 at hx
    have hne : L x ≠ 0 := by linarith [div_pos ha (Nat.cast_pos.mpr hk)]
    have hsurj : Function.Surjective L := by
      intro c
      exact ⟨(c / L x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
    have hdim : Module.finrank ℝ L.ker = d k - 1 := by
      have hdim := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_V] at hdim
      omega
    obtain ⟨R, hR⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn
      (continuous_id.sub (continuous_const (y := x))).continuousOn
    let e := fun y : L.ker => (y : V k) + x
    have he : Isometry e := Isometry.of_dist_eq fun u v => by
      rw [show e u = (u : V k) + x from rfl, show e v = (v : V k) + x from rfl,
        dist_add_right]
      rfl
    have hsubset : zeroCellFace a p ⊆ e '' Metric.closedBall 0 R := by
      rintro y ⟨hy, hy₀⟩
      change a / (k : ℝ) + L y = 0 at hy₀
      have hmem : y - x ∈ L.ker := by
        rw [LinearMap.mem_ker, map_sub]
        linarith
      refine ⟨⟨y - x, hmem⟩, ?_, sub_add_cancel y x⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR y hy
    apply (measure_mono hsubset).trans_lt
    rw [he.hausdorffMeasure_image (Or.inl (by positivity)), ← hdim]
    exact (isCompact_closedBall _ _).measure_lt_top
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact ENNReal.zero_lt_top

theorem relativeSurface_finite (hk : 0 < k) (ha : 0 < a) :
    IsFiniteMeasure (relativeSurface k a) := by
  constructor
  rw [relativeSurface, Measure.restrict_apply_univ, frontier_relativeBody_eq_iUnion hk ha]
  simpa using (measure_biUnion_lt_top (μ := μH[(d k - 1 : ℕ)])
    (f := zeroCellFace a) (Set.finite_univ (α := Cell k))
    (fun p _ => zeroCellFace_surface_lt_top hk ha p))

/-- Orthogonality upgrades contraction of the gradient norm to convergence
of the gradients for positive elements of the resolvent domain. -/
private theorem positive_neumannResolventPair_closure (hk : 0 < k) (ha : 0 < a)
    (f : HeatL2 k a) (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a f x) :
    neumannResolventPair k a f ∈ closure (smoothPositiveHeatGraph k a) := by
  let z := neumannResolventPair k a f
  have hz : z ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a)) :=
    neumannResolventPair_mem f
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  choose w hpos herr hnorm using fun n => smoothHeatGraph_abs_approx hk ha (hv n) (hδ n)
  have habs : heatL2Abs z.fst = z.fst := by
    have hneg : Lp.negPart z.fst = 0 := (heatL2_nonneg_iff_negPart_eq_zero z.fst).mp hf
    rw [heatL2Abs, hneg, smul_zero, add_zero]
  have hcont : Continuous (heatL2Abs (k := k) (a := a)) :=
    continuous_id.add (Lp.continuous_negPart.const_smul (2 : ℝ))
  have hw : Tendsto (fun n => (w n).fst) atTop (𝓝 z.fst) := by
    have he : Tendsto (fun n => (w n).fst - heatL2Abs (v n).fst) atTop (𝓝 0) :=
      squeeze_zero_norm herr tendsto_one_div_add_atTop_nhds_zero_nat
    have ht := ((hcont.comp (WithLp.continuous_fst 2 _ _)).tendsto z).comp hlim
    simpa only [Function.comp_apply, habs, sub_add_cancel, zero_add] using he.add ht
  have hv' : Tendsto (fun n => (v n).snd) atTop (𝓝 z.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto z).comp hlim
  have hb : Tendsto (fun n => ‖z‖ ^ 2 - 2 * ⟪f, (w n).fst⟫_ℝ +
      (‖(w n).fst‖ ^ 2 + ‖(v n).snd‖ ^ 2)) atTop (𝓝 0) := by
    have he : ‖z‖ ^ 2 = ⟪f, z.fst⟫_ℝ :=
      (real_inner_self_eq_norm_sq z).symm.trans (neumannResolventPair_form f
        (neumannResolventPair_mem f))
    have he' : ‖z‖ ^ 2 - 2 * ⟪f, z.fst⟫_ℝ + (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) = 0 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, ← he]
      ring
    refine he' ▸ ?_
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul
      (tendsto_const_nhds.inner hw))).add ((hw.norm.pow 2).add (hv'.norm.pow 2))
  refine mem_closure_iff_seq_limit.mpr ⟨w, hpos, ?_⟩
  have hsq : Tendsto (fun n => ‖z - w n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hb
    have hi : ⟪z, w n⟫_ℝ = ⟪f, (w n).fst⟫_ℝ :=
      neumannResolventPair_form f (smoothPositiveHeatGraph_mem (hpos n))
    rw [norm_sub_sq_real, hi, WithLp.prod_norm_sq_eq_of_L2 (w n)]
    exact add_le_add le_rfl (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hnorm n) 2))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm, norm_sub_rev z]
    using hsq.sqrt

section RadialComparison

/-- Contraction towards any point of the body gives a submeasure after
including the Jacobian. This holds also for centers on lower-dimensional
faces. -/
private theorem heat_dilation_measure_le {x : V k} (hx : x ∈ relativeBody k a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (ENNReal.ofReal (r ^ d k) • relativeUniform k a).map
      (fun y => r • (y - x) + x) ≤ relativeUniform k a := by
  let H : V k → V k := fun y => r • (y - x) + x
  have hH : Continuous H := by unfold H; fun_prop
  have hmaps : MapsTo H (relativeBody k a) (relativeBody k a) := by
    intro y hy
    have he : H y = (1 - r) • x + r • y := by unfold H; module
    rw [he]
    exact convex_relativeBody k a hx hy (sub_nonneg.mpr hr') hr (by ring)
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hH.measurable hs, smul_apply, relativeUniform, smul_apply,
    smul_apply, Measure.restrict_apply (hH.measurable hs), Measure.restrict_apply hs,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  apply mul_le_mul_right
  have he : volume (H '' (H ⁻¹' s ∩ relativeBody k a)) =
      ENNReal.ofReal (r ^ d k) * volume (H ⁻¹' s ∩ relativeBody k a) := by
    have hH' : H = ⇑(AffineMap.homothety x r) := by
      ext1 y
      rw [AffineMap.homothety_apply]
      rfl
    rw [hH']
    simpa only [finrank_V, abs_of_nonneg (pow_nonneg hr _)] using!
      (Measure.addHaar_image_homothety volume x r (H ⁻¹' s ∩ relativeBody k a))
  rw [← he]
  exact measure_mono (image_subset_iff.mpr fun y hy => ⟨hy.1, hmaps hy.2⟩)

private theorem heat_dilation_integral_le (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {f : V k → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    r ^ d k * (∫ y, f (r • (y - x) + x) ∂relativeUniform k a) ≤
      ∫ y, f y ∂relativeUniform k a := by
  have := relativeUniform_prob hk ha
  have hint := (continuous_memLp_relativeUniform hk ha hf).integrable (by norm_num)
  have h := integral_mono_measure (heat_dilation_measure_le hx hr hr')
    (ae_of_all _ hn) hint
  have hmeas : Continuous (fun y : V k => r • (y - x) + x) := by fun_prop
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr _), smul_eq_mul] at h
  exact h

private theorem heat_dilation_deriv (hk : 0 < k) (ha : 0 < a) (x : V k)
    {f : V k → ℝ} {g : V k → V k} (hs : SmoothGradient f g) :
    HasDerivAt (fun r : ℝ => r ^ d k *
      ∫ y, f (r • (y - x) + x) ∂relativeUniform k a)
      ((d k : ℝ) * (∫ y, f y ∂relativeUniform k a) +
        ∫ y, ⟪g y, y - x⟫_ℝ ∂relativeUniform k a) 1 := by
  have := relativeUniform_prob hk ha
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hs.2 y).continuousAt
  have hg := hs.1
  let F := fun (r : ℝ) (y : V k) => f (r • (y - x) + x)
  let G := fun (r : ℝ) (y : V k) => ⟪g (r • (y - x) + x), y - x⟫_ℝ
  have hF (r) : Continuous (F r) := by unfold F; fun_prop
  have hG : Continuous (fun p : ℝ × V k => G p.1 p.2) := by unfold G; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2) |>.prod
    (compact_relativeBody k a)).exists_bound_of_continuousOn hG.continuousOn
  have hd (y : V k) (r : ℝ) : HasDerivAt (fun u => F u y) (G r y) r := by
    have h : HasDerivAt (fun u : ℝ => u • (y - x) + x) (y - x) r := by
      simpa using ((hasDerivAt_id' r).smul_const (y - x)).add_const x
    exact (hs.2 _).comp_hasDerivAt r h
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := relativeUniform k a) (F := F) (F' := G) (bound := fun _ => C)
    (Icc_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
    (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((continuous_memLp_relativeUniform hk ha (hF 1)).integrable (by norm_num))
    (show Continuous (G 1) by unfold G; fun_prop).aestronglyMeasurable
    (ae_relativeBody.mono fun y hy r hr => hC (r, y) ⟨hr, hy⟩) (integrable_const C)
    (ae_of_all _ fun y r _ => hd y r)).2
  simpa only [F, G, one_smul, sub_add_cancel, one_pow, mul_one, one_mul] using!
    (hasDerivAt_pow (d k) (1 : ℝ)).mul hderiv

private theorem heat_radial_divergence_nonneg (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) {f : V k → ℝ} {g : V k → V k}
    (hs : SmoothGradient f g) (hn : ∀ y, 0 ≤ f y) :
    0 ≤ (d k : ℝ) * (∫ y, f y ∂relativeUniform k a) +
      ∫ y, ⟪g y, y - x⟫_ℝ ∂relativeUniform k a := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hs.2 y).continuousAt
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp (heat_dilation_deriv hk ha x hs)).1
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
  simp only [slope_def_field, one_pow, one_smul, sub_add_cancel, one_mul]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (heat_dilation_integral_le hk ha hx hr'
    (show r < 1 from hr).le hf hn)) (sub_nonpos.mpr (show r < 1 from hr).le)

private theorem smoothGradient_mul {f u : V k → ℝ} {g v : V k → V k}
    (hf : SmoothGradient f g) (hu : SmoothGradient u v) :
    SmoothGradient (f * u) (fun y => f y • v y + u y • g y) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf.2 y).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu.2 y).continuousAt
  refine ⟨(cf.smul hu.1).add (cu.smul hf.1), fun y => ?_⟩
  convert (hf.2 y).mul (hu.2 y) using 1
  ext t
  simp

/-- The convex boundary has nonnegative radial flux. Only the domain
element needs a sign, the source of the resolvent can be arbitrary. -/
private theorem heat_radial_form (hk : 0 < k) (ha : 0 < a) {x : V k}
    (hx : x ∈ relativeBody k a) (f : HeatL2 k a)
    (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a f y)
    {φ : V k → ℝ} {ψ : V k → V k} (hs : SmoothGradient φ ψ) (hφ : ∀ y, 0 ≤ φ y)
    {b : HeatL2 k a} {c : Lp (V k) 2 (relativeUniform k a)}
    (hb : b =ᵐ[relativeUniform k a] fun y => (d k : ℝ) * φ y + ⟪ψ y, y - x⟫_ℝ)
    (hc : c =ᵐ[relativeUniform k a] fun y => φ y • (y - x)) :
    0 ≤ ⟪neumannResolventL2 k a f, b⟫_ℝ + ⟪(neumannResolventPair k a f).snd, c⟫_ℝ := by
  have := relativeUniform_prob hk ha
  have hc' : IsClosed {z : HeatGraphSpace k a | 0 ≤ ⟪z.fst, b⟫_ℝ + ⟪z.snd, c⟫_ℝ} :=
    isClosed_le continuous_const (((WithLp.continuous_fst 2 _ _).inner continuous_const).add
      ((WithLp.continuous_snd 2 _ _).inner continuous_const))
  refine closure_minimal ?_ hc' (positive_neumannResolventPair_closure hk ha f hf)
  rintro _ ⟨u, v, hu, hv, huv, hpos, rfl⟩
  have hp := smoothGradient_mul huv hs
  have hp' := heat_radial_divergence_nonneg hk ha hx hp
    (fun y => mul_nonneg (hpos y) (hφ y))
  have hi := (continuous_memLp_relativeUniform hk ha
    (continuous_iff_continuousAt.mpr fun y => (hp.2 y).continuousAt)).integrable (by norm_num)
  have hj : Integrable (fun y => ⟪u y • ψ y + φ y • v y, y - x⟫_ℝ)
      (relativeUniform k a) := (continuous_memLp_relativeUniform hk ha
    (hp.1.inner (𝕜 := ℝ) (continuous_id.sub (continuous_const (y := x))))).integrable
      (by norm_num)
  change 0 ≤ ⟪hu.toLp u, b⟫_ℝ + ⟪hv.toLp v, c⟫_ℝ
  refine hp'.trans_eq ?_
  rw [← integral_const_mul, ← integral_add (hi.const_mul _) hj, L2.inner_def,
    L2.inner_def, ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _)
      (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp, hb, hc] with y h₁ h₂ h₃ h₄
  simp only [Pi.mul_apply, h₁, h₂, h₃, h₄, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  ring

private theorem heat_radial_generator (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) (f : HeatL2 k a)
    (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a f y)
    {φ : V k → ℝ} {ψ : V k → V k} (hs : SmoothGradient φ ψ) (hφ : ∀ y, 0 ≤ φ y)
    {b : HeatL2 k a} (hb : b =ᵐ[relativeUniform k a]
      fun y => (d k : ℝ) * φ y + ⟪ψ y, y - x⟫_ℝ)
    {u : V k → ℝ} {v : V k → V k} (hu : MemLp u 2 (relativeUniform k a))
    (huv : SmoothGradient u v) (c : ℝ) (hc : ∀ y, c • v y = φ y • (y - x)) :
    c * ⟪neumannResolventL2 k a f - f, hu.toLp u⟫_ℝ ≤ ⟪neumannResolventL2 k a f, b⟫_ℝ := by
  have hv := continuous_memLp_relativeUniform hk ha huv.1
  have hmem : heatGraphPair hu hv ∈ neumannGraph k a := by
    change heatGraphPair hu hv ∈ closure (smoothHeatGraph k a : Set (HeatGraphSpace k a))
    exact subset_closure ⟨u, v, hu, hv, huv, rfl⟩
  have h := neumannLaplacianL2_form hk ha f hmem
  rw [neumannLaplacianL2_apply_resolvent] at h
  change ⟪neumannResolventL2 k a f - f, hu.toLp u⟫_ℝ =
    -⟪(neumannResolventPair k a f).snd, hv.toLp v⟫_ℝ at h
  have hcv : (c • hv.toLp v : Lp (V k) 2 (relativeUniform k a)) =ᵐ[relativeUniform k a]
      fun y => φ y • (y - x) := by
    filter_upwards [Lp.coeFn_smul c (hv.toLp v), hv.coeFn_toLp] with y h₁ h₂
    simp only [h₁, Pi.smul_apply, h₂, hc]
  have hpos := heat_radial_form hk ha hx f hf hs hφ hb hcv
  rw [real_inner_smul_right] at hpos
  rw [h]
  linarith

private theorem heatL2Const_coe (hk : 0 < k) (ha : 0 < a) (r : ℝ) :
    heatL2Const hk ha r =ᵐ[relativeUniform k a] fun _ => r := by
  have := relativeUniform_prob hk ha
  exact (memLp_const (μ := relativeUniform k a) (p := 2) r).coeFn_toLp

private theorem heatL2_le_of_test {u v : HeatL2 k a}
    (h : ∀ f : HeatL2 k a, (∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) →
      ⟪f, u⟫_ℝ ≤ ⟪f, v⟫_ℝ) :
    ∀ᵐ y ∂relativeUniform k a, u y ≤ v y := by
  let w := v - u
  have hn : ∀ᵐ y ∂relativeUniform k a, 0 ≤ Lp.negPart w y :=
    (Lp.coeFn_negPart_eq_max w).mono fun y hy => (le_max_right _ _).trans hy.ge
  have hw : 0 ≤ ⟪w, Lp.negPart w⟫_ℝ := by
    rw [real_inner_comm, show w = v - u from rfl, inner_sub_right]
    exact sub_nonneg.mpr (h _ hn)
  rw [heatL2_inner_negPart_self] at hw
  have hw' : Lp.negPart w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Lp.negPart w)])
  filter_upwards [(heatL2_nonneg_iff_negPart_eq_zero w).mpr hw', Lp.coeFn_sub v u] with y hy he
  exact sub_nonneg.mp (hy.trans he.le)

private theorem smoothGradient_dist_sq (x : V k) :
    SmoothGradient (fun y => ‖y - x‖ ^ 2) (fun y => (2 : ℝ) • (y - x)) := by
  refine ⟨by fun_prop, fun y => ?_⟩
  convert! ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).norm_sq using 1
  ext w
  simp [two_smul]

private theorem heat_moment_bound_test (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a)
    (hq : MemLp (fun y => ‖y - x‖ ^ 2) 2 (relativeUniform k a))
    (t : ℝ≥0) (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) :
    ⟪neumannSemigroupL2 hk ha t f, hq.toLp _⟫_ℝ - ⟪f, hq.toLp _⟫_ℝ ≤
      2 * ⟪f, heatL2Const hk ha (d k)⟫_ℝ * (t : ℝ) := by
  let S := neumannSemigroupL2 hk ha
  let q := hq.toLp (fun y => ‖y - x‖ ^ 2)
  let b := heatL2Const hk ha (d k)
  let F := fun r : ℝ => ⟪S r.toNNReal f, q⟫_ℝ
  have hF : Continuous F := by
    simpa only [F, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      (S.continuous_realOperator_apply f).inner (𝕜 := ℝ) (continuous_const (y := q))
  have hder (r : ℝ) (hr : 0 < r) : ∃ l, HasDerivAt F l r ∧ l ≤ 2 * ⟪f, b⟫_ℝ := by
    obtain ⟨z, hz, hd⟩ := neumannSemigroupL2_resolvent_data hk ha hr f
    have hz' : ∀ᵐ y ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a z y := by
      rw [hz]
      exact neumannSemigroupL2_nonneg hk ha _ hf
    have hφ : SmoothGradient (fun _ : V k => (1 : ℝ)) (fun _ => 0) :=
      ⟨continuous_const, fun y => by simpa using hasFDerivAt_const (1 : ℝ) y⟩
    have hb : b =ᵐ[relativeUniform k a] fun y =>
        (d k : ℝ) * (1 : ℝ) + ⟪(0 : V k), y - x⟫_ℝ := by
      simpa only [mul_one, inner_zero_left, add_zero] using heatL2Const_coe hk ha (d k)
    have hi := heat_radial_generator hk ha hx z hz' hφ (fun _ => zero_le_one)
      hb hq (smoothGradient_dist_sq x) (1 / 2) (fun y => by rw [smul_smul]; norm_num)
    have he : ⟪neumannResolventL2 k a z, b⟫_ℝ = ⟪f, b⟫_ℝ := by
      rw [hz, neumannSemigroupL2_symmetric, show b = _ from rfl, neumannSemigroupL2_const]
    rw [he] at hi
    have hd' := HasDerivAt.inner ℝ hd (hasDerivAt_const r q)
    rw [inner_zero_right, zero_add] at hd'
    refine ⟨_, hd', ?_⟩
    unfold q
    linarith
  have hdi : DifferentiableOn ℝ F (interior (Ici 0)) := by
    rw [interior_Ici]
    exact fun r hr => (hder r hr).choose_spec.1.differentiableAt.differentiableWithinAt
  have hle : ∀ r ∈ interior (Ici 0), deriv F r ≤ 2 * ⟪f, b⟫_ℝ := by
    rw [interior_Ici]
    intro r hr
    obtain ⟨l, hl, h⟩ := hder r hr
    rwa [hl.deriv]
  have h := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le hF.continuousOn hdi hle
    0 le_rfl t t.property t.property
  have hzero : S 0 f = f := by
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using S.map_zero_apply f
  simpa only [F, Real.toNNReal_zero, Real.toNNReal_coe, sub_zero, hzero] using! h

/-- The displacement bound comes from the sign of the radial boundary
term, including at centers on the boundary. The coefficient is for Δ. -/
theorem neumannSemigroupL2_dist_sq_le (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) (t : ℝ≥0)
    (hq : MemLp (fun y => ‖y - x‖ ^ 2) 2 (relativeUniform k a)) :
    ∀ᵐ y ∂relativeUniform k a, neumannSemigroupL2 hk ha t (hq.toLp _) y ≤
      ‖y - x‖ ^ 2 + 2 * d k * (t : ℝ) := by
  let q := hq.toLp (fun y => ‖y - x‖ ^ 2)
  let b := heatL2Const hk ha (d k)
  have h : ∀ᵐ y ∂relativeUniform k a, neumannSemigroupL2 hk ha t q y ≤
      (q + (2 * (t : ℝ)) • b) y := by
    apply heatL2_le_of_test
    intro f hf
    have hi := heat_moment_bound_test hk ha hx hq t f hf
    rw [neumannSemigroupL2_symmetric] at hi
    rw [inner_add_right, real_inner_smul_right]
    unfold q b
    linarith
  filter_upwards [h, Lp.coeFn_add q ((2 * (t : ℝ)) • b),
    Lp.coeFn_smul (2 * (t : ℝ)) b, heatL2Const_coe hk ha (d k), hq.coeFn_toLp]
    with y hy h₁ h₂ h₃ h₄
  refine hy.trans_eq ?_
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, b, q, h₃, h₄]
  ring

end RadialComparison

section GaussianComparison

private theorem heat_slope_value {D : Set ℝ} (hD : Convex ℝ D)
    {F G : ℝ → ℝ} (hd : ∀ r ∈ D, HasDerivAt F (G r) r) {s t : ℝ}
    (hs : s ∈ D) (ht : t ∈ D) (hne : s ≠ t) : ∃ r ∈ D, slope F s t = G r := by
  have h (a b : ℝ) (ha : a ∈ D) (hb : b ∈ D) (hab : a < b) :
      ∃ r ∈ D, slope F a b = G r := by
    have sub := hD.ordConnected.out ha hb
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope F G hab
      (fun z hz => (hd z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (sub (Ioo_subset_Icc_self hz)))
    exact ⟨r, sub (Ioo_subset_Icc_self hr), (slope_def_field F a b).trans he.symm⟩
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact h s t hs ht hst
  · rw [slope_comm]
    exact h t s ht hs hts

/-- On a compact spatial support, a continuous parameter derivative
controls the difference quotients uniformly and hence in L². -/
private theorem heatL2_hasDerivAt (hk : 0 < k) (ha : 0 < a)
    {F G : ℝ → V k → ℝ} (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ relativeBody k a))
    (hd : ∀ r > 0, ∀ y, HasDerivAt (fun s => F s y) (G r y) r)
    {U : ℝ → HeatL2 k a} (hU : ∀ r > 0, U r =ᵐ[relativeUniform k a] F r)
    {t : ℝ} (ht : 0 < t) {v : HeatL2 k a} (hv : v =ᵐ[relativeUniform k a] G t) :
    HasDerivAt U v t := by
  have := relativeUniform_prob hk ha
  let I := Icc (t / 2) (t + 1)
  have hI : I ⊆ Ioi 0 := fun r hr => (half_pos ht).trans_le hr.1
  have hit : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have huni := (isCompact_Icc (a := t / 2) (b := t + 1) |>.prod
    (compact_relativeBody k a)).uniformContinuousOn_of_continuous
      (hG.mono (Set.prod_mono hI (Subset.refl _)))
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huni (ε / 2) (half_pos hε)
  let D := I ∩ Metric.ball t δ
  have hD : Convex ℝ D := (convex_Icc _ _).inter (convex_ball t δ)
  have hd' : D ∈ 𝓝 t := inter_mem hit (Metric.ball_mem_nhds t hδ)
  have htd := mem_of_mem_nhds hd'
  filter_upwards [mem_nhdsWithin_of_mem_nhds hd', self_mem_nhdsWithin] with s hs hst
  have hs' : 0 < s := hI hs.1
  have hbound : ∀ᵐ y ∂relativeUniform k a, ‖(slope U t s - v) y‖ ≤ ε / 2 := by
    filter_upwards [ae_relativeBody, hU s hs', hU t ht, hv, Lp.coeFn_sub (slope U t s) v,
      Lp.coeFn_smul (s - t)⁻¹ (U s - U t), Lp.coeFn_sub (U s) (U t)]
      with y hy hu₁ hu₂ hv' h₁ h₂ h₃
    obtain ⟨r, hr, he⟩ := heat_slope_value hD (F := fun w => F w y) (G := fun w => G w y)
      (fun w hw => hd w (hI hw.1) y) htd hs (Ne.symm (show s ≠ t from hst))
    have h := hdist (r, y) ⟨hr.1, hy⟩ (t, y) ⟨htd.1, hy⟩
      (by rw [Prod.dist_eq]; exact max_lt hr.2 (by simpa using hδ))
    change dist (G r y) (G t y) < ε / 2 at h
    rw [← he, dist_eq_norm, slope_def_module] at h
    rw [h₁]
    simp only [Pi.sub_apply, slope_def_module, h₂, Pi.smul_apply, h₃, hu₁, hu₂, hv']
    exact h.le
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (half_pos hε).le hbound

/-- Free heat kernel without the time-independent normalization factor. -/
private def heatGaussian (t : ℝ) (x y : V k) : ℝ :=
  t ^ (-((d k : ℝ) / 2)) * Real.exp (-‖y - x‖ ^ 2 / (4 * t))

private theorem heatGaussian_pos {t : ℝ} (ht : 0 < t) (x y : V k) :
    0 < heatGaussian t x y := by
  unfold heatGaussian
  positivity

private theorem heatGaussian_symm (t : ℝ) (x y : V k) :
    heatGaussian t x y = heatGaussian t y x := by
  unfold heatGaussian
  rw [norm_sub_rev]

private theorem heatGaussian_continuous (t : ℝ) (x : V k) : Continuous (heatGaussian t x) := by
  unfold heatGaussian
  fun_prop

private def heatGaussianGrad (t : ℝ) (x y : V k) : V k :=
  (-(heatGaussian t x y) / (2 * t)) • (y - x)

private def heatGaussianDt (t : ℝ) (x y : V k) : ℝ :=
  -((d k : ℝ) * heatGaussian t x y + ⟪heatGaussianGrad t x y, y - x⟫_ℝ) / (2 * t)

private theorem heatGaussian_smooth (t : ℝ) (x : V k) :
    SmoothGradient (heatGaussian t x) (heatGaussianGrad t x) := by
  have hc := heatGaussian_continuous t x
  refine ⟨by unfold heatGaussianGrad; fun_prop, fun y => ?_⟩
  have h := (((smoothGradient_dist_sq x).2 y).neg.mul_const (4 * t)⁻¹).exp.const_mul
    (t ^ (-((d k : ℝ) / 2)))
  simp only [← div_eq_mul_inv] at h
  convert! h using 1
  ext v
  simp only [heatGaussianGrad, heatGaussian, innerSL_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul, neg_apply, Pi.neg_apply]
  ring

private theorem heatGaussian_deriv {t : ℝ} (ht : 0 < t) (x y : V k) :
    HasDerivAt (fun s => heatGaussian s x y) (heatGaussianDt t x y) t := by
  have hp := Real.hasDerivAt_rpow_const (p := -((d k : ℝ) / 2)) (Or.inl ht.ne')
  have he := ((hasDerivAt_const t (-‖y - x‖ ^ 2)).div
    ((hasDerivAt_id' t).const_mul 4) (by change 4 * t ≠ 0; positivity)).exp
  convert! hp.mul he using 1
  simp only [heatGaussianDt, heatGaussianGrad, heatGaussian, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Real.rpow_sub_one ht.ne', Pi.div_apply]
  field_simp
  ring

private theorem heatGaussianDt_continuous (x : V k) :
    ContinuousOn (fun p : ℝ × V k => heatGaussianDt p.1 x p.2)
      (Ioi 0 ×ˢ relativeBody k a) := by
  have h (p : ℝ × V k) (hp : p ∈ Ioi 0 ×ˢ relativeBody k a) : 0 < p.1 := hp.1
  have hc : ContinuousOn (fun p : ℝ × V k => heatGaussian p.1 x p.2)
      (Ioi 0 ×ˢ relativeBody k a) := by
    unfold heatGaussian
    apply ContinuousOn.mul
    · exact continuousOn_fst.rpow_const (fun p hp => Or.inl (h p hp).ne')
    · apply ContinuousOn.rexp
      apply ContinuousOn.div
      · fun_prop
      · fun_prop
      · exact fun p hp => (mul_pos (by norm_num) (h p hp)).ne'
  have hg : ContinuousOn (fun p : ℝ × V k => heatGaussianGrad p.1 x p.2)
      (Ioi 0 ×ˢ relativeBody k a) :=
    (hc.neg.div (continuousOn_const.mul continuousOn_fst)
      (fun p hp => (mul_pos (by norm_num) (h p hp)).ne')).smul
        (continuousOn_snd.sub continuousOn_const)
  exact ((continuousOn_const.mul hc).add
    (hg.inner (continuousOn_snd.sub continuousOn_const))).neg.div
      (continuousOn_const.mul continuousOn_fst) (fun p hp => (mul_pos (by norm_num) (h p hp)).ne')

private def heatGaussianL2 (hk : 0 < k) (ha : 0 < a) (x : V k) (t : ℝ) : HeatL2 k a :=
  (continuous_memLp_relativeUniform hk ha (heatGaussian_continuous t x)).toLp _

private theorem heatGaussianL2_coe (hk : 0 < k) (ha : 0 < a) (x : V k) (t : ℝ) :
    heatGaussianL2 hk ha x t =ᵐ[relativeUniform k a] heatGaussian t x :=
  (continuous_memLp_relativeUniform hk ha (heatGaussian_continuous t x)).coeFn_toLp

private theorem heatGaussianL2_deriv (hk : 0 < k) (ha : 0 < a)
    (x : V k) {t : ℝ} (ht : 0 < t) :
    ∃ v : HeatL2 k a, HasDerivAt (heatGaussianL2 hk ha x) v t ∧
      v =ᵐ[relativeUniform k a] heatGaussianDt t x := by
  have h := heatGaussian_continuous t x
  have hdt : Continuous (heatGaussianDt t x) := by
    unfold heatGaussianDt heatGaussianGrad
    fun_prop
  have hm := continuous_memLp_relativeUniform hk ha hdt
  exact ⟨hm.toLp _, heatL2_hasDerivAt (F := fun s => heatGaussian s x)
    (G := fun s => heatGaussianDt s x) hk ha (heatGaussianDt_continuous x)
    (fun s hs y => heatGaussian_deriv hs x y) (fun s _ => heatGaussianL2_coe hk ha x s)
      ht hm.coeFn_toLp, hm.coeFn_toLp⟩

private theorem heatGaussian_generator (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a f y)
    {v : HeatL2 k a} (hv : v =ᵐ[relativeUniform k a] heatGaussianDt t x) :
    ⟪neumannResolventL2 k a f, v⟫_ℝ ≤
      ⟪neumannResolventL2 k a f - f, heatGaussianL2 hk ha x t⟫_ℝ := by
  have hb : ((-(2 * t)) • v : HeatL2 k a) =ᵐ[relativeUniform k a]
      fun y => (d k : ℝ) * heatGaussian t x y + ⟪heatGaussianGrad t x y, y - x⟫_ℝ := by
    filter_upwards [Lp.coeFn_smul (-(2 * t)) v, hv] with y h₁ h₂
    simp only [h₁, Pi.smul_apply, smul_eq_mul, h₂, heatGaussianDt]
    field_simp
  have hc (y : V k) : (-(2 * t)) • heatGaussianGrad t x y = heatGaussian t x y • (y - x) := by
    rw [heatGaussianGrad, smul_smul]
    congr 1
    field_simp
  have h := heat_radial_generator hk ha hx f hf (heatGaussian_smooth t x)
    (fun y => (heatGaussian_pos ht x y).le) hb
    (continuous_memLp_relativeUniform hk ha (heatGaussian_continuous t x))
    (heatGaussian_smooth t x) (-(2 * t)) hc
  rw [real_inner_smul_right, neg_mul, neg_mul, neg_le_neg_iff] at h
  exact le_of_mul_le_mul_left h (by positivity : 0 < 2 * t)

/-- For a positive orbit, pairing with the backwards free heat kernel is
nondecreasing. Both times in the comparison are strictly positive. -/
private theorem heatGaussian_compare (hk : 0 < k) (ha : 0 < a)
    {x : V k} (hx : x ∈ relativeBody k a) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) :
    ⟪f, heatGaussianL2 hk ha x ((t : ℝ) + ε)⟫_ℝ ≤
      ⟪neumannSemigroupL2 hk ha t f, heatGaussianL2 hk ha x ε⟫_ℝ := by
  let S := neumannSemigroupL2 hk ha
  let T := (t : ℝ) + ε
  let F := fun s : ℝ => ⟪S s.toNNReal f, heatGaussianL2 hk ha x (T - s)⟫_ℝ
  have hpos (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : 0 < T - s := by
    unfold T
    linarith [hs.2]
  have hA : Continuous (fun s : ℝ => S s.toNNReal f) := by
    simpa only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using S.continuous_realOperator_apply f
  have hF : ContinuousOn F (Icc 0 (t : ℝ)) := by
    refine hA.continuousOn.inner ?_
    intro s hs
    obtain ⟨_, hd, _⟩ := heatGaussianL2_deriv hk ha x (hpos s hs)
    exact (hd.comp_const_sub T s).continuousAt.continuousWithinAt
  have hder (s : ℝ) (hs : s ∈ interior (Icc 0 (t : ℝ))) :
      ∃ l, HasDerivAt F l s ∧ 0 ≤ l := by
    have hr := hpos s (interior_subset hs)
    rw [interior_Icc] at hs
    obtain ⟨z, hz, hd⟩ := neumannSemigroupL2_resolvent_data hk ha hs.1 f
    obtain ⟨v, hv, hvg⟩ := heatGaussianL2_deriv hk ha x hr
    have hz' : ∀ᵐ y ∂relativeUniform k a, 0 ≤ neumannResolventL2 k a z y := by
      rw [hz]
      exact neumannSemigroupL2_nonneg hk ha _ hf
    have hl := HasDerivAt.inner ℝ hd (hv.comp_const_sub T s)
    rw [inner_neg_right, ← hz] at hl
    refine ⟨_, hl, ?_⟩
    rw [neg_add_eq_sub]
    exact sub_nonneg.mpr (heatGaussian_generator hk ha hx hr z hz' hvg)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hF
    (fun s hs => (hder s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨l, hl, hn⟩ := hder s hs
      rwa [hl.deriv])
  have h := hm (left_mem_Icc.mpr t.property) (right_mem_Icc.mpr t.property) t.property
  have hzero : S 0 f = f := by
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using S.map_zero_apply f
  simpa only [F, T, Real.toNNReal_zero, hzero, sub_zero, Real.toNNReal_coe, add_sub_cancel_left]
    using! h

private def heatGaussianTotal (k : ℕ) (a : ℝ) : ℝ :=
  (volume (relativeBody k a)).toReal⁻¹ * (4 * Real.pi) ^ ((d k : ℝ) / 2)

private theorem heatGaussianTotal_pos (hk : 0 < k) (ha : 0 < a) :
    0 < heatGaussianTotal k a := by
  have hv := ENNReal.toReal_pos (relative_volume_pos hk ha).ne' (relative_volume_lt_top k a).ne
  unfold heatGaussianTotal
  positivity

private theorem heatGaussian_upper {t : ℝ} (ht : 0 < t) (x y : V k) :
    heatGaussian t x y ≤ t ^ (-((d k : ℝ) / 2)) := by
  unfold heatGaussian
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private theorem heatGaussian_integral {t : ℝ} (ht : 0 < t) (x : V k) :
    (∫ y, heatGaussian t x y) = (4 * Real.pi) ^ ((d k : ℝ) / 2) := by
  have h : (∫ y, Real.exp (-‖y - x‖ ^ 2 / (4 * t))) =
      (Real.pi / (4 * t)⁻¹) ^ ((Module.finrank ℝ (V k) : ℝ) / 2) := by
    rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm (V := V k)
      (show 0 < (4 * t)⁻¹ by positivity)]
    rw [← integral_sub_right_eq_self (fun y : V k => Real.exp (-(4 * t)⁻¹ * ‖y‖ ^ 2)) x]
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg Real.exp (by ring)
  unfold heatGaussian
  rw [integral_const_mul, h, finrank_V, show Real.pi / (4 * t)⁻¹ = t * (4 * Real.pi) by
    rw [div_inv_eq_mul]; ring, Real.mul_rpow ht.le (by positivity), ← mul_assoc,
    ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

private theorem heatGaussian_mass_le (a : ℝ) {t : ℝ} (ht : 0 < t) (x : V k) :
    (∫ y, heatGaussian t x y ∂relativeUniform k a) ≤ heatGaussianTotal k a := by
  have hi : Integrable (heatGaussian t x) volume := by
    by_contra h
    have hp : 0 < ∫ y, heatGaussian t x y := by rw [heatGaussian_integral ht]; positivity
    exact hp.ne' (integral_undef h)
  rw [relativeUniform, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, heatGaussianTotal,
    ← heatGaussian_integral ht x]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (ae_of_all _ fun y => (heatGaussian_pos ht x y).le)) (by positivity)

private theorem heatGaussian_tail {t : ℝ} (ht : 0 < t) (x y : V k) :
    heatGaussian t x y * ‖y - x‖ ^ 2 ≤
      (8 * 2 ^ ((d k : ℝ) / 2) * t) * heatGaussian (2 * t) x y := by
  let p := (d k : ℝ) / 2
  let u := ‖y - x‖ ^ 2 / (8 * t)
  have he : ‖y - x‖ ^ 2 ≤ 8 * t * Real.exp u := by
    rw [mul_comm (8 * t), ← div_le_iff₀ (by positivity : 0 < 8 * t)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp u)
  have hpow : (2 : ℝ) ^ p * (2 * t) ^ (-p) = t ^ (-p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
  refine (mul_le_mul_of_nonneg_left he (heatGaussian_pos ht x y).le).trans_eq ?_
  unfold heatGaussian
  change t ^ (-p) * Real.exp _ * _ = 8 * (2 : ℝ) ^ p * t *
    ((2 * t) ^ (-p) * Real.exp _)
  have hsum : Real.exp (-‖y - x‖ ^ 2 / (4 * t)) * Real.exp u =
      Real.exp (-‖y - x‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    unfold u
    congr 1
    ring
  calc
    _ = 8 * t * (t ^ (-p)) * (Real.exp (-‖y - x‖ ^ 2 / (4 * t)) * Real.exp u) := by ring
    _ = _ := by rw [hsum, ← hpow]; ring

private def heatFree (t : ℝ) (f : HeatL2 k a) (x : V k) : ℝ :=
  ∫ y, heatGaussian t x y * f y ∂relativeUniform k a

private theorem heatFree_eq_inner (hk : 0 < k) (ha : 0 < a) (t : ℝ)
    (f : HeatL2 k a) (x : V k) :
    heatFree t f x = ⟪f, heatGaussianL2 hk ha x t⟫_ℝ := by
  rw [heatFree, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatGaussianL2_coe hk ha x t] with y hy
  simp only [RCLike.inner_apply, conj_trivial, hy]

private theorem heatFree_integrable (hk : 0 < k) (ha : 0 < a)
    (t : ℝ) (f : HeatL2 k a) (x : V k) :
    Integrable (fun y => heatGaussian t x y * f y) (relativeUniform k a) :=
  (continuous_memLp_relativeUniform hk ha (heatGaussian_continuous t x)).integrable_mul (Lp.memLp f)

private theorem heatFree_continuous (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) : Continuous (heatFree t f) := by
  have := relativeUniform_prob hk ha
  refine continuous_of_dominated (F := fun x y => heatGaussian t x y * f y)
    (bound := fun y => t ^ (-((d k : ℝ) / 2)) * ‖f y‖)
    (fun x => (heatFree_integrable hk ha t f x).aestronglyMeasurable) ?_
    (((Lp.memLp f).integrable (by norm_num)).norm.const_mul _) ?_
  · intro x
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, Real.norm_eq_abs (heatGaussian _ _ _),
      abs_of_pos (heatGaussian_pos ht x y)]
    exact mul_le_mul_of_nonneg_right (heatGaussian_upper ht x y) (norm_nonneg _)
  · refine ae_of_all _ fun y => ?_
    simp_rw [heatGaussian_symm t _ y]
    exact (heatGaussian_continuous t y).mul continuous_const

private def heatFreeL2 (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) : HeatL2 k a :=
  (continuous_memLp_relativeUniform hk ha (heatFree_continuous hk ha ht f)).toLp _

private theorem heatFreeL2_coe (hk : 0 < k) (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (f : HeatL2 k a) :
    heatFreeL2 hk ha ht f =ᵐ[relativeUniform k a] heatFree t f :=
  (continuous_memLp_relativeUniform hk ha (heatFree_continuous hk ha ht f)).coeFn_toLp

private theorem heatFreeL2_inner (hk : 0 < k) (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (f g : HeatL2 k a) :
    ⟪f, heatFreeL2 hk ha ht g⟫_ℝ =
      ∫ x, ∫ y, heatGaussian t x y * (f x * g y) ∂relativeUniform k a ∂relativeUniform k a := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatFreeL2_coe hk ha ht g] with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, heatFree, ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by ring

private theorem heatFreeL2_symmetric (hk : 0 < k) (ha : 0 < a) {t : ℝ}
    (ht : 0 < t) (f g : HeatL2 k a) :
    ⟪f, heatFreeL2 hk ha ht g⟫_ℝ = ⟪g, heatFreeL2 hk ha ht f⟫_ℝ := by
  have := relativeUniform_prob hk ha
  have hi := ((Lp.memLp f).integrable (by norm_num)).mul_prod
    ((Lp.memLp g).integrable (by norm_num))
  have hc : Continuous (Function.uncurry (heatGaussian (k := k) t)) := by
    unfold Function.uncurry heatGaussian
    fun_prop
  have hij := hi.bdd_mul (c := t ^ (-((d k : ℝ) / 2))) hc.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Function.uncurry, Real.norm_eq_abs, abs_of_pos (heatGaussian_pos ht p.1 p.2)]
      exact heatGaussian_upper ht p.1 p.2)
  rw [heatFreeL2_inner, heatFreeL2_inner, integral_integral_swap
    (f := fun x y => heatGaussian t x y * (f x * g y)) hij]
  exact integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => by
    simp only [heatGaussian_symm t x y, mul_comm (f x) (g y)]))

private theorem heatL2_inner_mono {f g h : HeatL2 k a}
    (hf : ∀ᵐ x ∂relativeUniform k a, 0 ≤ f x)
    (hgh : ∀ᵐ x ∂relativeUniform k a, g x ≤ h x) :
    ⟪f, g⟫_ℝ ≤ ⟪f, h⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) f g)
    (L2.integrable_inner (𝕜 := ℝ) f h) ?_
  filter_upwards [hf, hgh] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_le_mul_of_nonneg_right hy hx

/-- An additive quadratic modulus on the compact body. -/
private theorem heat_modulus {g : V k → ℝ} (hg : ContinuousOn g (relativeBody k a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
      |g y - g x| ≤ ε + C * ‖y - x‖ ^ 2 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact_relativeBody k a).uniformContinuousOn_of_continuous hg) ε hε
  obtain ⟨M, hM⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hg
  refine ⟨(2 * |M|) / δ ^ 2, by positivity, fun x hx y hy => ?_⟩
  by_cases h : dist y x < δ
  · rw [← Real.dist_eq]
    exact (hd y hy x hx h).le.trans (le_add_of_nonneg_right (by positivity))
  have h' : δ ≤ ‖y - x‖ := by rw [← dist_eq_norm]; exact le_of_not_gt h
  have hle : 2 * |M| ≤ 2 * |M| / δ ^ 2 * ‖y - x‖ ^ 2 := by
    calc
      _ = 2 * |M| / δ ^ 2 * δ ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h' _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans ((add_le_add (hM y hy) (hM x hx)).trans
    (by linarith [le_abs_self M]))

private theorem heatFree_continuous_upper (hk : 0 < k) (ha : 0 < a)
    {g : V k → ℝ} (hg : MemLp g 2 (relativeUniform k a)) (hn : ∀ y, 0 ≤ g y)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hm : ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
      |g y - g x| ≤ ε + C * ‖y - x‖ ^ 2) {t : ℝ} (ht : 0 < t)
    {x : V k} (hx : x ∈ relativeBody k a) :
    heatFree t (hg.toLp _) x ≤
      heatGaussianTotal k a * (g x + ε + C * (8 * 2 ^ ((d k : ℝ) / 2) * t)) := by
  have := relativeUniform_prob hk ha
  let L := 8 * 2 ^ ((d k : ℝ) / 2) * t
  have h₂ : 0 < 2 * t := by positivity
  have hi (s : ℝ) := (continuous_memLp_relativeUniform hk ha
    (heatGaussian_continuous s x)).integrable (by norm_num)
  have h : heatFree t (hg.toLp _) x ≤ ∫ y, (g x + ε) * heatGaussian t x y +
      C * L * heatGaussian (2 * t) x y ∂relativeUniform k a := by
    apply integral_mono_ae (heatFree_integrable hk ha _ _ _)
      (((hi t).const_mul _).add ((hi (2 * t)).const_mul _))
    filter_upwards [ae_relativeBody, hg.coeFn_toLp] with y hy he
    simp only [he, Pi.add_apply]
    have h₁ : g y ≤ g x + ε + C * ‖y - x‖ ^ 2 := by
      linarith [(le_abs_self _).trans (hm x hx y hy)]
    have h₃ := mul_le_mul_of_nonneg_left (heatGaussian_tail ht x y) hC
    unfold L
    linarith [mul_le_mul_of_nonneg_left h₁ (heatGaussian_pos ht x y).le]
  rw [integral_add ((hi t).const_mul _) ((hi (2 * t)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  refine h.trans ?_
  have hx' := hn x
  have hl : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ (g x + ε) * heatGaussianTotal k a + C * L * heatGaussianTotal k a :=
      add_le_add (mul_le_mul_of_nonneg_left (heatGaussian_mass_le a ht x) (by positivity))
        (mul_le_mul_of_nonneg_left (heatGaussian_mass_le a h₂ x) (by positivity))
    _ = _ := by unfold L; ring

private theorem heatL2_le_of_continuous_test (hk : 0 < k) (ha : 0 < a)
    {u v : HeatL2 k a}
    (h : ∀ (g : V k → ℝ) (hg : MemLp g 2 (relativeUniform k a)), Continuous g →
      (∀ x, 0 ≤ g x) → ⟪hg.toLp g, u⟫_ℝ ≤ ⟪hg.toLp g, v⟫_ℝ) :
    ∀ᵐ y ∂relativeUniform k a, u y ≤ v y := by
  have := relativeUniform_prob hk ha
  apply heatL2_le_of_test
  intro f hf
  have he : heatL2Abs f = f := by
    rw [heatL2Abs, (heatL2_nonneg_iff_negPart_eq_zero f).mp hf, smul_zero, add_zero]
  have hc : Continuous (heatL2Abs (k := k) (a := a)) :=
    continuous_id.add (Lp.continuous_negPart.const_smul (2 : ℝ))
  have hcl : IsClosed {w : HeatL2 k a | ⟪heatL2Abs w, u⟫_ℝ ≤ ⟪heatL2Abs w, v⟫_ℝ} :=
    isClosed_le (hc.inner continuous_const) (hc.inner continuous_const)
  rw [← he]
  refine closure_minimal ?_ hcl (Lp.dense_hasCompactSupport_contDiff
    (E := V k) (F := ℝ) (μ := relativeUniform k a) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f)
  rintro w ⟨g, hw, _, hdiff⟩
  have hm := continuous_memLp_relativeUniform hk ha hdiff.continuous.abs
  have hw' : heatL2Abs w = hm.toLp _ := by
    apply Lp.ext
    filter_upwards [heatL2Abs_coe w, hw, hm.coeFn_toLp] with x h₁ h₂ h₃
    simp only [h₁, h₂, h₃]
  change ⟪heatL2Abs w, u⟫_ℝ ≤ ⟪heatL2Abs w, v⟫_ℝ
  rw [hw']
  exact h _ hm hdiff.continuous.abs (fun _ => abs_nonneg _)

private theorem heatFree_scale_mono (hk : 0 < k) (ha : 0 < a)
    {t s : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) (x : V k) :
    t ^ ((d k : ℝ) / 2) * heatFree t f x ≤ s ^ ((d k : ℝ) / 2) * heatFree s f x := by
  have hs' := ht.trans_le hs
  unfold heatFree
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((heatFree_integrable hk ha t f x).const_mul _)
    ((heatFree_integrable hk ha s f x).const_mul _) ?_
  filter_upwards [hf] with y hy
  simp only [heatGaussian, ← mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add hs',
    add_neg_cancel, Real.rpow_zero, one_mul]
  apply mul_le_mul_of_nonneg_right _ hy
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private theorem heatFree_shift_bound (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y)
    {g : V k → ℝ} (hg : MemLp g 2 (relativeUniform k a)) (hn : ∀ y, 0 ≤ g y)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hm : ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
      |g y - g x| ≤ ε + C * ‖y - x‖ ^ 2) :
    t ^ ((d k : ℝ) / 2) * ⟪hg.toLp _, heatFreeL2 hk ha ht f⟫_ℝ ≤
      (t + δ) ^ ((d k : ℝ) / 2) * (heatGaussianTotal k a *
        (⟪hg.toLp _, neumannSemigroupL2 hk ha t.toNNReal f⟫_ℝ +
        (ε + C * (8 * 2 ^ ((d k : ℝ) / 2) * δ)) *
          ⟪neumannSemigroupL2 hk ha t.toNNReal f, heatL2Const hk ha 1⟫_ℝ)) := by
  let p := (d k : ℝ) / 2
  let G := hg.toLp _
  let u := neumannSemigroupL2 hk ha t.toNNReal f
  let B := ε + C * (8 * 2 ^ p * δ)
  let e := heatL2Const hk ha 1
  have hG : ∀ᵐ y ∂relativeUniform k a, 0 ≤ G y :=
    hg.coeFn_toLp.mono fun y hy => (hn y).trans hy.ge
  have hs : ∀ᵐ x ∂relativeUniform k a, (t ^ p • heatFreeL2 hk ha ht f) x ≤
      ((t + δ) ^ p • heatFreeL2 hk ha hδ u) x := by
    filter_upwards [ae_relativeBody, Lp.coeFn_smul (t ^ p) (heatFreeL2 hk ha ht f),
      Lp.coeFn_smul ((t + δ) ^ p) (heatFreeL2 hk ha hδ u), heatFreeL2_coe hk ha ht f,
      heatFreeL2_coe hk ha hδ u] with x hx h₁ h₂ h₃ h₄
    simp only [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
    refine (heatFree_scale_mono hk ha ht (le_add_of_nonneg_right hδ.le) f hf x).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [heatFree_eq_inner hk ha, heatFree_eq_inner hk ha]
    have h := heatGaussian_compare hk ha hx t.toNNReal hδ f hf
    rwa [Real.coe_toNNReal _ ht.le] at h
  have h₁ := heatL2_inner_mono hG hs
  rw [real_inner_smul_right, real_inner_smul_right, heatFreeL2_symmetric hk ha hδ] at h₁
  have hu : ∀ᵐ y ∂relativeUniform k a, 0 ≤ u y := neumannSemigroupL2_nonneg hk ha _ hf
  have h₂ : ∀ᵐ y ∂relativeUniform k a, heatFreeL2 hk ha hδ G y ≤
      (heatGaussianTotal k a • (G + B • e)) y := by
    filter_upwards [ae_relativeBody, heatFreeL2_coe hk ha hδ G, hg.coeFn_toLp,
      Lp.coeFn_smul (heatGaussianTotal k a) (G + B • e), Lp.coeFn_add G (B • e),
      Lp.coeFn_smul B e, heatL2Const_coe hk ha 1] with y hy h₁' h₂' h₃ h₄ h₅ h₆
    simp only [h₁', h₃, Pi.smul_apply, smul_eq_mul, h₄, Pi.add_apply, h₅, G, h₂', e, h₆,
      mul_one, B, p, ← add_assoc]
    exact heatFree_continuous_upper hk ha hg hn hε hC hm hδ hy
  have h₃ := heatL2_inner_mono hu h₂
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_comm G u] at h₃
  exact h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

private theorem heatFreeL2_le_semigroup (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) :
    ∀ᵐ x ∂relativeUniform k a, heatFreeL2 hk ha ht f x ≤
      (heatGaussianTotal k a • neumannSemigroupL2 hk ha t.toNNReal f) x := by
  apply heatL2_le_of_continuous_test hk ha
  intro g hg hgc hn
  let p := (d k : ℝ) / 2
  let M := heatGaussianTotal k a
  let u := neumannSemigroupL2 hk ha t.toNNReal f
  let A := ⟪hg.toLp _, u⟫_ℝ
  let B := ⟪u, heatL2Const hk ha 1⟫_ℝ
  have hlim : Tendsto (fun ε : ℝ => M * (A + ε * B)) (𝓝[>] 0) (𝓝 (M * A)) := by
    have hc : Continuous (fun ε : ℝ => M * (A + ε * B)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [real_inner_smul_right]
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  obtain ⟨C, hC, hm⟩ := heat_modulus hgc.continuousOn hε
  have hlim' : Tendsto (fun δ : ℝ => (t + δ) ^ p *
      (M * (A + (ε + C * (8 * 2 ^ p * δ)) * B))) (𝓝[>] 0)
        (𝓝 (t ^ p * (M * (A + ε * B)))) := by
    have hc : ContinuousAt (fun δ : ℝ => (t + δ) ^ p *
        (M * (A + (ε + C * (8 * 2 ^ p * δ)) * B))) 0 := by
      apply ContinuousAt.mul
      · exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simpa using ht.ne'))
      · fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht p)
  apply ge_of_tendsto hlim'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact heatFree_shift_bound hk ha ht hδ f hf hg hn hε hC hm

/-- Domination by the free heat kernel restricted to the polytope. The
factor of intrinsic volume converts normalized volume to Lebesgue measure.
This bound has the full Euclidean constant for generator Δ. -/
theorem neumannSemigroupL2_gaussian_lower (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a)
    (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) :
    ∀ᵐ x ∂relativeUniform k a,
      ((volume (relativeBody k a)).toReal / (4 * Real.pi) ^ ((d k : ℝ) / 2)) *
        (∫ y, t ^ (-((d k : ℝ) / 2)) * Real.exp (-‖y - x‖ ^ 2 / (4 * t)) * f y
          ∂relativeUniform k a) ≤ neumannSemigroupL2 hk ha t.toNNReal f x := by
  have he : (volume (relativeBody k a)).toReal / (4 * Real.pi) ^ ((d k : ℝ) / 2) =
      (heatGaussianTotal k a)⁻¹ := by
    rw [heatGaussianTotal, mul_inv, inv_inv, div_eq_mul_inv]
  rw [he]
  filter_upwards [heatFreeL2_le_semigroup hk ha ht f hf, heatFreeL2_coe hk ha ht f,
    Lp.coeFn_smul (heatGaussianTotal k a) (neumannSemigroupL2 hk ha t.toNNReal f)]
    with x hx he₁ he₂
  apply (inv_mul_le_iff₀ (heatGaussianTotal_pos hk ha)).mpr
  rw [he₁, he₂] at hx
  exact hx

end GaussianComparison

section FreePart

private def heatFreePart (k : ℕ) (a t : ℝ) (f : HeatL2 k a) (x : V k) : ℝ :=
  (heatGaussianTotal k a)⁻¹ * heatFree t f x

private theorem heatFreePart_continuous (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) : Continuous (heatFreePart k a t f) :=
  continuous_const.mul (heatFree_continuous hk ha ht f)

private theorem heatFreePart_le (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) (hf : ∀ᵐ y ∂relativeUniform k a, 0 ≤ f y) :
    ∀ᵐ x ∂relativeUniform k a,
      heatFreePart k a t f x ≤ neumannSemigroupL2 hk ha t.toNNReal f x := by
  filter_upwards [heatFreeL2_le_semigroup hk ha ht f hf, heatFreeL2_coe hk ha ht f,
    Lp.coeFn_smul (heatGaussianTotal k a) (neumannSemigroupL2 hk ha t.toNNReal f)]
    with x hx he₁ he₂
  apply (inv_mul_le_iff₀ (heatGaussianTotal_pos hk ha)).mpr
  rw [he₁, he₂] at hx
  exact hx

private theorem heatFreePart_bound (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) (x : V k) :
    |heatFreePart k a t f x| ≤ (heatGaussianTotal k a)⁻¹ *
      (t ^ (-((d k : ℝ) / 2)) * ‖f‖) := by
  have := relativeUniform_prob hk ha
  have hn : ‖heatGaussianL2 hk ha x t‖ ≤ t ^ (-((d k : ℝ) / 2)) := by
    have hb : ∀ᵐ y ∂relativeUniform k a,
        ‖heatGaussianL2 hk ha x t y‖ ≤ t ^ (-((d k : ℝ) / 2)) := by
      filter_upwards [heatGaussianL2_coe hk ha x t] with y hy
      rw [hy, Real.norm_eq_abs, abs_of_pos (heatGaussian_pos ht x y)]
      exact heatGaussian_upper ht x y
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) hb
  have hp := inv_pos.mpr (heatGaussianTotal_pos hk ha)
  rw [heatFreePart, abs_mul, abs_of_pos hp, heatFree_eq_inner hk ha, real_inner_comm]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) hp.le

private theorem heatGaussian_dilation {t : ℝ} (ht : 0 < t) (x y : V k) :
    (√t) ^ d k * heatGaussian t x (√t • (y - x) + x) = heatGaussian 1 x y := by
  have hpow : (√t) ^ d k = t ^ ((d k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [heatGaussian, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le, hpow, ← mul_assoc,
    ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, heatGaussian, Real.one_rpow]
  congr 2
  field_simp

/-- A fixed fraction of the transition mass is carried by the continuous
free heat kernel for all times up to one, uniformly up to the boundary. -/
private theorem heatFreePart_mass (hk : 0 < k) (ha : 0 < a) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x ∈ relativeBody k a,
      m ≤ heatFreePart k a t (heatL2Const hk ha 1) x := by
  have := relativeUniform_prob hk ha
  have hc : Continuous (Function.uncurry (heatGaussian (k := k) 1)) := by
    unfold Function.uncurry heatGaussian
    fun_prop
  have hK := compact_relativeBody k a
  have hz : (0 : V k) ∈ relativeBody k a := interior_subset (zero_mem_interior_relativeBody hk ha)
  obtain ⟨p, _, hmin⟩ := (hK.prod hK).exists_isMinOn ⟨(0, 0), hz, hz⟩ hc.continuousOn
  let m := (heatGaussianTotal k a)⁻¹ * heatGaussian 1 p.1 p.2
  have htpos := inv_pos.mpr (heatGaussianTotal_pos hk ha)
  have hm : 0 < m := mul_pos htpos (heatGaussian_pos one_pos _ _)
  refine ⟨min m (1 / 2), lt_min hm (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun t ht ht' x hx => (min_le_left _ _).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ htpos.le
  have hi := (continuous_memLp_relativeUniform hk ha
    (heatGaussian_continuous 1 x)).integrable (by norm_num)
  have h₁ : heatGaussian 1 p.1 p.2 ≤ ∫ y, heatGaussian 1 x y ∂relativeUniform k a := by
    have hl : ∀ᵐ y ∂relativeUniform k a, heatGaussian 1 p.1 p.2 ≤ heatGaussian 1 x y :=
      ae_relativeBody.mono fun y hy => isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    simpa using integral_mono_ae (integrable_const _) hi hl
  have h₂ := heat_dilation_integral_le hk ha hx (Real.sqrt_nonneg t) (Real.sqrt_le_one.mpr ht')
    (heatGaussian_continuous t x) (fun y => (heatGaussian_pos ht x y).le)
  rw [← integral_const_mul] at h₂
  simp_rw [heatGaussian_dilation ht] at h₂
  refine (h₁.trans h₂).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [heatL2Const_coe hk ha 1] with y hy
  simp only [hy, mul_one]

private theorem heatFreePart_residual (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) {ρ : ℝ}
    (hm : ∀ x ∈ relativeBody k a, 1 - ρ ≤ heatFreePart k a t (heatL2Const hk ha 1) x)
    {B : ℝ} (hB : 0 ≤ B) {f : HeatL2 k a} (hf : ∀ᵐ y ∂relativeUniform k a, |f y| ≤ B) :
    ∀ᵐ x ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t.toNNReal f x - heatFreePart k a t f x| ≤ ρ * B := by
  let e := heatL2Const hk ha 1
  let S := neumannSemigroupL2 hk ha t.toNNReal
  have he : (B • e : HeatL2 k a) =ᵐ[relativeUniform k a] fun _ => B := by
    filter_upwards [Lp.coeFn_smul B e, heatL2Const_coe hk ha 1] with y h₁ h₂
    simp only [h₁, Pi.smul_apply, smul_eq_mul, e, h₂, mul_one]
  have hu : ∀ᵐ y ∂relativeUniform k a, 0 ≤ (B • e - f) y := by
    filter_upwards [hf, he, Lp.coeFn_sub (B • e) f] with y hy h₁ h₂
    rw [h₂, Pi.sub_apply, h₁]
    exact sub_nonneg.mpr ((le_abs_self _).trans hy)
  have hl : ∀ᵐ y ∂relativeUniform k a, 0 ≤ (B • e + f) y := by
    filter_upwards [hf, he, Lp.coeFn_add (B • e) f] with y hy h₁ h₂
    rw [h₂, Pi.add_apply, h₁]
    linarith [(abs_le.mp hy).1]
  have hs : S (B • e) = B • e := by
    rw [map_smul, show S e = e from neumannSemigroupL2_const hk ha 1 t.toNNReal]
  have hsub : S (B • e - f) = B • e - S f := by rw [map_sub, hs]
  have hadd : S (B • e + f) = B • e + S f := by rw [map_add, hs]
  have hu' := heatFreePart_le hk ha ht _ hu
  have hl' := heatFreePart_le hk ha ht _ hl
  filter_upwards [ae_relativeBody, he, hu', hl', Lp.coeFn_sub (B • e) (S f),
    Lp.coeFn_add (B • e) (S f)] with x hx h₁ h₂ h₃ h₄ h₅
  change heatFreePart k a t (B • e - f) x ≤ S (B • e - f) x at h₂
  change heatFreePart k a t (B • e + f) x ≤ S (B • e + f) x at h₃
  have hm' : 1 - ρ ≤ heatFreePart k a t e x := hm x hx
  rw [hsub, h₄, Pi.sub_apply, h₁] at h₂
  rw [hadd, h₅, Pi.add_apply, h₁] at h₃
  change |S f x - heatFreePart k a t f x| ≤ _
  simp only [heatFreePart, heatFree_eq_inner hk ha, inner_sub_left,
    inner_add_left, real_inner_smul_left] at h₂ h₃ hm' ⊢
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hm' hB]

private theorem exists_heatFreePart_residual (hk : 0 < k) (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ B : ℝ, 0 ≤ B →
      ∀ f : HeatL2 k a, (∀ᵐ y ∂relativeUniform k a, |f y| ≤ B) →
        ∀ᵐ x ∂relativeUniform k a,
          |neumannSemigroupL2 hk ha t.toNNReal f x - heatFreePart k a t f x| ≤ ρ * B := by
  obtain ⟨m, hm, hm', h⟩ := heatFreePart_mass hk ha
  refine ⟨1 - m, by linarith, by linarith, fun t ht ht' B hB f hf => ?_⟩
  exact heatFreePart_residual hk ha ht (by rw [sub_sub_cancel]; exact h t ht ht') hB hf

private theorem heat_time_fraction {ρ : ℝ} (hρ : ρ < 1) (p : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ρ * b ^ p < 1 := by
  have hc : ContinuousAt (fun b : ℝ => ρ * b ^ p) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
  have hh : ρ * (1 : ℝ) ^ p < 1 := by simpa using hρ
  have h : ∀ᶠ b in 𝓝[<] (1 : ℝ), ρ * b ^ p < 1 :=
    (hc.eventually (eventually_lt_nhds hh)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ b in 𝓝[<] (1 : ℝ), 0 < b :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 := self_mem_nhdsWithin
  exact (hp.and (hl.and h)).exists

private theorem heat_semigroup_add (hk : 0 < k) (ha : 0 < a)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : HeatL2 k a) :
    neumannSemigroupL2 hk ha (s + t).toNNReal f =
      neumannSemigroupL2 hk ha s.toNNReal (neumannSemigroupL2 hk ha t.toNNReal f) := by
  rw [Real.toNNReal_add hs ht]
  simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
    (neumannSemigroupL2 hk ha).map_add_apply s.toNNReal t.toNNReal f

private theorem heat_semigroup_norm (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0)
    (f : HeatL2 k a) : ‖neumannSemigroupL2 hk ha t f‖ ≤ ‖f‖ := by
  let S := neumannSemigroupL2 hk ha
  exact ((S t).le_of_opNorm_le (S.contracting t) f).trans_eq (one_mul _)

private theorem heat_ultra_step (hk : 0 < k) (ha : 0 < a)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1)
    {ρ : ℝ}
    (hres : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ B : ℝ, 0 ≤ B →
      ∀ g : HeatL2 k a, (∀ᵐ y ∂relativeUniform k a, |g y| ≤ B) →
        ∀ᵐ x ∂relativeUniform k a,
          |neumannSemigroupL2 hk ha r.toNNReal g x - heatFreePart k a r g x| ≤ ρ * B)
    (f : HeatL2 k a) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᵐ y ∂relativeUniform k a, |neumannSemigroupL2 hk ha t.toNNReal f y| ≤ B) :
    ∀ᵐ x ∂relativeUniform k a, |neumannSemigroupL2 hk ha (s + t).toNNReal f x| ≤
      (heatGaussianTotal k a)⁻¹ * (s ^ (-((d k : ℝ) / 2)) * ‖f‖) + ρ * B := by
  let g := neumannSemigroupL2 hk ha t.toNNReal f
  rw [heat_semigroup_add hk ha hs.le ht.le]
  filter_upwards [hres s hs hs' B hB g h] with x hx
  have hnorm : ‖g‖ ≤ ‖f‖ := heat_semigroup_norm hk ha _ _
  have hm := heatGaussianTotal_pos hk ha
  have hq := (heatFreePart_bound hk ha hs g x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm
      (by positivity)) (by positivity))
  change |neumannSemigroupL2 hk ha s.toNNReal g x| ≤ _
  rw [abs_le] at hx hq ⊢
  constructor <;> linarith

private theorem heat_ultra_constants (hk : 0 < k) (ha : 0 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : HeatL2 k a) (A : ℝ), 0 ≤ A →
      (∀ᵐ x ∂relativeUniform k a, |f x| ≤ A) → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᵐ x ∂relativeUniform k a,
        |neumannSemigroupL2 hk ha t.toNNReal f x| ≤ L * t ^ (-((d k : ℝ) / 2)) * ‖f‖ := by
  let p := -((d k : ℝ) / 2)
  let M := (heatGaussianTotal k a)⁻¹
  have hM : 0 < M := inv_pos.mpr (heatGaussianTotal_pos hk ha)
  obtain ⟨ρ, hρ, hρ', hres⟩ := exists_heatFreePart_residual hk ha
  obtain ⟨b, hb, hb', hβ⟩ := heat_time_fraction hρ' p
  have h₁ : 0 < 1 - b := sub_pos.mpr hb'
  have h₂ : 0 < 1 - ρ * b ^ p := sub_pos.mpr hβ
  let L := M * (1 - b) ^ p / (1 - ρ * b ^ p)
  have hL : 0 < L := by unfold L; positivity
  have hLe : L * (1 - ρ * b ^ p) = M * (1 - b) ^ p := div_mul_cancel₀ _ h₂.ne'
  refine ⟨L, hL, fun f A hA hf => ?_⟩
  have hn (n : ℕ) : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ᵐ x ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t.toNNReal f x| ≤ L * t ^ p * ‖f‖ + ρ ^ n * A := by
    induction n with
    | zero =>
      intro t ht _
      have h : ∀ᵐ x ∂relativeUniform k a, f x ∈ Icc (-A) A :=
        hf.mono fun x hx => abs_le.mp hx
      filter_upwards [neumannSemigroupL2_mem_Icc hk ha t.toNNReal h] with x hx
      rw [pow_zero, one_mul]
      exact (abs_le.mpr hx).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro t ht ht'
      have hs : 0 < (1 - b) * t := mul_pos h₁ ht
      have hr : 0 < b * t := mul_pos hb ht
      have hs' : (1 - b) * t ≤ 1 := by nlinarith
      have hr' : b * t ≤ 1 := by nlinarith
      have hi := heat_ultra_step hk ha hs hr hs' hres f (by positivity) (ih _ hr hr')
      rw [show (1 - b) * t + b * t = t by ring] at hi
      filter_upwards [hi] with x hx
      refine hx.trans_eq ?_
      change M * (((1 - b) * t) ^ p * ‖f‖) +
        ρ * (L * (b * t) ^ p * ‖f‖ + ρ ^ n * A) = _
      rw [Real.mul_rpow h₁.le ht.le, Real.mul_rpow hb.le ht.le, pow_succ]
      linear_combination -(t ^ p * ‖f‖) * hLe
  intro t ht ht'
  filter_upwards [ae_all_iff.mpr (fun n => hn n t ht ht')] with x hx
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').mul_const A
  have hlim' : Tendsto (fun n : ℕ => L * t ^ p * ‖f‖ + ρ ^ n * A) atTop
      (𝓝 (L * t ^ p * ‖f‖)) := by simpa using hlim.const_add (L * t ^ p * ‖f‖)
  exact ge_of_tendsto hlim' (Eventually.of_forall hx)

private theorem heat_ultra_extension (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0) (C : ℝ)
    (h : ∀ (f : HeatL2 k a) (A : ℝ), 0 ≤ A → (∀ᵐ x ∂relativeUniform k a, |f x| ≤ A) →
      ∀ᵐ x ∂relativeUniform k a, |neumannSemigroupL2 hk ha t f x| ≤ C * ‖f‖) :
    ∀ f : HeatL2 k a, ∀ᵐ x ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t f x| ≤ C * ‖f‖ := by
  have := relativeUniform_prob hk ha
  let e := heatL2Const hk ha 1
  let S := neumannSemigroupL2 hk ha t
  let F := fun f : HeatL2 k a => (C * ‖f‖) • e - heatL2Abs (S f)
  have hc : Continuous (heatL2Abs (k := k) (a := a)) :=
    continuous_id.add (Lp.continuous_negPart.const_smul (2 : ℝ))
  have hF : Continuous F :=
    ((continuous_const.mul continuous_norm).smul continuous_const).sub (hc.comp S.continuous)
  have he (f : HeatL2 k a) : (∀ᵐ x ∂relativeUniform k a, 0 ≤ F f x) ↔
      ∀ᵐ x ∂relativeUniform k a, |S f x| ≤ C * ‖f‖ := by
    apply eventually_congr
    filter_upwards [Lp.coeFn_sub ((C * ‖f‖) • e) (heatL2Abs (S f)), Lp.coeFn_smul (C * ‖f‖) e,
      heatL2Const_coe hk ha 1, heatL2Abs_coe (S f)] with x h₁ h₂ h₃ h₄
    simp only [F, h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, e, h₃, h₄, mul_one, sub_nonneg]
  intro f
  apply (he f).mp
  refine closure_minimal ?_ ((heatL2_nonneg_isClosed k a).preimage hF)
    (Lp.dense_hasCompactSupport_contDiff (E := V k) (F := ℝ)
      (μ := relativeUniform k a) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f)
  rintro w ⟨g, hw, _, hdiff⟩
  obtain ⟨A, hA⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn
    hdiff.continuous.continuousOn
  apply (he w).mpr
  refine h w |A| (abs_nonneg _) ?_
  filter_upwards [hw, ae_relativeBody] with x hx hy
  rw [hx, ← Real.norm_eq_abs]
  exact (hA x hy).trans (le_abs_self _)

/-- Positive-time smoothing from L² to the essential supremum norm. The
constant depends only on the body and elapsed time. -/
theorem neumannSemigroupL2_ultracontractive (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : HeatL2 k a, ∀ᵐ x ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t.toNNReal f x| ≤ C * ‖f‖ := by
  let s := min t 1
  have hs : 0 < s := lt_min ht zero_lt_one
  have hs' : 0 ≤ t - s := sub_nonneg.mpr (min_le_left _ _)
  obtain ⟨L, hL, h⟩ := heat_ultra_constants hk ha
  let C := L * s ^ (-((d k : ℝ) / 2))
  have hC : 0 < C := by unfold C; positivity
  have hb := heat_ultra_extension hk ha s.toNNReal C
    (fun f A hA hf => h f A hA hf s hs (min_le_right _ _))
  refine ⟨C, hC, fun f => ?_⟩
  have he := heat_semigroup_add hk ha hs.le hs' f
  rw [add_sub_cancel] at he
  rw [he]
  exact (hb _).mono fun x hx => hx.trans
    (mul_le_mul_of_nonneg_left (heat_semigroup_norm hk ha _ f) hC.le)

private theorem heat_orbit_continuous (hk : 0 < k) (ha : 0 < a) (f : HeatL2 k a) :
    Continuous (fun t : ℝ => neumannSemigroupL2 hk ha t.toNNReal f) := by
  simpa only [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
    (neumannSemigroupL2 hk ha).continuous_realOperator_apply f

private theorem heat_orbit_uniform_right (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ x ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha h.toNNReal (neumannSemigroupL2 hk ha t.toNNReal f) x -
        neumannSemigroupL2 hk ha t.toNNReal f x| ≤ ε := by
  let S := neumannSemigroupL2 hk ha
  let U := fun h : ℝ => S h.toNNReal f
  obtain ⟨C, hC, hb⟩ := neumannSemigroupL2_ultracontractive hk ha ht
  have hu : U 0 = f := by
    simpa only [U, Real.toNNReal_zero, ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      using S.map_zero_apply f
  have hc : Continuous (fun h => C * ‖U h - f‖) :=
    continuous_const.mul ((heat_orbit_continuous hk ha f).sub continuous_const).norm
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), C * ‖U h - f‖ < ε :=
    hc.continuousAt.eventually (eventually_lt_nhds (by simpa [hu] using hε : C * ‖U 0 - f‖ < ε))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsmall] with h hh hsm
  have hh' : 0 < h := hh
  have he : S h.toNNReal (S t.toNNReal f) = S t.toNNReal (U h) := by
    rw [← heat_semigroup_add hk ha hh'.le ht.le, add_comm, heat_semigroup_add hk ha ht.le hh'.le]
  have hl := hb (U h - f)
  rw [map_sub] at hl
  change ∀ᵐ x ∂relativeUniform k a, |S h.toNNReal (S t.toNNReal f) x - S t.toNNReal f x| ≤ ε
  rw [he]
  filter_upwards [hl, Lp.coeFn_sub (S t.toNNReal (U h)) (S t.toNNReal f)] with x hx hx'
  exact (congrArg abs hx').ge.trans (hx.trans (le_of_lt hsm))

private theorem heat_semigroup_abs_mono (hk : 0 < k) (ha : 0 < a)
    (t : ℝ≥0) {f g : HeatL2 k a} (h : ∀ᵐ x ∂relativeUniform k a, |f x| ≤ g x) :
    ∀ᵐ x ∂relativeUniform k a, |neumannSemigroupL2 hk ha t f x| ≤ neumannSemigroupL2 hk ha t g x := by
  let S := neumannSemigroupL2 hk ha t
  have hu : ∀ᵐ x ∂relativeUniform k a, S f x ≤ S g x :=
    neumannSemigroupL2_mono hk ha t (h.mono fun _ hx => (le_abs_self _).trans hx)
  have hl : ∀ᵐ x ∂relativeUniform k a, S (-f) x ≤ S g x := by
    refine neumannSemigroupL2_mono hk ha t ?_
    filter_upwards [h, Lp.coeFn_neg f] with x hx he
    rw [he, Pi.neg_apply]
    exact (neg_le_abs _).trans hx
  rw [map_neg] at hl
  filter_upwards [hu, hl, Lp.coeFn_neg (S f)] with x h₁ h₂ he
  rw [he, Pi.neg_apply] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

private theorem heat_modulus_estimate (hk : 0 < k) (ha : 0 < a)
    {g : V k → ℝ} (hg : MemLp g 2 (relativeUniform k a)) {ε C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
      |g y - g x| ≤ ε + C * ‖y - x‖ ^ 2) (t : ℝ≥0) (x : V k) (hx : x ∈ relativeBody k a) :
    ∀ᵐ y ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t (hg.toLp g) y - g x| ≤
        ε + C * (‖y - x‖ ^ 2 + 2 * d k * (t : ℝ)) := by
  let S := neumannSemigroupL2 hk ha t
  let b := heatL2Const hk ha (g x)
  let e := heatL2Const hk ha ε
  have hq := continuous_memLp_relativeUniform hk ha
    (show Continuous (fun y => ‖y - x‖ ^ 2) by fun_prop)
  let q := hq.toLp (fun y => ‖y - x‖ ^ 2)
  have hu : ∀ᵐ y ∂relativeUniform k a, |(hg.toLp _ - b) y| ≤ (e + C • q) y := by
    filter_upwards [ae_relativeBody, Lp.coeFn_sub (hg.toLp _) b, Lp.coeFn_add e (C • q),
      Lp.coeFn_smul C q, heatL2Const_coe hk ha (g x), heatL2Const_coe hk ha ε, hg.coeFn_toLp,
      hq.coeFn_toLp] with y hy h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁, h₂, Pi.sub_apply, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul,
      b, e, q, h₄, h₅, h₆, h₇]
    exact hm x hx y hy
  have hv := heat_semigroup_abs_mono hk ha t hu
  rw [map_sub, map_add, map_smul, show b = _ from rfl, neumannSemigroupL2_const,
    show e = _ from rfl, neumannSemigroupL2_const] at hv
  filter_upwards [hv, Lp.coeFn_sub (S (hg.toLp _)) b, Lp.coeFn_add e (C • S q),
    Lp.coeFn_smul C (S q), heatL2Const_coe hk ha (g x), heatL2Const_coe hk ha ε,
    neumannSemigroupL2_dist_sq_le hk ha hx t hq] with y hy h₁ h₂ h₃ h₄ h₅ h₆
  change |(S (hg.toLp _) - b) y| ≤ (e + C • S q) y at hy
  simp only [h₁, h₂, Pi.sub_apply, Pi.add_apply, h₃, Pi.smul_apply, smul_eq_mul,
    b, e, h₄, h₅] at hy
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₆ hC))

private theorem heat_ae_all_centers (hk : 0 < k) (ha : 0 < a) {F : V k → V k → ℝ}
    (hc : ∀ y, ContinuousOn (F y) (relativeBody k a))
    (h : ∀ x ∈ relativeBody k a, ∀ᵐ y ∂relativeUniform k a, F y x ≤ 0) :
    ∀ᵐ y ∂relativeUniform k a, ∀ x ∈ relativeBody k a, F y x ≤ 0 := by
  have : Nonempty (relativeBody k a) := ⟨0, interior_subset (zero_mem_interior_relativeBody hk ha)⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (relativeBody k a)
  filter_upwards [ae_all_iff.mpr fun n => h (u n) (u n).property] with y hy
  intro x hx
  exact hu.induction_on (p := fun z => F y z ≤ 0) ⟨x, hx⟩
    (isClosed_le (hc y).domRestrict continuous_const) hy

/-- Strong continuity at zero in the essential supremum norm for spatially
continuous data. A common null set for all centers is obtained by density. -/
theorem neumannSemigroupL2_uniform_initial (hk : 0 < k) (ha : 0 < a)
    {g : V k → ℝ} (hg : MemLp g 2 (relativeUniform k a))
    (hc : ContinuousOn g (relativeBody k a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ y ∂relativeUniform k a,
      |neumannSemigroupL2 hk ha t.toNNReal (hg.toLp _) y - g y| ≤ ε := by
  obtain ⟨C, hC, hm⟩ := heat_modulus hc (half_pos hε)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ε / 2 + C * (2 * d k * t) < ε := by
    have h : Continuous (fun t : ℝ => ε / 2 + C * (2 * d k * t)) := by fun_prop
    exact ((h.tendsto 0).eventually (eventually_lt_nhds
      (by simpa using half_lt_self hε : ε / 2 + C * (2 * d k * (0 : ℝ)) < ε))).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht'
  let U := neumannSemigroupL2 hk ha t.toNNReal (hg.toLp _)
  let F := fun y x => |U y - g x| - (ε / 2 + C * (‖y - x‖ ^ 2 + 2 * d k * t))
  have hF (y) : ContinuousOn (F y) (relativeBody k a) := by unfold F; fun_prop
  have h (x) (hx : x ∈ relativeBody k a) : ∀ᵐ y ∂relativeUniform k a, F y x ≤ 0 := by
    have h := heat_modulus_estimate hk ha hg hC hm t.toNNReal x hx
    rw [Real.coe_toNNReal _ (show 0 < t from ht').le] at h
    exact h.mono fun _ hy => sub_nonpos.mpr hy
  filter_upwards [ae_relativeBody, heat_ae_all_centers hk ha hF h] with y hy hy'
  have he := hy' y hy
  simp only [F, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, sub_nonpos] at he
  exact he.trans ht.le

theorem relativeUniform_leOn_of_ae_le (hk : 0 < k) (ha : 0 < a)
    {f g : V k → ℝ} (hf : ContinuousOn f (relativeBody k a))
    (hg : ContinuousOn g (relativeBody k a)) (h : ∀ᵐ x ∂relativeUniform k a, f x ≤ g x) :
    ∀ x ∈ relativeBody k a, f x ≤ g x := by
  have he : f ⊓ g =ᵐ[relativeUniform k a] f := h.mono fun x hx => min_eq_left hx
  intro x hx
  exact inf_eq_left.mp (relativeUniform_eqOn_of_ae_eq hk ha (hf.inf hg) hf he hx)

private theorem heat_continuous_of_approx (hk : 0 < k) (ha : 0 < a)
    {u : HeatL2 k a} {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) (hlim : Tendsto b atTop (𝓝 0))
    (h : ∀ n, ∃ g : V k → ℝ, Continuous g ∧
      ∀ᵐ x ∂relativeUniform k a, |u x - g x| ≤ b n) :
    ∃ g : C(relativeBody k a, ℝ), heatContinuousL2 hk ha g = u := by
  let : CompactSpace (relativeBody k a) := isCompact_iff_compactSpace.mp (compact_relativeBody k a)
  choose g hc hg using h
  let G : ℕ → C(relativeBody k a, ℝ) := fun n =>
    ⟨(relativeBody k a).domRestrict (g n), (hc n).continuousOn.domRestrict⟩
  have hdist (n m) : dist (G n) (G m) ≤ b n + b m := by
    apply (ContinuousMap.dist_le (add_nonneg (hb n) (hb m))).mpr
    have he : ∀ᵐ x ∂relativeUniform k a, dist (g n x) (g m x) ≤ b n + b m := by
      filter_upwards [hg n, hg m] with x hx hy
      rw [Real.dist_eq]
      refine (abs_sub_le _ (u x) _).trans (add_le_add ?_ hy)
      rwa [abs_sub_comm]
    intro x
    exact relativeUniform_leOn_of_ae_le hk ha ((hc n).dist (hc m)).continuousOn
      continuousOn_const he x x.property
  have hC : CauchySeq G := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds (half_pos hε)))
    exact ⟨N, fun n hn m hm => (hdist n m).trans_lt
      ((add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves ε))⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨v, Lp.ext ?_⟩
  filter_upwards [ae_relativeBody, ae_all_iff.mpr hg, heatContinuousL2_coe hk ha v] with x hx h₁ h₂
  have hr : heatRetract hk ha x = ⟨x, hx⟩ := heatRetract_eq hk ha ⟨x, hx⟩
  rw [h₂, hr]
  have ht : Tendsto (fun n => g n x) atTop (𝓝 (u x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
    intro n
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h₁ n
  have ht' : Tendsto (fun n => g n x) atTop (𝓝 (v ⟨x, hx⟩)) :=
    ((continuous_eval_const (⟨x, hx⟩ : relativeBody k a)).tendsto v).comp hv
  exact tendsto_nhds_unique ht' ht

private theorem heat_approx_improve (hk : 0 < k) (ha : 0 < a)
    {u : HeatL2 k a} (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ᵐ x ∂relativeUniform k a, |neumannSemigroupL2 hk ha h.toNNReal u x - u x| ≤ ε)
    {ρ : ℝ} (hres : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ B : ℝ, 0 ≤ B →
      ∀ g : HeatL2 k a, (∀ᵐ y ∂relativeUniform k a, |g y| ≤ B) →
        ∀ᵐ x ∂relativeUniform k a,
          |neumannSemigroupL2 hk ha r.toNNReal g x - heatFreePart k a r g x| ≤ ρ * B)
    {α B : ℝ} (hα : ρ < α) (hB : 0 < B) {g : V k → ℝ} (hc : Continuous g)
    (hg : ∀ᵐ x ∂relativeUniform k a, |u x - g x| ≤ B) :
    ∃ G : V k → ℝ, Continuous G ∧
      ∀ᵐ x ∂relativeUniform k a, |u x - G x| ≤ α * B := by
  let ε := (α - ρ) * B / 2
  have hε : 0 < ε := half_pos (mul_pos (sub_pos.mpr hα) hB)
  have hm := continuous_memLp_relativeUniform hk ha hc
  let v := hm.toLp g
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
  obtain ⟨h, ⟨hh₀, hh₁⟩, h₁, h₂⟩ := (hh.and ((hu ε hε).and
    (neumannSemigroupL2_uniform_initial hk ha hm hc.continuousOn hε))).exists
  have hb : ∀ᵐ y ∂relativeUniform k a, |(u - v) y| ≤ B := by
    filter_upwards [hg, hm.coeFn_toLp, Lp.coeFn_sub u v] with y hy he hsub
    simpa only [hsub, Pi.sub_apply, v, he] using hy
  let S := neumannSemigroupL2 hk ha h.toNNReal
  have hr := hres h hh₀ hh₁ B hB.le (u - v) hb
  rw [map_sub] at hr
  refine ⟨g + heatFreePart k a h (u - v), hc.add (heatFreePart_continuous hk ha hh₀ _), ?_⟩
  filter_upwards [h₁, h₂, hr, Lp.coeFn_sub (S u) (S v)] with x hx hy hz he
  change |S u x - u x| ≤ ε at hx
  change |S v x - g x| ≤ ε at hy
  change |(S u - S v) x - heatFreePart k a h (u - v) x| ≤ ρ * B at hz
  rw [he, Pi.sub_apply, abs_le] at hz
  rw [abs_le] at hx hy
  rw [Pi.add_apply, abs_le]
  unfold ε at hx hy
  constructor <;> linarith

/-- Every positive-time L² orbit has a continuous representative on the
entire closed body. The approximation contracts the essential error by
a fixed factor, using small increments of the same semigroup. -/
theorem neumannSemigroupL2_continuous (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) (f : HeatL2 k a) :
    ∃ g : C(relativeBody k a, ℝ),
      heatContinuousL2 hk ha g = neumannSemigroupL2 hk ha t.toNNReal f := by
  let u := neumannSemigroupL2 hk ha t.toNNReal f
  obtain ⟨ρ, hρ, hρ', hr⟩ := exists_heatFreePart_residual hk ha
  obtain ⟨α, hα, hα'⟩ := exists_between hρ'
  have ha' := hρ.trans hα
  obtain ⟨C, hC, h⟩ := neumannSemigroupL2_ultracontractive hk ha ht
  let A := C * ‖f‖ + 1
  have hA : 0 < A := by unfold A; positivity
  let b := fun n : ℕ => α ^ n * A
  have hb (n) : 0 < b n := mul_pos (pow_pos ha' n) hA
  have hlim : Tendsto b atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha'.le hα').mul_const A
  refine heat_continuous_of_approx hk ha (fun n => (hb n).le) hlim ?_
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    filter_upwards [h f] with x hx
    simp only [sub_zero, b, pow_zero, one_mul, A]
    exact hx.trans (le_add_of_nonneg_right zero_le_one)
  | succ n ih =>
    obtain ⟨g, hc, hg⟩ := ih
    rw [show b (n + 1) = α * b n by unfold b; rw [pow_succ', mul_assoc]]
    exact heat_approx_improve hk ha (u := u)
      (fun _ hε => heat_orbit_uniform_right hk ha ht f hε) hr hα (hb n) hc hg

/-- Invariance of the continuous classes, proved from the form. -/
theorem neumannFellerL2 (hk : 0 < k) (ha : 0 < a) : NeumannFellerL2 hk ha := by
  intro t f
  rcases eq_or_lt_of_le t.property with ht | ht
  · have hzero : t = 0 := Subtype.ext ht.symm
    refine ⟨f, ?_⟩
    rw [hzero]
    simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      ((neumannSemigroupL2 hk ha).map_zero_apply (heatContinuousL2 hk ha f)).symm
  · simpa only [Real.toNNReal_coe] using
      neumannSemigroupL2_continuous hk ha (t := (t : ℝ)) ht (heatContinuousL2 hk ha f)

/-- The conservative Neumann kernel with all starting points and the
full weak test class of HeatAPI, constructed from the closed graph. -/
theorem exists_neumannSpec (hk : 0 < k) (ha : 0 < a) :
    ∃ P : HeatKernel k, NeumannSpec k a P :=
  (neumannFellerL2 hk ha).exists_neumannSpec hk ha

end FreePart

section Density

private def heatSmoothed (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    HeatL2 k a →ₗ[ℝ] C(relativeBody k a, ℝ) where
  toFun f := (neumannSemigroupL2_continuous hk ha ht f).choose
  map_add' f g := by
    apply heatContinuousL2_injective hk ha
    rw [(neumannSemigroupL2_continuous hk ha ht (f + g)).choose_spec, map_add (heatContinuousL2 hk ha),
      (neumannSemigroupL2_continuous hk ha ht _).choose_spec,
      (neumannSemigroupL2_continuous hk ha ht _).choose_spec, map_add]
  map_smul' c f := by
    apply heatContinuousL2_injective hk ha
    rw [RingHom.id_apply, (neumannSemigroupL2_continuous hk ha ht (c • f)).choose_spec,
      map_smul (heatContinuousL2 hk ha),
      (neumannSemigroupL2_continuous hk ha ht _).choose_spec, map_smul]

private theorem heatSmoothed_spec (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) : heatContinuousL2 hk ha (heatSmoothed hk ha ht f) =
      neumannSemigroupL2 hk ha t.toNNReal f :=
  (neumannSemigroupL2_continuous hk ha ht f).choose_spec

private theorem heatSmoothed_ae (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) : (fun x => heatSmoothed hk ha ht f (heatRetract hk ha x))
      =ᵐ[relativeUniform k a] neumannSemigroupL2 hk ha t.toNNReal f := by
  rw [← heatSmoothed_spec hk ha ht f]
  exact (heatContinuousL2_coe hk ha _).symm

private theorem heatSmoothed_norm_bound (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : relativeBody k a) (f : HeatL2 k a),
      ‖heatSmoothed hk ha ht f x‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := neumannSemigroupL2_ultracontractive hk ha ht
  refine ⟨C, hC, fun x f => ?_⟩
  have hc := (heatSmoothed hk ha ht f).continuous.comp_continuousOn
    (continuousOn_heatRetract hk ha)
  have hb : ∀ᵐ y ∂relativeUniform k a, ‖heatSmoothed hk ha ht f (heatRetract hk ha y)‖ ≤
      C * ‖f‖ := by
    filter_upwards [heatSmoothed_ae hk ha ht f, h f] with y hy he
    rwa [Real.norm_eq_abs, hy]
  have hl := relativeUniform_leOn_of_ae_le hk ha hc.norm continuousOn_const hb x x.property
  simpa only [Function.comp_apply, heatRetract_eq] using hl

private theorem exists_heatState (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    ∃ K : relativeBody k a → HeatL2 k a,
      (∀ x f, ⟪K x, f⟫_ℝ = heatSmoothed hk ha ht f x) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, ‖K x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := heatSmoothed_norm_bound hk ha ht
  let L : relativeBody k a → HeatL2 k a →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun f => heatSmoothed hk ha ht f x
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  let D := InnerProductSpace.toDual ℝ (HeatL2 k a)
  refine ⟨fun x => D.symm ((L x).mkContinuous C (h x)), fun x f => ?_, C, hC, fun x => ?_⟩
  · exact InnerProductSpace.toDual_symm_apply
  · rw [D.symm.norm_map]
    exact (L x).mkContinuous_norm_le hC.le (h x)

private def heatState (hk : 0 < k) (ha : 0 < a) (t : ℝ) : relativeBody k a → HeatL2 k a :=
  if ht : 0 < t then (exists_heatState hk ha ht).choose else 0

private theorem heatState_eval (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : relativeBody k a) (f : HeatL2 k a) :
    ⟪heatState hk ha t x, f⟫_ℝ = heatSmoothed hk ha ht f x := by
  rw [heatState, dite_eq_left ht]
  exact (exists_heatState hk ha ht).choose_spec.1 x f

private theorem heatState_bound (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖heatState hk ha t x‖ ≤ C := by
  rw [heatState, dite_eq_left ht]
  exact (exists_heatState hk ha ht).choose_spec.2

private theorem heatState_weak (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (f : HeatL2 k a) : Continuous (fun x => ⟪heatState hk ha t x, f⟫_ℝ) := by
  simp_rw [heatState_eval hk ha ht]
  exact (heatSmoothed hk ha ht f).continuous

private theorem heatState_step (hk : 0 < k) (ha : 0 < a) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (x : relativeBody k a) :
    heatState hk ha (s + t) x = neumannSemigroupL2 hk ha t.toNNReal (heatState hk ha s x) := by
  have hst := add_pos_of_pos_of_nonneg hs ht
  apply ext_inner_right ℝ
  intro f
  rw [neumannSemigroupL2_symmetric, heatState_eval hk ha hst, heatState_eval hk ha hs]
  suffices heatSmoothed hk ha hst f =
      heatSmoothed hk ha hs (neumannSemigroupL2 hk ha t.toNNReal f) from DFunLike.congr_fun this x
  apply heatContinuousL2_injective hk ha
  rw [heatSmoothed_spec, heatSmoothed_spec, heat_semigroup_add hk ha hs.le ht]

private theorem heatState_split (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : relativeBody k a) :
    heatState hk ha t x =ᵐ[relativeUniform k a] fun y =>
      ⟪heatState hk ha (t / 2) (heatRetract hk ha y), heatState hk ha (t / 2) x⟫_ℝ := by
  have he := heatState_step hk ha (half_pos ht) (half_pos ht).le x
  rw [add_halves] at he
  rw [he]
  simp_rw [heatState_eval hk ha (half_pos ht)]
  exact (heatSmoothed_ae hk ha (half_pos ht) _).symm

private theorem heatState_continuous_norm_sq (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) : Continuous (fun x => ‖heatState hk ha t x‖ ^ 2) := by
  have := relativeUniform_prob hk ha
  let K := heatState hk ha (t / 2)
  let r := heatRetract hk ha
  let F := fun x y => ⟪K (r y), K x⟫_ℝ ^ 2
  obtain ⟨C, hC, hb⟩ := heatState_bound hk ha (half_pos ht)
  have hm (x) : AEStronglyMeasurable (F x) (relativeUniform k a) :=
    (((heatState_weak hk ha (half_pos ht) (K x)).pow 2).measurable.comp
      (measurable_heatRetract hk ha)).aestronglyMeasurable
  have hbound (x) : ∀ᵐ y ∂relativeUniform k a, ‖F x y‖ ≤ (C * C) ^ 2 := by
    refine ae_of_all _ fun y => ?_
    rw [show F x y = _ from rfl, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hb _) (hb _) (norm_nonneg _) hC.le)) _
  have hc : ∀ᵐ y ∂relativeUniform k a, Continuous (fun x => F x y) := by
    refine ae_of_all _ fun y => ?_
    unfold F
    simp_rw [real_inner_comm _ (K (r y))]
    exact (heatState_weak hk ha (half_pos ht) (K (r y))).pow 2
  have hi := continuous_of_dominated hm hbound (integrable_const _) hc
  refine hi.congr fun x => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatState_split hk ha ht x] with y hy
  simp only [F, K, r, hy, RCLike.inner_apply, conj_trivial, sq]

private theorem heatState_continuous (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    Continuous (heatState hk ha t) := by
  rw [continuous_iff_continuousAt]
  intro x
  let K := heatState hk ha t
  have hc : Continuous (fun y => ‖K y - K x‖) := by
    have h : Continuous (fun y => ‖K y - K x‖ ^ 2) := by
      simp_rw [norm_sub_sq_real]
      exact ((heatState_continuous_norm_sq hk ha ht).sub
        (continuous_const.mul (heatState_weak hk ha ht (K x)))).add continuous_const
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [K, sub_self, norm_zero] using hc.tendsto x

private theorem heat_semigroup_joint (hk : 0 < k) (ha : 0 < a) :
    Continuous (fun p : ℝ × HeatL2 k a => neumannSemigroupL2 hk ha p.1.toNNReal p.2) := by
  let S := neumannSemigroupL2 hk ha
  rw [continuous_iff_continuousAt]
  rintro ⟨t, f⟩
  have ht : Tendsto (fun p : ℝ × HeatL2 k a => S p.1.toNNReal f) (𝓝 (t, f))
      (𝓝 (S t.toNNReal f)) := ((heat_orbit_continuous hk ha f).comp continuous_fst).tendsto _
  have hf : Tendsto (fun p : ℝ × HeatL2 k a => p.2) (𝓝 (t, f)) (𝓝 f) := continuous_snd.tendsto _
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htm := (tendsto_iff_norm_sub_tendsto_zero.mp hf).add
    (tendsto_iff_norm_sub_tendsto_zero.mp ht)
  rw [add_zero] at htm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) htm
  have he := heat_semigroup_norm hk ha p.1.toNNReal (p.2 - f)
  rw [map_sub] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ (S p.1.toNNReal f) _).trans (add_le_add he le_rfl)

private theorem heatState_joint (hk : 0 < k) (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × relativeBody k a => heatState hk ha p.1 p.2)
      (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  change 0 < t at ht
  let b := t / 2
  have hb : 0 < b := half_pos ht
  have hc : Continuous (fun p : ℝ × relativeBody k a =>
      neumannSemigroupL2 hk ha (p.1 - b).toNNReal (heatState hk ha b p.2)) :=
    (heat_semigroup_joint hk ha).comp ((continuous_fst.sub continuous_const).prodMk
      ((heatState_continuous hk ha hb).comp continuous_snd))
  apply ContinuousAt.continuousWithinAt
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  have he : ∀ᶠ p : ℝ × relativeBody k a in 𝓝 (t, x), b < p.1 :=
    continuous_fst.continuousAt.eventually (eventually_gt_nhds (half_lt_self ht))
  filter_upwards [he] with p hp
  have h := heatState_step hk ha hb (sub_nonneg.mpr hp.le) p.2
  rwa [add_sub_cancel] at h

/-- Density with respect to normalized intrinsic volume. Values outside
the polytope are chosen by measurable retraction. -/
@[no_expose] def neumannDensity (hk : 0 < k) (ha : 0 < a) (t : ℝ) (x y : V k) : ℝ :=
  ⟪heatState hk ha (t / 2) (heatRetract hk ha y),
    heatState hk ha (t / 2) (heatRetract hk ha x)⟫_ℝ

theorem neumannDensity_symmetric (hk : 0 < k) (ha : 0 < a) (t : ℝ) (x y : V k) :
    neumannDensity hk ha t x y = neumannDensity hk ha t y x :=
  real_inner_comm _ _

theorem neumannDensity_measurable (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : V k) : Measurable (neumannDensity hk ha t x) :=
  (heatState_weak hk ha (half_pos ht)
    (heatState hk ha (t / 2) (heatRetract hk ha x))).measurable.comp (measurable_heatRetract hk ha)

theorem neumannDensity_continuous (hk : 0 < k) (ha : 0 < a) :
    ContinuousOn (fun z : ℝ × V k × V k => neumannDensity hk ha z.1 z.2.1 z.2.2)
      (Ioi 0 ×ˢ relativeBody k a ×ˢ relativeBody k a) := by
  let D := Ioi (0 : ℝ) ×ˢ relativeBody k a ×ˢ relativeBody k a
  let r := heatRetract hk ha
  have h (g : ℝ × V k × V k → V k) (hc : Continuous g) (hg : MapsTo g D (relativeBody k a)) :
      ContinuousOn (fun z => heatState hk ha (z.1 / 2) (r (g z))) D := by
    exact (heatState_joint hk ha).comp'
      ((continuousOn_fst.div_const 2).prodMk
        ((continuousOn_heatRetract hk ha).comp' hc.continuousOn hg))
      (fun _ hz => ⟨half_pos (show 0 < _ from hz.1), mem_univ _⟩)
  exact (h (fun z => z.2.2) continuous_snd.snd (fun _ hz => hz.2.2)).inner
    (h (fun z => z.2.1) continuous_snd.fst (fun _ hz => hz.2.1))

private theorem neumannDensity_ae (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : V k) : neumannDensity hk ha t x =ᵐ[relativeUniform k a]
      heatState hk ha t (heatRetract hk ha x) :=
  (heatState_split hk ha ht _).symm

theorem neumannDensity_memLp (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    (x : V k) : MemLp (neumannDensity hk ha t x) 2 (relativeUniform k a) :=
  (Lp.memLp _).ae_eq (neumannDensity_ae hk ha ht x).symm

private theorem heatState_gaussian_le (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {x : V k} (hx : x ∈ relativeBody k a) :
    ∀ᵐ y ∂relativeUniform k a, ((heatGaussianTotal k a)⁻¹ • heatGaussianL2 hk ha x t) y ≤
      heatState hk ha t (heatRetract hk ha x) y := by
  apply heatL2_le_of_test
  intro f hf
  rw [real_inner_smul_right, ← heatFree_eq_inner hk ha, real_inner_comm _ f,
    heatState_eval hk ha ht]
  have he : ∀ᵐ y ∂relativeUniform k a,
      heatFreePart k a t f y ≤ heatSmoothed hk ha ht f (heatRetract hk ha y) := by
    filter_upwards [heatFreePart_le hk ha ht f hf, heatSmoothed_ae hk ha ht f] with y hy he
    exact hy.trans he.ge
  exact relativeUniform_leOn_of_ae_le hk ha (heatFreePart_continuous hk ha ht f).continuousOn
    ((heatSmoothed hk ha ht f).continuous.comp_continuousOn (continuousOn_heatRetract hk ha))
    he x hx

/-- Pointwise free Gaussian lower bound, with neither starting points
nor endpoints excluded, even on lower-dimensional faces. -/
theorem neumannDensity_gaussian_lower (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {x y : V k} (hx : x ∈ relativeBody k a) (hy : y ∈ relativeBody k a) :
    (volume (relativeBody k a)).toReal / (4 * Real.pi) ^ ((d k : ℝ) / 2) *
      (t ^ (-((d k : ℝ) / 2)) * Real.exp (-‖y - x‖ ^ 2 / (4 * t))) ≤
        neumannDensity hk ha t x y := by
  have h₁ : ContinuousOn (neumannDensity hk ha t x) (relativeBody k a) :=
    (neumannDensity_continuous hk ha).comp'
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
      (fun _ hz => ⟨ht, hx, hz⟩)
  have h₂ : Continuous (fun z => (heatGaussianTotal k a)⁻¹ * heatGaussian t x z) :=
    continuous_const.mul (heatGaussian_continuous t x)
  have he : (volume (relativeBody k a)).toReal / (4 * Real.pi) ^ ((d k : ℝ) / 2) =
      (heatGaussianTotal k a)⁻¹ := by
    rw [heatGaussianTotal, mul_inv, inv_inv, div_eq_mul_inv]
  rw [he]
  refine relativeUniform_leOn_of_ae_le hk ha h₂.continuousOn h₁ ?_ y hy
  filter_upwards [heatState_gaussian_le hk ha ht hx, heatGaussianL2_coe hk ha x t,
    neumannDensity_ae hk ha ht x,
    Lp.coeFn_smul (heatGaussianTotal k a)⁻¹ (heatGaussianL2 hk ha x t)] with z hz h₁' h₂' h₃
  simpa only [h₃, Pi.smul_apply, smul_eq_mul, h₁', h₂'] using hz

theorem neumannDensity_pos (hk : 0 < k) (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {x y : V k} (hx : x ∈ relativeBody k a) (hy : y ∈ relativeBody k a) :
    0 < neumannDensity hk ha t x y := by
  have hv := ENNReal.toReal_pos (relative_volume_pos hk ha).ne' (relative_volume_lt_top k a).ne
  exact lt_of_lt_of_le (by positivity) (neumannDensity_gaussian_lower hk ha ht hx hy)

private theorem heatState_action (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {t : ℝ} (ht : 0 < t) {x : V k} (hx : x ∈ relativeBody k a)
    (f : BoundedContinuousFunction (V k) ℝ) :
    (∫ y, f y ∂P t.toNNReal x) = ⟪heatState hk ha t (heatRetract hk ha x),
      (continuous_memLp_relativeUniform hk ha f.continuous).toLp f⟫_ℝ := by
  let hf := continuous_memLp_relativeUniform hk ha f.continuous
  let g := heatSmoothed hk ha ht (hf.toLp f)
  rw [heatState_eval hk ha ht]
  have hl := (hP.weak f).ae_eq_semigroupL2 hk ha hf t ht.le
  have hr := heatSmoothed_ae hk ha ht (hf.toLp f)
  exact relativeUniform_eqOn_of_ae_eq hk ha ((hP.weak f).spatial t ht.le)
    (g.continuous.comp_continuousOn (continuousOn_heatRetract hk ha)) (hl.trans hr.symm) hx

/-- The density represents any kernel satisfying the weak specification.
The equality of measures holds for every starting point of the closed body. -/
theorem NeumannSpec.eq_withDensity (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {t : ℝ} (ht : 0 < t) {x : V k} (hx : x ∈ relativeBody k a) :
    P t.toNNReal x = (relativeUniform k a).withDensity
      (fun y => ENNReal.ofReal (neumannDensity hk ha t x y)) := by
  have := hP.markov t.toNNReal
  have := relativeUniform_prob hk ha
  have hi := (neumannDensity_memLp hk ha ht x).integrable (by norm_num)
  have := isFiniteMeasure_withDensity hi.lintegral_lt_top.ne
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [heatState_action hk ha hP ht hx f, L2.inner_def,
    integral_withDensity_eq_integral_toReal_smul (neumannDensity_measurable hk ha ht x).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_relativeBody, neumannDensity_ae hk ha ht x,
    (continuous_memLp_relativeUniform hk ha f.continuous).coeFn_toLp] with y hy h₁ h₂
  simp only [RCLike.inner_apply, conj_trivial, ENNReal.toReal_ofReal
    (neumannDensity_pos hk ha ht hx hy).le, ← h₁, h₂, smul_eq_mul, mul_comm]

theorem NeumannSpec.integral_eq_density (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {t : ℝ} (ht : 0 < t) {x : V k} (hx : x ∈ relativeBody k a)
    (f : V k → ℝ) :
    (∫ y, f y ∂P t.toNNReal x) =
      ∫ y, neumannDensity hk ha t x y * f y ∂relativeUniform k a := by
  rw [hP.eq_withDensity hk ha ht hx, integral_withDensity_eq_integral_toReal_smul
    (neumannDensity_measurable hk ha ht x).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_relativeBody] with y hy
  simp only [ENNReal.toReal_ofReal (neumannDensity_pos hk ha ht hx hy).le, smul_eq_mul]

theorem neumannDensity_integral_one (hk : 0 < k) (ha : 0 < a)
    {t : ℝ} (ht : 0 < t) {x : V k} (hx : x ∈ relativeBody k a) :
    (∫ y, neumannDensity hk ha t x y ∂relativeUniform k a) = 1 := by
  obtain ⟨P, hP⟩ := exists_neumannSpec hk ha
  have := hP.markov t.toNNReal
  simpa using (hP.integral_eq_density hk ha ht hx (fun _ => 1)).symm

/-- Chapman–Kolmogorov holds pointwise for the continuous density. -/
theorem neumannDensity_semigroup (hk : 0 < k) (ha : 0 < a) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : V k) {y : V k} (hy : y ∈ relativeBody k a) :
    neumannDensity hk ha (s + t) x y =
      ∫ z, neumannDensity hk ha s x z * neumannDensity hk ha t z y ∂relativeUniform k a := by
  let r := heatRetract hk ha
  let f := heatState hk ha s (r x)
  have hc : ContinuousOn (neumannDensity hk ha (s + t) x) (relativeBody k a) :=
    (heatState_weak hk ha (half_pos (add_pos hs ht)) _).comp_continuousOn
      (continuousOn_heatRetract hk ha)
  have h₁ := neumannDensity_ae hk ha (add_pos hs ht) x
  rw [heatState_step hk ha hs ht.le] at h₁
  have he : neumannDensity hk ha (s + t) x y = heatSmoothed hk ha ht f (r y) :=
    relativeUniform_eqOn_of_ae_eq hk ha hc
      ((heatSmoothed hk ha ht f).continuous.comp_continuousOn (continuousOn_heatRetract hk ha))
      (h₁.trans (heatSmoothed_ae hk ha ht f).symm) hy
  rw [he, ← heatState_eval, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [neumannDensity_ae hk ha hs x, neumannDensity_ae hk ha ht y] with z hz hz'
  simp only [RCLike.inner_apply, conj_trivial, neumannDensity_symmetric hk ha t z y,
    hz, hz', f, r]

private theorem heat_action_L2 (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {t : ℝ} (ht : 0 < t) {x : V k} (hx : x ∈ relativeBody k a)
    {g : V k → ℝ} (hg : MemLp g 2 (relativeUniform k a)) :
    (∫ y, g y ∂P t.toNNReal x) = heatSmoothed hk ha ht (hg.toLp g) (heatRetract hk ha x) := by
  rw [hP.integral_eq_density hk ha ht hx, ← heatState_eval, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [neumannDensity_ae hk ha ht x, hg.coeFn_toLp] with y h₁ h₂
  simp only [RCLike.inner_apply, conj_trivial, h₁, h₂, mul_comm]

/-- Second-moment control with an arbitrary comparison point in the
convex body. Both the initial and comparison points may be on the boundary. -/
theorem NeumannSpec.dist_sq_le (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) (t : ℝ≥0) {x z : V k}
    (hx : x ∈ relativeBody k a) (hz : z ∈ relativeBody k a) :
    (∫ y, ‖y - z‖ ^ 2 ∂P t x) ≤ ‖x - z‖ ^ 2 + 2 * d k * (t : ℝ) := by
  by_cases ht : t = 0
  · simp [ht, hP.zero x hx]
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  have hc : Continuous (fun y => ‖y - z‖ ^ 2) := by fun_prop
  have hq := continuous_memLp_relativeUniform hk ha hc
  have he := heat_action_L2 hk ha hP ht' hx hq
  rw [Real.toNNReal_coe] at he
  rw [he]
  have h₁ := heatSmoothed_ae hk ha ht' (hq.toLp _)
  rw [Real.toNNReal_coe] at h₁
  refine relativeUniform_leOn_of_ae_le hk ha
    ((heatSmoothed hk ha ht' (hq.toLp _)).continuous.comp_continuousOn
      (continuousOn_heatRetract hk ha)) (hc.add continuous_const).continuousOn ?_ x hx
  filter_upwards [h₁, neumannSemigroupL2_dist_sq_le hk ha hz t hq] with y hy he'
  exact hy.le.trans he'

/-- On each compact positive time interval the density is bounded above
and away from zero, uniformly over both spatial variables. -/
theorem neumannDensity_bounds (hk : 0 < k) (ha : 0 < a) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    ∃ c C : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
      neumannDensity hk ha r x y ∈ Icc c C := by
  let K := relativeBody k a
  let D := Icc s t ×ˢ K ×ˢ K
  have hD : IsCompact D := isCompact_Icc.prod
    ((compact_relativeBody k a).prod (compact_relativeBody k a))
  have hz : (0 : V k) ∈ K := interior_subset (zero_mem_interior_relativeBody hk ha)
  have hne : D.Nonempty := ⟨(s, 0, 0), left_mem_Icc.mpr hst, hz, hz⟩
  have hc := (neumannDensity_continuous hk ha).mono
    (show D ⊆ _ from fun _ h => ⟨hs.trans_le h.1.1, h.2⟩)
  obtain ⟨z, hz', hmin⟩ := hD.exists_isMinOn hne hc
  obtain ⟨w, _, hmax⟩ := hD.exists_isMaxOn hne hc
  exact ⟨_, _, neumannDensity_pos hk ha (hs.trans_le hz'.1.1) hz'.2.1 hz'.2.2,
    fun r hr x hx y hy =>
      ⟨isMinOn_iff.mp hmin (r, x, y) ⟨hr, hx, hy⟩,
       isMaxOn_iff.mp hmax (r, x, y) ⟨hr, hx, hy⟩⟩⟩

end Density

/-! ### Comparison with the nearest-point projection of Gaussian increments

A unit time increment has covariance twice the identity on the intrinsic
space. The mesh below is in time only. All transition comparisons take
place on the original convex body. -/

section HeatIncrement

open Reflection
open scoped ProbabilityTheory

private def heatIncrementWeight (z : V k) : ℝ :=
  ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹ * heatGaussian 1 0 z

private def heatIncrement (k : ℕ) : Measure (V k) :=
  volume.withDensity (fun z => ENNReal.ofReal (heatIncrementWeight z))

private theorem heatIncrementWeight_pos (z : V k) : 0 < heatIncrementWeight z :=
  mul_pos (by positivity) (heatGaussian_pos one_pos _ _)

private theorem heatIncrementWeight_measurable (k : ℕ) :
    Measurable (heatIncrementWeight (k := k)) :=
  measurable_const.mul (heatGaussian_continuous 1 0).measurable

private theorem heatIncrementWeight_integral (k : ℕ) :
    (∫ z : V k, heatIncrementWeight z) = 1 := by
  unfold heatIncrementWeight
  rw [integral_const_mul, heatGaussian_integral one_pos, inv_mul_cancel₀ (by positivity)]

private theorem heatIncrementWeight_integrable (k : ℕ) :
    Integrable (heatIncrementWeight (k := k)) volume := by
  by_contra hn
  exact one_ne_zero ((heatIncrementWeight_integral k).symm.trans (integral_undef hn))

private theorem heatIncrement_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V k → F) :
    (∫ z, f z ∂heatIncrement k) = ∫ z, heatIncrementWeight z • f z := by
  rw [heatIncrement, integral_withDensity_eq_integral_toReal_smul
    (heatIncrementWeight_measurable k).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heatIncrementWeight_pos _).le]

private instance heatIncrement_prob (k : ℕ) : IsProbabilityMeasure (heatIncrement k) := by
  rw [isProbabilityMeasure_iff_real]
  have h := heatIncrement_integral (k := k) (fun _ => (1 : ℝ))
  simpa [heatIncrementWeight_integral] using h

private theorem heatIncrement_charFun (v : V k) :
    charFun (heatIncrement k) v = Complex.exp (-(‖v‖ : ℂ) ^ 2) := by
  let b : ℝ := 1 / 4
  let A := ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹
  have hb : 0 < (b : ℂ).re := by change 0 < b; norm_num [b]
  have hw (z : V k) : heatIncrementWeight z = A * Real.exp (-b * ‖z‖ ^ 2) := by
    simp only [heatIncrementWeight, heatGaussian, Real.one_rpow, sub_zero, one_mul, A, b]
    congr 2
    ring
  have h (u : V k) : charFun (heatIncrement k) u =
      ((A : ℂ) * (Real.pi / (b : ℂ)) ^ (Module.finrank ℝ (V k) / 2 : ℂ)) *
        Complex.exp (-(‖u‖ : ℂ) ^ 2) := by
    rw [charFun_apply, heatIncrement_integral]
    have he (z : V k) : heatIncrementWeight z • Complex.exp (↑⟪z, u⟫_ℝ * Complex.I) =
        (A : ℂ) * Complex.exp (-(b : ℂ) * ‖z‖ ^ 2 + Complex.I * ⟪u, z⟫_ℝ) := by
      rw [hw, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add, real_inner_comm z u]
      push_cast
      ring_nf
    simp_rw [he]
    rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb,
      Complex.I_sq, neg_one_mul, mul_assoc]
    have hfour : (4 : ℂ) * b = 1 := by norm_num [b]
    rw [hfour, div_one]
  have h₀ := h 0
  simp [charFun_zero, measureReal_def] at h₀
  rw [h, ← h₀, one_mul]

private theorem heatIncrement_scalar (v : V k) :
    HasLaw (fun z : V k => ⟪v, z⟫_ℝ) (gaussianReal 0 (2 * ‖v‖₊ ^ 2)) (heatIncrement k) := by
  have hm : Measurable (fun z : V k => ⟪v, z⟫_ℝ) := by fun_prop
  refine ⟨hm.aemeasurable, Measure.ext_of_charFun (funext fun r => ?_)⟩
  have he : charFun ((heatIncrement k).map (fun z => ⟪v, z⟫_ℝ)) r =
      charFun (heatIncrement k) (r • v) := by
    rw [charFun_apply, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with z
    rw [real_inner_smul_right, RCLike.inner_apply, conj_trivial, real_inner_comm v z]
  rw [he, heatIncrement_charFun, norm_smul, charFun_gaussianReal]
  congr 1
  push_cast
  rw [Real.norm_eq_abs, mul_pow, ← Complex.ofReal_pow, sq_abs]
  push_cast
  ring

private theorem heatIncrement_inner_integrable (v : V k) :
    MemLp (fun z : V k => ⟪v, z⟫_ℝ) 2 (heatIncrement k) :=
  (heatIncrement_scalar v).memLp (memLp_id_gaussianReal' 2 (by norm_num))

private theorem heatIncrement_inner_mean (v : V k) :
    (∫ z, ⟪v, z⟫_ℝ ∂heatIncrement k) = 0 :=
  (heatIncrement_scalar v).integral_eq.trans integral_id_gaussianReal

private theorem heatIncrement_inner_sq (v : V k) :
    (∫ z, ⟪v, z⟫_ℝ ^ 2 ∂heatIncrement k) = 2 * ‖v‖ ^ 2 := by
  have h := heatIncrement_scalar v
  rw [← variance_of_integral_eq_zero h.aemeasurable (heatIncrement_inner_mean v),
    h.variance_eq, variance_id_gaussianReal]
  simp

private theorem heatIncrement_sq_integrable (k : ℕ) :
    Integrable (fun z : V k => ‖z‖ ^ 2) (heatIncrement k) := by
  let b := stdOrthonormalBasis ℝ (V k)
  simp_rw [← b.sum_sq_inner_right]
  exact integrable_finsetSum _ (fun i _ => (heatIncrement_inner_integrable (b i)).integrable_sq)

private theorem heatIncrement_second (k : ℕ) :
    (∫ z, ‖z‖ ^ 2 ∂heatIncrement k) = 2 * (d k : ℝ) := by
  let b := stdOrthonormalBasis ℝ (V k)
  simp_rw [← b.sum_sq_inner_right]
  rw [integral_finsetSum _ (fun i _ => (heatIncrement_inner_integrable (b i)).integrable_sq)]
  simp only [heatIncrement_inner_sq, b.orthonormal.1, one_pow, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, finrank_V, nsmul_eq_mul, mul_comm]

private def heatNoise (s : ℝ≥0) (w : Driver k) : V k :=
  (V k).orthogonalProjectionOnto (w s)

private theorem measurable_heatNoise (s : ℝ≥0) :
    Measurable (heatNoise (k := k) s) :=
  (V k).orthogonalProjectionOnto.continuous.measurable.comp
    (continuous_eval_const s).measurable

private theorem heatNoise_inner (s : ℝ≥0) (w : Driver k) (v : V k) :
    ⟪heatNoise s w, v⟫_ℝ = ⟪v.val, w s⟫_ℝ := by
  change ⟪«Π» k (w s), v.val⟫_ℝ = _
  rw [proj_symmetric, show «Π» k v.val = v.val from
    Submodule.starProjection_eq_self_iff.mpr v.property, real_inner_comm]

/-- In the intrinsic space the projected increment is an isotropic
Gaussian with covariance twice the elapsed time. -/
private theorem heatNoise_law {μ : Measure (Driver k)} [IsProbabilityMeasure μ]
    (h : RawBM μ (fun t w => w t)) (s h' : ℝ≥0) :
    HasLaw (fun w => heatNoise (s + h') w - heatNoise s w)
      ((heatIncrement k).map (fun z => √(h' : ℝ) • z)) μ := by
  let F := fun w : Driver k => heatNoise (s + h') w - heatNoise s w
  have hF : Measurable F := (measurable_heatNoise _).sub (measurable_heatNoise _)
  have hm : Measurable (fun z : V k => √(h' : ℝ) • z) := by fun_prop
  have : IsProbabilityMeasure ((heatIncrement k).map (fun z => √(h' : ℝ) • z)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hF.aemeasurable, Measure.ext_of_charFun (funext fun v => ?_)⟩
  let X := fun (t : ℝ≥0) (w : Driver k) => ⟪v.val, w t⟫_ℝ
  have hg : IsGaussianProcess X μ := h.linear_isGaussianProcess v.val
  have hx (t) := (hg.hasGaussianLaw_eval t).memLp_two
  have hcov (t u) : cov[X t, X u; μ] = 2 * ((min t u : ℝ≥0) : ℝ) * ‖v‖ ^ 2 := by
    rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq]
    exact h.linear_covariance _ _ _ _
  have hv : Var[fun w => X (s + h') w - X s w; μ] = 2 * h' * ‖v‖ ^ 2 := by
    rw [variance_fun_sub (hx _) (hx _), ← covariance_self (hx _).aemeasurable,
      ← covariance_self (hx _).aemeasurable, hcov, hcov, hcov, min_self, min_self,
      min_eq_right (le_add_of_nonneg_right (show 0 ≤ h' from bot_le)), NNReal.coe_add]
    ring
  have he : (fun w => ⟪F w, v⟫_ℝ) = fun w => X (s + h') w - X s w := by
    funext w
    simp only [F, X, inner_sub_left, heatNoise_inner]
  have hmean (r : ℝ≥0) : (∫ w, X r w ∂μ) = 0 := h.linear_integral _ _
  rw [charFun_map_eq_charFun_map_inner_one hF.aemeasurable v, he,
    (hg.hasGaussianLaw_fun_sub (s := s + h') (t := s)).charFun_map_eq 1,
    charFun_map_smul, heatIncrement_charFun]
  simp only [show ∀ x : ℝ, ⟪(1 : ℝ), x⟫_ℝ = x from fun x => by simp]
  rw [hv, integral_sub (hg.hasGaussianLaw_eval _).integrable (hg.hasGaussianLaw_eval _).integrable,
    hmean, hmean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (show 0 ≤ (h' : ℝ) from h'.property)]
  congr 1
  push_cast
  ring

private def heatProposal (h : ℝ) (x z : V k) : V k := x + √h • z

private def heatInside (a h : ℝ) (x : V k) (g : V k → ℝ) : ℝ :=
  ∫ z, (relativeBody k a).indicator g (heatProposal h x z) ∂heatIncrement k

private theorem heatInside_integrable (a h : ℝ) (x : V k) {g : V k → ℝ} (hg : Continuous g) :
    Integrable (fun z => (relativeBody k a).indicator g (heatProposal h x z))
      (heatIncrement k) := by
  obtain ⟨M, hM⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hg.continuousOn
  have hp : Continuous (heatProposal h x) := by unfold heatProposal; fun_prop
  refine Integrable.of_bound ((hg.measurable.indicator
    (compact_relativeBody k a).measurableSet).comp hp.measurable).aestronglyMeasurable |M| ?_
  refine ae_of_all _ fun z => ?_
  by_cases hz : heatProposal h x z ∈ relativeBody k a
  · rw [Set.indicator_of_mem hz]
    exact (hM _ hz).trans (le_abs_self M)
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact abs_nonneg _

private theorem heatIncrement_translate (x : V k) {h : ℝ} (hh : 0 < h) (g : V k → ℝ) :
    (∫ z, g (heatProposal h x z) ∂heatIncrement k) =
      ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹ * ∫ y, heatGaussian h x y * g y := by
  let F := fun y => heatGaussian h x y * g y
  let c := ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹
  have hp : 0 < √h := Real.sqrt_pos.mpr hh
  have hG (z : V k) : heatIncrementWeight z • g (heatProposal h x z) =
      (c * (√h) ^ d k) * F (x + √h • z) := by
    have he := heatGaussian_dilation hh x (z + x)
    rw [add_sub_cancel_right, add_comm (√h • z)] at he
    have he' : heatGaussian 1 x (z + x) = heatGaussian 1 0 z := by
      simp only [heatGaussian, add_sub_cancel_right, sub_zero]
    rw [he'] at he
    simp only [heatIncrementWeight, smul_eq_mul, ← he, heatProposal, F, c]
    ring
  rw [heatIncrement_integral]
  simp_rw [hG]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun z => F (x + z)) (√h),
    integral_add_left_eq_self, finrank_V, smul_eq_mul, abs_of_pos (by positivity : 0 < ((√h) ^ d k)⁻¹)]
  change c * (√h) ^ d k * (((√h) ^ d k)⁻¹ * _) = c * _
  rw [← mul_assoc, mul_inv_cancel_right₀ (by positivity : (√h) ^ d k ≠ 0)]

private theorem heatInside_formula (a : ℝ) {h : ℝ} (hh : 0 < h) (x : V k) (g : V k → ℝ) :
    heatInside a h x g =
      ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹ * ∫ y in relativeBody k a, heatGaussian h x y * g y := by
  rw [heatInside, heatIncrement_translate x hh, ← integral_indicator
    (compact_relativeBody k a).measurableSet]
  simp_rw [Set.indicator_mul_right]

private theorem heatInside_le (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {h : ℝ} (hh : 0 < h) {x : V k} (hx : x ∈ relativeBody k a)
    {g : V k → ℝ} (hg : Continuous g) (hn : ∀ y ∈ relativeBody k a, 0 ≤ g y) :
    heatInside a h x g ≤ ∫ y, g y ∂P h.toNNReal x := by
  have hi : MemLp g 2 (relativeUniform k a) := continuous_memLp_relativeUniform hk ha hg
  have hf := (neumannDensity_memLp hk ha hh x).integrable_mul hi
  let V₀ := (volume (relativeBody k a)).toReal
  let A := (4 * Real.pi) ^ ((d k : ℝ) / 2)
  have hv : 0 < V₀ :=
    ENNReal.toReal_pos (relative_volume_pos hk ha).ne' (relative_volume_lt_top k a).ne
  have he : heatInside a h x g =
      ∫ y, (V₀ / A * heatGaussian h x y) * g y ∂relativeUniform k a := by
    rw [heatInside_formula a hh, relativeUniform, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv]
    simp_rw [mul_assoc (V₀ / A)]
    rw [integral_const_mul]
    change A⁻¹ * _ = V₀⁻¹ * (V₀ / A * _)
    rw [← mul_assoc, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
  rw [he, hP.integral_eq_density hk ha hh hx]
  have hi' := (continuous_memLp_relativeUniform hk ha (continuous_const.mul
    (heatGaussian_continuous h x) (f := fun _ => V₀ / A))).integrable_mul hi
  apply integral_mono_ae hi' hf
  filter_upwards [ae_relativeBody] with y hy
  exact mul_le_mul_of_nonneg_right (neumannDensity_gaussian_lower hk ha hh hx hy) (hn y hy)

private def heatExitTerm (a h : ℝ) (x : V k) : V k → ℝ :=
  ((heatProposal h x) ⁻¹' (relativeBody k a)ᶜ).indicator (fun z => ‖z‖ ^ 2)

private def heatExit (a h : ℝ) (x : V k) : ℝ :=
  ∫ z, heatExitTerm a h x z ∂heatIncrement k

private theorem heatExitTerm_integrable (a h : ℝ) (x : V k) :
    Integrable (heatExitTerm a h x) (heatIncrement k) := by
  have hp : Continuous (heatProposal h x) := by unfold heatProposal; fun_prop
  exact (heatIncrement_sq_integrable k).indicator
    ((compact_relativeBody k a).measurableSet.compl.preimage hp.measurable)

private theorem heatExitTerm_bound (a h : ℝ) (x z : V k) :
    ‖heatExitTerm a h x z‖ ≤ ‖z‖ ^ 2 := by
  unfold heatExitTerm
  by_cases hz : z ∈ (heatProposal h x) ⁻¹' (relativeBody k a)ᶜ
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact sq_nonneg _

private theorem heatExit_bound (a h : ℝ) (x : V k) : ‖heatExit a h x‖ ≤ 2 * (d k : ℝ) := by
  rw [← heatIncrement_second]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (heatExitTerm_integrable a h x).norm
      (heatIncrement_sq_integrable k) (heatExitTerm_bound a h x))

private theorem heatProposal_norm (x z : V k) {h : ℝ} (hh : 0 ≤ h) :
    ‖heatProposal h x z - x‖ ^ 2 = h * ‖z‖ ^ 2 := by
  rw [heatProposal, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hh]

private theorem heatExit_balance (a : ℝ) {h : ℝ} (hh : 0 < h) (x : V k) :
    heatInside a h x (fun y => ‖y - x‖ ^ 2) + h * heatExit a h x = h * (2 * (d k : ℝ)) := by
  rw [heatInside, heatExit, ← integral_const_mul, ← heatIncrement_second, ← integral_const_mul,
    ← integral_add (heatInside_integrable a h x (g := fun y => ‖y - x‖ ^ 2) (by fun_prop))
      ((heatExitTerm_integrable a h x).const_mul h)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  by_cases hz : heatProposal h x z ∈ relativeBody k a
  · have hn : z ∉ (heatProposal h x) ⁻¹' (relativeBody k a)ᶜ := fun hy => hy hz
    simp only [heatExitTerm, Set.indicator_of_mem hz, Set.indicator_of_notMem hn,
      mul_zero, add_zero, heatProposal_norm x z hh.le]
  · have hn : z ∈ (heatProposal h x) ⁻¹' (relativeBody k a)ᶜ := hz
    simp only [heatExitTerm, Set.indicator_of_notMem hz, Set.indicator_of_mem hn, zero_add]

private theorem heatExit_continuous (a : ℝ) {h : ℝ} (hh : 0 < h) :
    Continuous (heatExit (k := k) a h) := by
  let F := fun (x y : V k) => heatGaussian h x y * ‖y - x‖ ^ 2
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F heatGaussian
    fun_prop
  have hi := continuous_parametric_integral_of_continuous
    (μ := volume) hc (compact_relativeBody k a)
  have he : heatExit (k := k) a h = fun x =>
      (h * (2 * (d k : ℝ)) - ((4 * Real.pi) ^ ((d k : ℝ) / 2))⁻¹ *
        ∫ y in relativeBody k a, F x y) / h := by
    funext x
    have hb := heatExit_balance a hh x
    rw [heatInside_formula a hh] at hb
    rw [eq_div_iff hh.ne']
    unfold F
    linarith
  rw [he]
  exact (continuous_const.sub (continuous_const.mul hi)).div_const _

private theorem heatExit_tendsto {x : V k} (hx : x ∈ interior (relativeBody k a)) :
    Tendsto (fun h => heatExit a h x) (𝓝[>] 0) (𝓝 0) := by
  have ht (z : V k) : Tendsto (fun h => heatProposal h x z) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun h => heatProposal h x z) := by unfold heatProposal; fun_prop
    simpa [heatProposal] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hzero (z : V k) : Tendsto (fun h => heatExitTerm a h x z) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(ht z) (mem_interior_iff_mem_nhds.mp hx)] with h hh
    exact (Set.indicator_of_notMem (s := (heatProposal h x) ⁻¹' (relativeBody k a)ᶜ)
      (a := z) (fun he => he hh) (fun u => ‖u‖ ^ 2)).symm
  simpa only [integral_zero, heatExit] using tendsto_integral_filter_of_dominated_convergence
    (μ := heatIncrement k) (l := 𝓝[>] (0 : ℝ)) (F := fun h => heatExitTerm a h x)
    (f := fun _ => 0) (fun z => ‖z‖ ^ 2)
    (Eventually.of_forall fun h => (heatExitTerm_integrable a h x).aestronglyMeasurable)
    (Eventually.of_forall fun h => ae_of_all _ (heatExitTerm_bound a h x))
    (heatIncrement_sq_integrable k) (ae_of_all _ hzero)

private theorem heatExit_average_tendsto (hk : 0 < k) (ha : 0 < a) :
    Tendsto (fun h => ∫ x, heatExit a h x ∂relativeUniform k a) (𝓝[>] 0) (𝓝 0) := by
  have := relativeUniform_prob hk ha
  have hbd : ∀ᵐ x ∂relativeUniform k a, x ∉ frontier (relativeBody k a) := by
    simpa [ae_iff] using relativeUniform_frontier k a
  have hi : ∀ᵐ x ∂relativeUniform k a, x ∈ interior (relativeBody k a) := by
    filter_upwards [ae_relativeBody, hbd] with x hx hn
    exact by_contra fun h => hn ⟨subset_closure hx, h⟩
  have hm : ∀ᶠ h : ℝ in 𝓝[>] 0, AEStronglyMeasurable (heatExit a h) (relativeUniform k a) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (heatExit_continuous a hh).aestronglyMeasurable
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := relativeUniform k a) (l := 𝓝[>] (0 : ℝ)) (F := heatExit a)
    (f := fun _ => 0) (fun _ => 2 * (d k : ℝ)) hm
    (Eventually.of_forall fun h => ae_of_all _ (heatExit_bound a h)) (integrable_const _)
    (hi.mono fun _ hx => heatExit_tendsto hx)

end HeatIncrement

section HeatProjection

open Reflection Skorokhod
open scoped ProbabilityTheory

/-! We compare the heat transition and one projected free Gaussian increment
using only scalar tests. The free part of the heat transition pairs exactly
with the proposal that stays in the body. -/

private def heatProject (hk : 0 < k) (ha : 0 < a) : V k → V k :=
  project ⟨0, interior_subset (zero_mem_interior_relativeBody hk ha)⟩
    (compact_relativeBody k a).isComplete (convex_relativeBody k a)

private theorem heatProject_mem (hk : 0 < k) (ha : 0 < a) (x : V k) :
    heatProject hk ha x ∈ relativeBody k a :=
  project_mem _ _ _ x

private theorem heatProject_continuous (hk : 0 < k) (ha : 0 < a) :
    Continuous (heatProject hk ha) :=
  (project_lipschitz _ _ _).continuous

private theorem heatProject_eq (hk : 0 < k) (ha : 0 < a) {x : V k}
    (hx : x ∈ relativeBody k a) : heatProject hk ha x = x :=
  project_eq_self _ _ _ hx

private theorem heatProject_le (hk : 0 < k) (ha : 0 < a) {z : V k}
    (hz : z ∈ relativeBody k a) (y : V k) : ‖z - heatProject hk ha y‖ ≤ ‖z - y‖ := by
  have hl : LipschitzWith 1 (heatProject hk ha) := project_lipschitz _ _ _
  simpa only [dist_eq_norm, heatProject_eq hk ha hz, NNReal.coe_one, one_mul]
    using hl.dist_le_mul z y

private theorem heatKernel_ae {P : HeatKernel k} (hP : NeumannSpec k a P) (s : ℝ≥0)
    {x : V k} (hx : x ∈ relativeBody k a) : ∀ᵐ y ∂P s x, y ∈ relativeBody k a :=
  ae_iff.mpr (hP.supported s x hx)

private theorem heatKernel_integrable {P : HeatKernel k} (hP : NeumannSpec k a P) (s : ℝ≥0)
    {x : V k} (hx : x ∈ relativeBody k a) {f : V k → ℝ} (hf : Continuous f) :
    Integrable f (P s x) := by
  have := hP.markov s
  obtain ⟨C, hC⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((heatKernel_ae hP s hx).mono hC)

private def heatMove (hk : 0 < k) (ha : 0 < a) (P : HeatKernel k) (s : ℝ≥0)
    (f : V k → ℝ) (x : V k) : ℝ :=
  ∫ z, f z ∂P s (heatProject hk ha x)

private theorem heatMove_eq (hk : 0 < k) (ha : 0 < a) (P : HeatKernel k) (s : ℝ≥0)
    (f : V k → ℝ) {x : V k} (hx : x ∈ relativeBody k a) :
    heatMove hk ha P s f x = ∫ z, f z ∂P s x := by
  rw [heatMove, heatProject_eq hk ha hx]

private theorem heatMove_continuous (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) (s : ℝ≥0) {f : V k → ℝ} (hf : Continuous f) :
    Continuous (heatMove hk ha P s f) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have he : heatMove hk ha P 0 f = f ∘ heatProject hk ha := by
      funext x
      rw [heatMove, hP.zero _ (heatProject_mem hk ha x), integral_dirac]
      rfl
    rw [he]
    exact hf.comp (heatProject_continuous hk ha)
  · have ht : (0 : ℝ) < s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    have hf' := continuous_memLp_relativeUniform hk ha hf
    have he : heatMove hk ha P s f =
        heatSmoothed hk ha ht (hf'.toLp f) ∘ (heatRetract hk ha ∘ heatProject hk ha) := by
      funext x
      simpa only [heatMove, Function.comp_apply, Real.toNNReal_coe] using
        heat_action_L2 hk ha hP ht (heatProject_mem hk ha x) hf'
    rw [he]
    exact (heatSmoothed hk ha ht (hf'.toLp f)).continuous.comp
      ((continuousOn_heatRetract hk ha).comp_continuous (heatProject_continuous hk ha)
        (heatProject_mem hk ha))

private theorem heatMove_add (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) (s t : ℝ≥0) {f : V k → ℝ} (hf : Continuous f)
    {x : V k} (hx : x ∈ relativeBody k a) :
    heatMove hk ha P (s + t) f x = ∫ y, heatMove hk ha P t f y ∂P s x := by
  rw [heatMove_eq hk ha P _ _ hx, hP.semigroup s t x hx, Kernel.integral_comp]
  · exact integral_congr_ae ((heatKernel_ae hP s hx).mono fun _ hy =>
      (heatMove_eq hk ha P t f hy).symm)
  · rw [← hP.semigroup s t x hx]
    exact heatKernel_integrable hP _ hx hf

private theorem heatMove_integral (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) (s : ℝ≥0) {f : V k → ℝ} (hf : Continuous f) :
    (∫ x, heatMove hk ha P s f x ∂relativeUniform k a) = ∫ x, f x ∂relativeUniform k a := by
  have := relativeUniform_prob hk ha
  have := hP.markov s
  calc
    _ = ∫ x, ∫ y, f y ∂P s x ∂relativeUniform k a :=
      integral_congr_ae (ae_relativeBody.mono fun _ hx => heatMove_eq hk ha P _ _ hx)
    _ = ∫ y, f y ∂(P s ∘ₘ relativeUniform k a) := by
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
      · rfl
      · rw [← Measure.comp_eq_comp_const_apply, hP.stationary hk ha]
        exact (continuous_memLp_relativeUniform hk ha hf).integrable (by norm_num)
    _ = _ := by rw [hP.stationary hk ha]

private def heatStep (hk : 0 < k) (ha : 0 < a) (h : ℝ) (g : V k → ℝ) (y : V k) : ℝ :=
  ∫ u, g (heatProject hk ha (heatProposal h y u)) ∂heatIncrement k

private theorem heatStep_integrable (hk : 0 < k) (ha : 0 < a) (h : ℝ)
    {g : V k → ℝ} (hg : Continuous g) (y : V k) :
    Integrable (fun u => g (heatProject hk ha (heatProposal h y u))) (heatIncrement k) := by
  obtain ⟨C, hC⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hg.continuousOn
  have hp : Continuous (heatProposal h y) := by unfold heatProposal; fun_prop
  exact Integrable.of_bound (hg.comp ((heatProject_continuous hk ha).comp hp)).aestronglyMeasurable
    C (ae_of_all _ fun _ => hC _ (heatProject_mem hk ha _))

private theorem heatStep_continuous (hk : 0 < k) (ha : 0 < a) (h : ℝ)
    {g : V k → ℝ} (hg : Continuous g) : Continuous (heatStep hk ha h g) := by
  obtain ⟨C, hC⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hg.continuousOn
  apply continuous_of_dominated
    (F := fun y u => g (heatProject hk ha (heatProposal h y u))) (bound := fun _ => C)
  · exact fun y => (heatStep_integrable hk ha h hg y).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => hC _ (heatProject_mem hk ha _)
  · exact integrable_const _
  · refine ae_of_all _ fun u => hg.comp ((heatProject_continuous hk ha).comp ?_)
    show Continuous fun y => heatProposal h y u
    unfold heatProposal
    fun_prop

private theorem heatStep_cost (hk : 0 < k) (ha : 0 < a) {F G : V k → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hFG : ∀ z ∈ relativeBody k a, ∀ w ∈ relativeBody k a, F z ≤ G w + L * ‖z - w‖ ^ 2)
    {z : V k} (hz : z ∈ relativeBody k a) (x y δ : V k) :
    F z - L * (‖z - y‖ ^ 2 + ‖z - x‖ ^ 2) + L * ‖z - x + δ‖ ^ 2 ≤
      G (heatProject hk ha (y + δ)) - 2 * L * ⟪x - y, δ⟫_ℝ + 2 * L * ‖δ‖ ^ 2 := by
  have h₁ := hFG z hz _ (heatProject_mem hk ha (y + δ))
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (heatProject_le hk ha hz (y + δ)) 2) hL
  have he : ‖z - (y + δ)‖ ^ 2 + ‖z - x + δ‖ ^ 2 =
      ‖z - y‖ ^ 2 + ‖z - x‖ ^ 2 - 2 * ⟪x - y, δ⟫_ℝ + 2 * ‖δ‖ ^ 2 := by
    rw [← sub_sub, norm_sub_sq_real (z - y), norm_add_sq_real, inner_sub_left, inner_sub_left,
      inner_sub_left]
    ring
  linarith only [h₁, h₂, congrArg (L * ·) he]

private def heatStepMajorant (hk : 0 < k) (ha : 0 < a) (h L : ℝ)
    (G : V k → ℝ) (x y u : V k) : ℝ :=
  G (heatProject hk ha (heatProposal h y u)) -
    (2 * L * √h) * ⟪x - y, u⟫_ℝ + (2 * L * h) * ‖u‖ ^ 2

private theorem heatStepMajorant_bounds (hk : 0 < k) (ha : 0 < a) {F G : V k → ℝ}
    {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hFG : ∀ z ∈ relativeBody k a, ∀ w ∈ relativeBody k a, F z ≤ G w + L * ‖z - w‖ ^ 2)
    {z : V k} (hz : z ∈ relativeBody k a) (x y u : V k) :
    F z - L * (‖z - y‖ ^ 2 + ‖z - x‖ ^ 2) + L * ‖z - x + √h • u‖ ^ 2 ≤
      heatStepMajorant hk ha h L G x y u := by
  have hb := heatStep_cost hk ha hL hFG hz x y (√h • u)
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hh.le] at hb
  unfold heatStepMajorant heatProposal
  linarith only [hb]

private theorem heatStepMajorant_integral (hk : 0 < k) (ha : 0 < a) (h L : ℝ)
    {G : V k → ℝ} (hG : Continuous G) (x y : V k) :
    Integrable (heatStepMajorant hk ha h L G x y) (heatIncrement k) ∧
    (∫ u, heatStepMajorant hk ha h L G x y u ∂heatIncrement k) =
      heatStep hk ha h G y + (2 * L * h) * (2 * (d k : ℝ)) := by
  have h₁ := heatStep_integrable hk ha h hG y
  have h₂ := ((heatIncrement_inner_integrable (x - y)).integrable (by norm_num)).const_mul
    (2 * L * √h)
  have h₃ := (heatIncrement_sq_integrable k).const_mul (2 * L * h)
  refine ⟨(h₁.sub h₂).add h₃, ?_⟩
  unfold heatStepMajorant heatStep
  rw [integral_add (h₁.sub' h₂) h₃, integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
    heatIncrement_inner_mean, heatIncrement_second, mul_zero, sub_zero]

private theorem heatStep_glue (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {h : ℝ} (hh : 0 < h) {x : V k} (hx : x ∈ relativeBody k a)
    {H J : V k → ℝ} (hH : Continuous H) (hJ : Integrable J (heatIncrement k)) (B : ℝ)
    (hsep : ∀ z ∈ relativeBody k a, ∀ u, H z ≤ J u)
    (hmatch : ∀ u, heatProposal h x u ∈ relativeBody k a →
      H (heatProposal h x u) + B * ‖heatProposal h x u - x‖ ^ 2 ≤ J u) :
    (∫ z, H z ∂P h.toNNReal x) + B * heatInside a h x (fun z => ‖z - x‖ ^ 2) ≤
      ∫ u, J u ∂heatIncrement k := by
  have := hP.markov h.toNNReal
  obtain ⟨z, hz, hm⟩ := (compact_relativeBody k a).exists_isMaxOn ⟨x, hx⟩ hH.continuousOn
  let D := fun w => H z - H w
  have hD : Continuous D := continuous_const.sub hH
  have hpos : ∀ w ∈ relativeBody k a, 0 ≤ D w :=
    fun _ hw => sub_nonneg.mpr (isMaxOn_iff.mp hm _ hw)
  have hpart := heatInside_le hk ha hP hh hx hD hpos
  unfold D at hpart
  rw [integral_sub (integrable_const _) (heatKernel_integrable hP _ hx hH),
    integral_const, probReal_univ, one_smul] at hpart
  have hb : B * heatInside a h x (fun w => ‖w - x‖ ^ 2) - heatInside a h x D ≤
      (∫ u, J u ∂heatIncrement k) - H z := by
    have hq := heatInside_integrable a h x (g := fun w => ‖w - x‖ ^ 2) (by fun_prop)
    have hi := heatInside_integrable a h x hD
    have hc : (∫ _ : V k, H z ∂heatIncrement k) = H z := by simp
    rw [heatInside, heatInside, ← integral_const_mul, ← hc, ← integral_sub (hq.const_mul B) hi,
      ← integral_sub hJ (integrable_const _)]
    refine integral_mono ((hq.const_mul B).sub hi) (hJ.sub (integrable_const _)) fun u => ?_
    change B * (relativeBody k a).indicator (fun w => ‖w - x‖ ^ 2) (heatProposal h x u) -
      (relativeBody k a).indicator D (heatProposal h x u) ≤ J u - H z
    by_cases hu : heatProposal h x u ∈ relativeBody k a
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      unfold D
      linarith only [hmatch u hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero, sub_zero]
      exact sub_nonneg.mpr (hsep z hz u)
  unfold D at hb
  linarith only [hpart, hb]

private theorem heatStep_compare (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    {x y : V k} (hx : x ∈ relativeBody k a) (hy : y ∈ relativeBody k a)
    {F G : V k → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ z ∈ relativeBody k a, ∀ w ∈ relativeBody k a, F z ≤ G w + L * ‖z - w‖ ^ 2) :
    (∫ z, F z ∂P h.toNNReal x) ≤ heatStep hk ha h G y + L * ‖x - y‖ ^ 2 +
      4 * L * h * heatExit a h x := by
  let H := fun z => F z - L * (‖z - y‖ ^ 2 + ‖z - x‖ ^ 2)
  let J := heatStepMajorant hk ha h L G x y
  have hH : Continuous H := by unfold H; fun_prop
  obtain ⟨hi, he⟩ := heatStepMajorant_integral hk ha h L hG x y
  have hs (z) (hz : z ∈ relativeBody k a) (u) : H z ≤ J u :=
    (le_add_of_nonneg_right (mul_nonneg hL (sq_nonneg _))).trans
      (heatStepMajorant_bounds hk ha hh hL hFG hz x y u)
  have hm (u) (hu : heatProposal h x u ∈ relativeBody k a) :
      H (heatProposal h x u) + 4 * L * ‖heatProposal h x u - x‖ ^ 2 ≤ J u := by
    have hn : ‖heatProposal h x u - x + √h • u‖ ^ 2 =
        4 * ‖heatProposal h x u - x‖ ^ 2 := by
      rw [heatProposal, add_sub_cancel_left, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [mul_comm 4 L, mul_assoc, ← hn]
    exact heatStepMajorant_bounds hk ha hh hL hFG hu x y u
  have hc := heatStep_glue hk ha hP hh hx hH hi (4 * L) hs hm
  have hq (z : V k) : Integrable (fun w => ‖w - z‖ ^ 2) (P h.toNNReal x) :=
    heatKernel_integrable hP _ hx (by fun_prop)
  have hqs : Integrable (fun w => ‖w - y‖ ^ 2 + ‖w - x‖ ^ 2) (P h.toNNReal x) :=
    (hq y).add (hq x)
  unfold H at hc
  rw [he, integral_sub (heatKernel_integrable hP _ hx hF) (hqs.const_mul L),
    integral_const_mul, integral_add (hq y) (hq x)] at hc
  have hx' := hP.dist_sq_le hk ha h.toNNReal hx hx
  have hy' := hP.dist_sq_le hk ha h.toNNReal hx hy
  rw [Real.coe_toNNReal h hh.le, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hx'
  rw [Real.coe_toNNReal h hh.le] at hy'
  linarith only [hc, mul_le_mul_of_nonneg_left hx' hL, mul_le_mul_of_nonneg_left hy' hL,
    congrArg (L * ·) (heatExit_balance a hh x)]

private theorem heatStep_compare_abs (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    {x y : V k} (hx : x ∈ relativeBody k a) (hy : y ∈ relativeBody k a)
    {F G D : V k → ℝ} (hF : Continuous F) (hG : Continuous G) (hD : Continuous D)
    (hb : ∀ z ∈ relativeBody k a, ∀ w ∈ relativeBody k a, |F z - G w| ≤ D z + L * ‖z - w‖ ^ 2) :
    |(∫ z, F z ∂P h.toNNReal x) - heatStep hk ha h G y| ≤
      heatMove hk ha P h.toNNReal D x + 4 * L * h * heatExit a h x + L * ‖x - y‖ ^ 2 := by
  have hi := heatKernel_integrable hP h.toNNReal hx hD
  have h₁ := heatStep_compare hk ha hP hh hL hx hy
    (F := fun z => F z - D z) (hF.sub hD) hG (by
      intro z hz w hw
      linarith only [(abs_le.mp (hb z hz w hw)).2])
  have h₂ := heatStep_compare hk ha hP hh hL hx hy
    (F := fun z => -F z - D z) (G := fun w => -G w) (hF.neg.sub hD) hG.neg (by
      intro z hz w hw
      linarith only [(abs_le.mp (hb z hz w hw)).1])
  rw [integral_sub (heatKernel_integrable hP _ hx hF) hi] at h₁
  rw [integral_sub (heatKernel_integrable hP _ hx (f := fun z => -F z) hF.neg) hi,
    integral_neg, heatStep, integral_neg] at h₂
  rw [heatMove_eq hk ha _ _ _ hx]
  unfold heatStep at h₁ ⊢
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem heatStep_iterate_continuous (hk : 0 < k) (ha : 0 < a) (h : ℝ)
    {g : V k → ℝ} (hg : Continuous g) (n : ℕ) : Continuous ((heatStep hk ha h)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact heatStep_continuous hk ha h ih

private theorem heatStep_iterate_bound (hk : 0 < k) (ha : 0 < a) (h : ℝ)
    {g : V k → ℝ} {C : ℝ} (hg : ∀ z ∈ relativeBody k a, ‖g z‖ ≤ C) (n : ℕ) :
    ∀ z ∈ relativeBody k a, ‖(heatStep hk ha h)^[n] g z‖ ≤ C := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro z _
    rw [heatStep]
    simpa only [probReal_univ, mul_one, one_mul] using
      norm_integral_le_of_norm_le_const (μ := heatIncrement k)
        (f := fun u => (heatStep hk ha h)^[n] g (heatProject hk ha (heatProposal h z u)))
        (ae_of_all _ fun _ => ih _ (heatProject_mem hk ha _))

private theorem heatStep_iterate_compare (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {h L ε : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    {g : V k → ℝ} (hg : Continuous g)
    (hmod : ∀ z ∈ relativeBody k a, ∀ w ∈ relativeBody k a, |g z - g w| ≤ ε + L * ‖z - w‖ ^ 2)
    (n : ℕ) : ∃ D : V k → ℝ, Continuous D ∧
      (∫ x, D x ∂relativeUniform k a) =
        ε + n * (4 * L * h) * ∫ x, heatExit a h x ∂relativeUniform k a ∧
      ∀ x ∈ relativeBody k a, ∀ y ∈ relativeBody k a,
        |heatMove hk ha P (n • h.toNNReal) g x - (heatStep hk ha h)^[n] g y| ≤
          D x + L * ‖x - y‖ ^ 2 := by
  have := relativeUniform_prob hk ha
  induction n with
  | zero =>
    refine ⟨fun _ => ε, continuous_const, by simp, fun x hx y hy => ?_⟩
    simpa only [zero_smul, heatMove_eq hk ha _ _ _ hx, hP.zero _ hx, integral_dirac,
      Function.iterate_zero_apply] using hmod x hx y hy
  | succ n ih =>
    obtain ⟨D, hD, he, hb⟩ := ih
    have h₁ := heatMove_continuous hk ha hP h.toNNReal hD
    have h₂ := heatExit_continuous (k := k) a hh
    refine ⟨fun x => heatMove hk ha P h.toNNReal D x + 4 * L * h * heatExit a h x,
      h₁.add (continuous_const.mul h₂), ?_, fun x hx y hy => ?_⟩
    · have hi {f : V k → ℝ} (hf : Continuous f) : Integrable f (relativeUniform k a) :=
        (continuous_memLp_relativeUniform hk ha hf).integrable (by norm_num)
      rw [integral_add (hi h₁) ((hi h₂).const_mul _), integral_const_mul,
        heatMove_integral hk ha hP _ hD, he, Nat.cast_succ]
      ring
    · rw [succ_nsmul, add_comm, heatMove_add hk ha hP _ _ hg hx, Function.iterate_succ_apply']
      exact heatStep_compare_abs hk ha hP hh hL hx hy (heatMove_continuous hk ha hP _ hg)
        (heatStep_iterate_continuous hk ha h hg n) hD hb

private def heatMesh (t : ℝ≥0) (n : ℕ) : ℝ≥0 := t / ((n : ℝ≥0) + 1)

private theorem heatMesh_pos {t : ℝ≥0} (ht : 0 < t) (n : ℕ) : 0 < (heatMesh t n : ℝ) := by
  apply NNReal.coe_pos.mpr
  unfold heatMesh
  positivity

private theorem heatMesh_total (t : ℝ≥0) (n : ℕ) : (n + 1) • heatMesh t n = t := by
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, heatMesh, mul_div_cancel₀ _ (by positivity)]

private theorem heatMesh_tendsto (t : ℝ≥0) :
    Tendsto (fun n => (heatMesh t n : ℝ)) atTop (𝓝 0) := by
  simpa [heatMesh, div_eq_mul_inv] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)

private def heatApprox (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0) (n : ℕ) (g : V k → ℝ) : V k → ℝ :=
  (heatStep hk ha (heatMesh t n))^[n + 1] g

private theorem heatApprox_continuous (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0) (n : ℕ)
    {g : V k → ℝ} (hg : Continuous g) : Continuous (heatApprox hk ha t n g) :=
  heatStep_iterate_continuous hk ha _ hg _

private theorem heatApprox_bound (hk : 0 < k) (ha : 0 < a) (t : ℝ≥0) (n : ℕ) (g : Test k)
    {x : V k} (hx : x ∈ relativeBody k a) : ‖heatApprox hk ha t n g x‖ ≤ ‖g‖ :=
  heatStep_iterate_bound hk ha _ (fun z _ => g.norm_coe_le_norm z) _ x hx

private theorem heatApprox_L1 (hk : 0 < k) (ha : 0 < a) {P : HeatKernel k}
    (hP : NeumannSpec k a P) {t : ℝ≥0} (ht : 0 < t) {g : V k → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ x, |heatMove hk ha P t g x - heatApprox hk ha t n g x|
      ∂relativeUniform k a) atTop (𝓝 0) := by
  have := relativeUniform_prob hk ha
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (integral_nonneg fun x => abs_nonneg _), fun b hb => ?_⟩
  obtain ⟨L, hL, hmod⟩ := heat_modulus (hg.continuousOn (s := relativeBody k a)) (half_pos hb)
  have hm : Tendsto (fun n => (heatMesh t n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨heatMesh_tendsto t, Eventually.of_forall (heatMesh_pos ht)⟩
  have he := ((heatExit_average_tendsto hk ha).comp hm).const_mul (4 * L * (t : ℝ))
  filter_upwards [he.eventually (gt_mem_nhds (by rw [mul_zero]; exact half_pos hb))] with n hn
  obtain ⟨D, hD, hi, hc⟩ := heatStep_iterate_compare hk ha hP (heatMesh_pos ht n) hL hg
    (fun z hz w hw => hmod w hw z hz) (n + 1)
  rw [Real.toNNReal_coe, heatMesh_total] at hc
  have hs : ((n + 1 : ℕ) : ℝ) * (heatMesh t n : ℝ) = t := by
    rw [← nsmul_eq_mul, ← NNReal.coe_nsmul, heatMesh_total]
  have hd : (∫ x, D x ∂relativeUniform k a) < b := by
    rw [hi, show ((n + 1 : ℕ) : ℝ) * (4 * L * (heatMesh t n : ℝ)) =
      4 * L * (t : ℝ) by rw [← hs]; ring]
    exact (add_lt_add_right hn (b / 2)).trans_eq (add_halves b)
  refine lt_of_le_of_lt (integral_mono_ae ?_ ?_ ?_) hd
  · exact (continuous_memLp_relativeUniform hk ha
      ((heatMove_continuous hk ha hP t hg).sub (heatApprox_continuous hk ha t n hg)).abs).integrable
      (by norm_num)
  · exact (continuous_memLp_relativeUniform hk ha hD).integrable (by norm_num)
  · filter_upwards [ae_relativeBody] with x hx
    simpa only [heatApprox, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] using hc x hx x hx

end HeatProjection

section HeatPath

open Reflection Skorokhod
open scoped ProbabilityTheory

/-! On every individual continuous driving path the projected Gaussian
scheme converges to any normal solution. This uses the support of each
increasing cell push, and requires no moment bound on its total mass. -/

private def heatGrid (hk : 0 < k) (ha : 0 < a) (s h : ℝ≥0) (x : V k)
    (w : Driver k) : ℕ → V k
  | 0 => x
  | j + 1 => heatProject hk ha (heatGrid hk ha s h x w j +
      (heatNoise (s + j • h + h) w - heatNoise (s + j • h) w))

private theorem heatGrid_mem (hk : 0 < k) (ha : 0 < a) (s h : ℝ≥0)
    {x : V k} (hx : x ∈ relativeBody k a) (w : Driver k) (j : ℕ) :
    heatGrid hk ha s h x w j ∈ relativeBody k a := by
  cases j with
  | zero => exact hx
  | succ j => exact heatProject_mem hk ha _

private theorem heatPush_bound {w : Driver k} {Y : Reflection.Path k} {M : ℝ≥0 → E k}
    (hY : Regulates a w Y M) {s t : ℝ≥0} (hst : s ≤ t) {η : ℝ}
    (hosc : ∀ u ∈ Ioc s t, ‖Y t - Y u‖ ≤ η)
    {z : V k} (hz : z ∈ relativeBody k a) :
    ⟪Y t - z, (V k).orthogonalProjectionOnto (M t - M s)⟫_ℝ ≤
      η * ∑ p, (M t p - M s p) := by
  have hp (p : Cell k) :
      ((Y t).val p - z.val p) * (M t p - M s p) ≤ η * (M t p - M s p) := by
    by_cases he : M t p = M s p
    · rw [he, sub_self, mul_zero, mul_zero]
    have hex : ∃ u ∈ Ioc s t, translate a (Y u) p = 0 := by
      by_contra! hn
      exact he (hY.flat p s t hst hn)
    obtain ⟨u, hu, heq⟩ := hex
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hY.mono p hst))
    have hq : |(Y t).val p - (Y u).val p| ≤ η := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ((Y t).val - (Y u).val) p).trans (hosc u hu)
    change a / (k : ℝ) + (Y u).val p = 0 at heq
    linarith only [(abs_le.mp hq).2, heq, (mem_relativeBody z).mp hz p]
  change ⟪(Y t - z).val, «Π» k (M t - M s)⟫_ℝ ≤ _
  rw [← proj_symmetric, show «Π» k (Y t - z).val = (Y t - z).val from
    Submodule.starProjection_eq_self_iff.mpr (Y t - z).property, Finset.mul_sum]
  simpa [PiLp.inner_apply, mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (f := fun p => ((Y t).val p - z.val p) * (M t p - M s p))
    (g := fun p => η * (M t p - M s p)) fun p _ => hp p

private theorem heatGrid_energy (hk : 0 < k) (ha : 0 < a)
    {w : Driver k} {Y : Reflection.Path k} {M : ℝ≥0 → E k}
    (hY : Regulates a w Y M) {s t : ℝ≥0} (hst : s ≤ t) {η : ℝ}
    (hosc : ∀ u ∈ Ioc s t, ‖Y t - Y u‖ ≤ η) (x : V k) :
    ‖Y t - heatProject hk ha (x + (heatNoise t w - heatNoise s w))‖ ^ 2 ≤
      ‖Y s - x‖ ^ 2 + 2 * η * ∑ p, (M t p - M s p) := by
  let δ := heatNoise t w - heatNoise s w
  let z := heatProject hk ha (x + δ)
  let B := (V k).orthogonalProjectionOnto (M t - M s)
  have hinc : Y t - Y s = δ + B := by
    apply Subtype.ext
    change (Y t).val - (Y s).val =
      («Π» k (w t) - «Π» k (w s)) + «Π» k (M t - M s)
    rw [hY.inc, map_sub]
  have hpr : Inward (relativeBody k a) z (z - (x + δ)) := project_inward _ _ _ _
  have hsign := hpr (Y t) (hY.inside t)
  have hb : ⟪Y t - z, B⟫_ℝ ≤ η * ∑ p, (M t p - M s p) :=
    heatPush_bound hY hst hosc (heatProject_mem hk ha _)
  have he : (Y t - z) - (Y s - x) = B - (z - (x + δ)) := by
    rw [sub_sub_sub_comm, hinc]
    abel
  have hd : ⟪Y t - z, (Y t - z) - (Y s - x)⟫_ℝ ≤ η * ∑ p, (M t p - M s p) := by
    rw [he, inner_sub_right]
    exact (sub_le_self _ hsign).trans hb
  have hn := sq_nonneg ‖(Y t - z) - (Y s - x)‖
  rw [norm_sub_sq_real] at hn
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hd
  change ‖Y t - z‖ ^ 2 ≤ _
  linarith only [hn, hd]

private theorem heatGrid_error (hk : 0 < k) (ha : 0 < a) {w : Driver k}
    {Y : Reflection.Path k} {M : ℝ≥0 → E k} (hY : Regulates a w Y M)
    (s h : ℝ≥0) (n : ℕ) {η : ℝ}
    (hosc : ∀ j < n, ∀ u ∈ Ioc (s + j • h) (s + j • h + h),
      ‖Y (s + j • h + h) - Y u‖ ≤ η) :
    ‖Y (s + n • h) - heatGrid hk ha s h (Y s) w n‖ ^ 2 ≤
      2 * η * ∑ p, (M (s + n • h) p - M s p) := by
  induction n with
  | zero => simp [heatGrid]
  | succ n ih =>
    have h₁ := ih fun j hj => hosc j (Nat.lt_succ_of_lt hj)
    have h₂ := heatGrid_energy hk ha hY (le_self_add : s + n • h ≤ s + n • h + h)
      (hosc n (Nat.lt_succ_self n)) (heatGrid hk ha s h (Y s) w n)
    rw [heatGrid, succ_nsmul, ← add_assoc]
    simp only [Finset.sum_sub_distrib] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

private theorem heatGrid_tendsto (hk : 0 < k) (ha : 0 < a) {w : Driver k}
    {Y : Reflection.Path k} {M : ℝ≥0 → E k} (hY : Regulates a w Y M) (s t : ℝ≥0) :
    Tendsto (fun n => heatGrid hk ha s (heatMesh t n) (Y s) w (n + 1))
      atTop (𝓝 (Y (s + t))) := by
  let A := ∑ p, (M (s + t) p - M s p)
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ => sub_nonneg.mpr (hY.mono p le_self_add)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε ^ 2 / (2 * (A + 1))
  have hη : 0 < η := by unfold η; positivity
  have hb : 2 * η * A < ε ^ 2 := by
    unfold η
    field_simp
    linarith
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (Y.continuous.continuousOn
      (s := Icc s (s + t)))) η hη
  filter_upwards [(heatMesh_tendsto t).eventually (gt_mem_nhds hδ)] with n hn
  let h := heatMesh t n
  have he : (n + 1) • h = t := heatMesh_total t n
  have hosc (j : ℕ) (hj : j < n + 1) (u : ℝ≥0) (hu : u ∈ Ioc (s + j • h) (s + j • h + h)) :
      ‖Y (s + j • h + h) - Y u‖ ≤ η := by
    have ht : s + j • h + h ≤ s + t := by
      rw [add_assoc, ← succ_nsmul]
      exact add_le_add_right ((nsmul_le_nsmul_left (bot_le : 0 ≤ h) hj).trans_eq he) _
    have hs : s ≤ u := le_self_add.trans hu.1.le
    have hd : dist (s + j • h + h) u < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.2)),
        NNReal.coe_add]
      have hl := NNReal.coe_le_coe.mpr hu.1.le
      exact lt_of_le_of_lt (by linarith only [hl] : _ ≤ (h : ℝ)) hn
    rw [← dist_eq_norm]
    exact (huc _ ⟨hs.trans hu.2, ht⟩ _ ⟨hs, hu.2.trans ht⟩ hd).le
  have hi := heatGrid_error hk ha hY s h (n + 1) hosc
  rw [he] at hi
  rw [dist_comm, dist_eq_norm]
  change ‖Y (s + t) - heatGrid hk ha s h (Y s) w (n + 1)‖ < ε
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hi.trans_lt hb)

end HeatPath

section HeatIndependence

open Reflection
open scoped ProbabilityTheory

private theorem heatPair_indep {ι A B Ω : Type*} [Fintype ι] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ι → Ω → A} {Y : ι → Ω → B}
    (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => (X i ω, Y i ω)) ρ) (hi : ∀ i, IndepFun (X i) (Y i) ρ) :
    IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) ρ := by
  have hX : iIndepFun X ρ := h.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hY : iIndepFun Y ρ := h.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hp := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((mX i).prodMk (mY i)).aemeasurable)).mp h
  have he (i) := (hi i).map_prod_eq_prod_map_map (mX i).aemeasurable (mY i).aemeasurable
  simp_rw [he] at hp
  rw [indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_eval mX).aemeasurable
    (Measurable.of_eval mY).aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mX i).aemeasurable)).mp hX,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mY i).aemeasurable)).mp hY]
  have hmap := measurePreserving_arrowProdEquivProdArrow A B ι
    (fun i => ρ.map (X i)) (fun i => ρ.map (Y i))
  have heq := hmap.map_eq
  rw [← hp, Measure.map_map hmap.measurable
    (Measurable.of_eval fun i => (mX i).prodMk (mY i))] at heq
  exact heq

private def heatStop (s : ℝ≥0) (w : Driver k) : Driver k :=
  ⟨fun r => w (min r s), w.continuous.comp (continuous_id.min continuous_const)⟩

private theorem heatStop_measurable (s : ℝ≥0) : Measurable (heatStop (k := k) s) :=
  ContinuousMap.measurable_iff_eval.mpr fun r => (continuous_eval_const (min r s)).measurable

private theorem heatStop_eq (w : Driver k) {r s : ℝ≥0} (hr : r ≤ s) :
    EqOn (heatStop s w) w (Icc 0 r) := by
  intro t ht
  exact congrArg w (min_eq_left (ht.2.trans hr))

private theorem heatStop_indep {μ : Measure (Driver k)} [IsProbabilityMeasure μ]
    (h : RawBM μ (fun t w => w t)) (s b : ℝ≥0) :
    IndepFun (heatStop s) (fun w => heatNoise (s + b) w - heatNoise s w) μ := by
  let X := fun (i : Cell k) (w : Driver k) (r : ℝ≥0) => w (min r s) i
  let Z := fun (i : Cell k) (w : Driver k) => w (s + b) i - w s i
  have mX (i) : Measurable (X i) := Measurable.of_eval fun r =>
    (show Continuous (fun w : Driver k => w (min r s) i) by fun_prop).measurable
  have mZ (i) : Measurable (Z i) := by unfold Z; fun_prop
  have hp : iIndepFun (fun i w => (X i w, Z i w)) μ :=
    h.indep.comp (fun _ f => ((fun r => f (min r s)), f (s + b) - f s)) (by intro i; fun_prop)
  have hc (i) : IndepFun (X i) (Z i) μ := by
    let τ : ℝ≥0 → Iic (s * 2) := fun r =>
      ⟨min r s * 2, mul_le_mul_of_nonneg_right (min_le_right r s) (show (0 : ℝ≥0) ≤ 2 from bot_le)⟩
    have hle : s * 2 ≤ (s + b) * 2 :=
      mul_le_mul_of_nonneg_right le_self_add (by positivity)
    have he := ((h.standard i).toIsPreBrownianReal.indepFun_shift (s * 2)).symm.comp
      (φ := fun f r => f (τ r)) (ψ := fun f => f ((s + b) * 2 - s * 2))
      (Measurable.of_eval fun r => measurable_pi_apply (τ r))
      (show Measurable (fun f : ℝ≥0 → ℝ => f ((s + b) * 2 - s * 2)) from
        measurable_pi_apply _)
    simpa [τ, X, Z, add_tsub_cancel_of_le hle, Function.comp_def] using he
  let F := fun f : Cell k → ℝ => (V k).orthogonalProjectionOnto (WithLp.toLp 2 f)
  have mF : Measurable F := by unfold F; fun_prop
  let U := fun w i => X i w
  let V' := fun w : Driver k => heatNoise (s + b) w - heatNoise s w
  have hi : IndepFun U V' μ := by
    unfold V' heatNoise
    simp_rw [← map_sub]
    exact (heatPair_indep mX mZ hp hc).comp measurable_id mF
  let m := MeasurableSpace.comap U inferInstance
  have mU : Measurable[m] U := Measurable.of_comap_le le_rfl
  have hm : @Measurable (Driver k) (Driver k) m ContinuousMap.measurableSpace (heatStop s) := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    have me : Measurable (fun f : Cell k → ℝ≥0 → ℝ => WithLp.toLp 2 (fun i => f i t)) :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
        (measurable_pi_apply t).comp (measurable_pi_apply i))
    exact me.comp mU
  exact indep_of_indep_of_le_left (m₁ := m) (m₂ := MeasurableSpace.comap V' inferInstance)
    hi hm.comap_le

private def heatPast {α : Type*} (s : ℝ≥0) (X : Driver k → α) : Prop :=
  ∀ w w' : Driver k, EqOn w w' (Icc 0 s) → X w = X w'

private theorem heatPast_mono {α : Type*} {s t : ℝ≥0} {X : Driver k → α}
    (hX : heatPast s X) (hle : s ≤ t) : heatPast t X :=
  fun w w' he => hX w w' (he.mono (Icc_subset_Icc_right hle))

private theorem heatGrid_past (hk : 0 < k) (ha : 0 < a) {s : ℝ≥0} (b : ℝ≥0)
    {X : Driver k → V k} (hX : heatPast s X) (n : ℕ) :
    heatPast (s + n • b) (fun w => heatGrid hk ha s b (X w) w n) := by
  induction n with
  | zero => simpa [heatGrid] using hX
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    intro w w' he
    have h₁ := heatPast_mono ih (le_self_add : s + n • b ≤ s + n • b + b) w w' he
    have h₂ : heatNoise (s + n • b + b) w = heatNoise (s + n • b + b) w' :=
      congrArg (V k).orthogonalProjectionOnto (he ⟨bot_le, le_rfl⟩)
    have h₃ : heatNoise (s + n • b) w = heatNoise (s + n • b) w' :=
      congrArg (V k).orthogonalProjectionOnto (he ⟨bot_le, le_self_add⟩)
    simp only [heatGrid, h₁, h₂, h₃]

private theorem heatGrid_measurable (hk : 0 < k) (ha : 0 < a) (s b : ℝ≥0)
    {X : Driver k → V k} (hX : Measurable X) (n : ℕ) :
    Measurable (fun w => heatGrid hk ha s b (X w) w n) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    exact (heatProject_continuous hk ha).measurable.comp
      (ih.add ((measurable_heatNoise _).sub (measurable_heatNoise _)))

private theorem heatStep_integral (hk : 0 < k) (ha : 0 < a)
    {μ : Measure (Driver k)} [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    {s : ℝ≥0} (b : ℝ≥0) {X : Driver k → V k} {W : Driver k → ℝ} {C : ℝ}
    (mX : Measurable X) (mW : Measurable W) (hX : heatPast s X) (hW : heatPast s W)
    (hC : ∀ w, ‖W w‖ ≤ C) {g : V k → ℝ} (hg : Continuous g) :
    (∫ w, W w * g (heatProject hk ha (X w + (heatNoise (s + b) w - heatNoise s w))) ∂μ) =
      ∫ w, W w * heatStep hk ha b g (X w) ∂μ := by
  let ν := (heatIncrement k).map (fun z => √(b : ℝ) • z)
  let σ := μ.map (heatStop s)
  have hz := heatNoise_law h s b
  have hs : HasLaw (heatStop s) σ μ := ⟨(heatStop_measurable _).aemeasurable, rfl⟩
  have : IsProbabilityMeasure ν := by
    unfold ν
    rw [← hz.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  let G := fun p : Driver k × V k => W p.1 * g (heatProject hk ha (X p.1 + p.2))
  have mG : Measurable G := (mW.comp measurable_fst).mul
    (hg.measurable.comp ((heatProject_continuous hk ha).measurable.comp
      ((mX.comp measurable_fst).add measurable_snd)))
  obtain ⟨D, hD⟩ := (compact_relativeBody k a).exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable G (σ.prod ν) := by
    refine Integrable.of_bound mG.aestronglyMeasurable (C * D) (ae_of_all _ fun p => ?_)
    unfold G
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _ (heatProject_mem hk ha _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC p.1))
  have hw (w : Driver k) := hW (heatStop s w) w (heatStop_eq w le_rfl)
  have hx (w : Driver k) := hX (heatStop s w) w (heatStop_eq w le_rfl)
  calc
    _ = ∫ p, G p ∂σ.prod ν := by
      have he := ((heatStop_indep h s b).hasLaw_prod hs hz).integral_comp mG.aestronglyMeasurable
      simpa only [Function.comp_apply, G, hw, hx, σ, ν] using he
    _ = ∫ w, W w * heatStep hk ha b g (X w) ∂σ := by
      rw [integral_prod G hi]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      have hm : Measurable (fun z : V k => √(b : ℝ) • z) := by fun_prop
      have me : Measurable (fun z => G (w, z)) :=
        mG.comp (measurable_const.prodMk measurable_id)
      dsimp only [ν]
      rw [integral_map hm.aemeasurable me.aestronglyMeasurable]
      exact integral_const_mul (W w) (fun u => g (heatProject hk ha (heatProposal b (X w) u)))
    _ = _ := by
      have hm : Measurable (fun w => W w * heatStep hk ha b g (X w)) :=
        mW.mul ((heatStep_continuous hk ha b hg).measurable.comp mX)
      unfold σ
      rw [integral_map hs.aemeasurable hm.aestronglyMeasurable]
      simp only [hw, hx]

private theorem heatGrid_integral (hk : 0 < k) (ha : 0 < a)
    {μ : Measure (Driver k)} [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    {s : ℝ≥0} (b : ℝ≥0) {X : Driver k → V k} {W : Driver k → ℝ} {C : ℝ}
    (mX : Measurable X) (mW : Measurable W) (hX : heatPast s X) (hW : heatPast s W)
    (hC : ∀ w, ‖W w‖ ≤ C) {g : V k → ℝ} (hg : Continuous g) (n : ℕ) :
    (∫ w, W w * g (heatGrid hk ha s b (X w) w n) ∂μ) =
      ∫ w, W w * (heatStep hk ha b)^[n] g (X w) ∂μ := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih (heatStep_continuous hk ha b hg)]
    exact heatStep_integral hk ha h b (heatGrid_measurable hk ha s b mX n) mW
      (heatGrid_past hk ha b hX n) (heatPast_mono hW le_self_add) hC hg

private theorem heatApprox_integral_tendsto (hk : 0 < k) (ha : 0 < a)
    {μ : Measure (Driver k)} [IsProbabilityMeasure μ] (h : RawBM μ (fun t w => w t))
    {Y : Driver k → Reflection.Path k} (mY : Measurable Y)
    (hY : ∀ w, ∃ M, Regulates a w (Y w) M) {s : ℝ≥0} (t : ℝ≥0)
    (hs : heatPast s (fun w => Y w s)) {W : Driver k → ℝ} {C : ℝ}
    (mW : Measurable W) (hW : heatPast s W) (hC : ∀ w, ‖W w‖ ≤ C) (g : Test k) :
    Tendsto (fun n => ∫ w, W w * heatApprox hk ha t n g (Y w s) ∂μ) atTop
      (𝓝 (∫ w, W w * g (Y w (s + t)) ∂μ)) := by
  have mX : Measurable (fun w => Y w s) := (continuous_eval_const s).measurable.comp mY
  let F := fun n (w : Driver k) => W w * g (heatGrid hk ha s (heatMesh t n) (Y w s) w (n + 1))
  have he (n : ℕ) :
      (∫ w, W w * heatApprox hk ha t n g (Y w s) ∂μ) = ∫ w, F n w ∂μ :=
    (heatGrid_integral hk ha h (heatMesh t n) mX mW hs hW hC g.continuous (n + 1)).symm
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => C * ‖g‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · exact (mW.mul (g.continuous.measurable.comp
      (heatGrid_measurable hk ha s (heatMesh t n) mX (n + 1)))).aestronglyMeasurable
  · unfold F
    rw [norm_mul]
    exact mul_le_mul (hC w) (g.norm_coe_le_norm _) (norm_nonneg _)
      ((norm_nonneg _).trans (hC w))
  · obtain ⟨M, hM⟩ := hY w
    exact ((g.continuous.tendsto _).comp (heatGrid_tendsto hk ha hM s t)).const_mul (W w)

end HeatIndependence

section NormalRepresentation

open Reflection
open scoped ProbabilityTheory

variable {μ : Measure (Driver k)} [IsProbabilityMeasure μ] {P : HeatKernel k}

private theorem heatApprox_tendsto_normal (hk : 0 < k) (ha : 0 < a)
    (h : RawBM μ (fun t w => w t)) (S : NormalMap k a)
    {x : V k} (hx : x ∈ relativeBody k a) (t : ℝ≥0) (f : Test k) :
    Tendsto (fun n => heatApprox hk ha t n f x) atTop (𝓝 (∫ w, f (S.X (x,w) t) ∂μ)) := by
  have mY : Measurable (fun w => S.X (x,w)) := S.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hi (w : Driver k) : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
  have hs : heatPast 0 (fun w => S.X (x,w) 0) := fun w w' _ => (hi w).trans (hi w').symm
  have ht := heatApprox_integral_tendsto hk ha h mY (fun w => ⟨_, S.regulates hx w⟩) t hs
    (W := fun _ => 1) measurable_const (fun _ _ _ => rfl) (C := 1) (fun _ => by simp) f
  simpa [hi] using ht

/-- The heat semigroup is the one-time expectation of every causal normal
map driven by the raw Brownian law, including for starts on the boundary. -/
theorem NeumannSpec.normal_integral (hk : 0 < k) (ha : 0 < a) (hP : NeumannSpec k a P)
    (h : RawBM μ (fun t w => w t)) (S : NormalMap k a)
    {x : V k} (hx : x ∈ relativeBody k a) (t : ℝ≥0) (f : Test k) :
    (∫ w, f (S.X (x,w) t) ∂μ) = action P t f x := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hi (w : Driver k) : S.X (x,w) 0 = x := (S.normal (x,w) hx).initial
    simp [hi, action, hP.zero _ hx]
  have := relativeUniform_prob hk ha
  let F := heatMove hk ha P t f
  let G := fun z => ∫ w, f (S.X (z,w) t) ∂μ
  have cF : Continuous F := heatMove_continuous hk ha hP t f.continuous
  have cG : ContinuousOn G (relativeBody k a) := by
    simpa [G] using S.continuous_test μ (n := 0) Fin.elim0 1 t
      f.continuous.measurable f.continuous.continuousOn f.norm_coe_le_norm
  let D := fun z => |F z - G z|
  have hi : Integrable D (relativeUniform k a) := by
    have hd : ContinuousOn D (relativeBody k a) := (cF.continuousOn.sub cG).abs
    have hj := hd.integrableOn_compact (μ := relativeUniform k a) (compact_relativeBody k a)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_relativeBody] at hj
  have he : (∫ z, D z ∂relativeUniform k a) = 0 := by
    refine tendsto_nhds_unique ?_ (heatApprox_L1 hk ha hP (pos_iff_ne_zero.mpr ht) f.continuous)
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · exact (cF.sub (heatApprox_continuous hk ha t n f.continuous)).abs.aestronglyMeasurable
    · filter_upwards [ae_relativeBody] with z hz
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, heatMove_eq hk ha _ _ _ hz]
      exact (norm_sub_le _ _).trans (add_le_add (action_bound hP t f z)
        (heatApprox_bound hk ha t n f hz))
    · filter_upwards [ae_relativeBody] with z hz
      exact (tendsto_const_nhds.sub (heatApprox_tendsto_normal hk ha h S hz t f)).abs
  have hd := (integral_eq_zero_iff_of_nonneg (show 0 ≤ D from fun _ => abs_nonneg _) hi).mp he
  have heq : F =ᵐ[relativeUniform k a] G := hd.mono fun z hz =>
    sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hfx := relativeUniform_eqOn_of_ae_eq hk ha cF.continuousOn cG heq hx
  exact hfx.symm.trans (heatMove_eq hk ha P t f hx)

/-- Conditional transition identity at every deterministic time for a
normal realization. Past observations may include the current point. -/
theorem NeumannSpec.normal_markovTests (hk : 0 < k) (ha : 0 < a)
    (hP : NeumannSpec k a P) (h : RawBM μ (fun t w => w t)) (S : NormalMap k a)
    {x : V k} (hx : x ∈ relativeBody k a) :
    MarkovTests P μ (fun w => S.X (x,w)) := by
  intro s t n u hu g f
  let Y := fun w => S.X (x,w)
  let W := fun w => g (fun i => Y w (u i))
  have mY : Measurable Y := S.measurable.comp (measurable_const.prodMk measurable_id)
  have m (r : ℝ≥0) : Measurable (fun w => Y w r) := (continuous_eval_const r).measurable.comp mY
  have mW : Measurable W := g.continuous.measurable.comp (Measurable.of_eval fun i => m (u i))
  have hs (r : ℝ≥0) : heatPast r (fun w => Y w r) :=
    fun w w' he => (S.causal x hx w w' r he).1
  have hw : heatPast s W := by
    intro w w' he
    exact congrArg g (funext fun i => heatPast_mono (hs (u i)) (hu i) w w' he)
  have hC (w) : ‖W w‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  have hi (w) : Y w s ∈ relativeBody k a := (S.normal (x,w) hx).inside s
  have hl := heatApprox_integral_tendsto hk ha h mY (fun w => ⟨_, S.regulates hx w⟩)
    t (hs s) mW hw hC f
  refine tendsto_nhds_unique hl ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖) (fun j => ?_)
    (integrable_const _) (fun j => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · exact (mW.mul ((heatApprox_continuous hk ha t j f.continuous).measurable.comp
      (m s))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul (hC w) (heatApprox_bound hk ha t j f (hi w)) (norm_nonneg _) (norm_nonneg _)
  · have he := heatApprox_tendsto_normal hk ha h S (hi w) t f
    rw [hP.normal_integral hk ha h S (hi w)] at he
    exact he.const_mul (W w)

/-- Normal reflection represents the closed-form kernel in stationarity.
The exceptional set of starts in the definition can be taken to be the
complement of the closed body. -/
theorem NeumannSpec.stationaryNormalLaw (hk : 0 < k) (ha : 0 < a)
    (hP : NeumannSpec k a P) (h : RawBM μ (fun t w => w t)) :
    StationaryNormalLaw a P μ := by
  obtain ⟨S⟩ := Skorokhod.reflectionNormalMap hk ha
  filter_upwards [ae_relativeBody] with x hx
  exact ⟨fun w => S.X (x,w), S.measurable.comp (measurable_const.prodMk measurable_id),
    ae_of_all _ fun w => ⟨(S.normal (x,w) hx).initial, _, S.regulates hx w⟩,
    hP.normal_markovTests hk ha h S hx⟩

/-- Existence with a single heat kernel working for every Brownian driver
law. The kernel is constructed before choosing the driving probability. -/
theorem exists_neumannSpec_stationaryNormalLaw (hk : 0 < k) (ha : 0 < a) :
    ∃ P : HeatKernel k, NeumannSpec k a P ∧
      ∀ (μ : Measure (Driver k)) [IsProbabilityMeasure μ],
      RawBM μ (fun t w => w t) → StationaryNormalLaw a P μ := by
  obtain ⟨P, hP⟩ := exists_neumannSpec hk ha
  exact ⟨P, hP, fun _ _ h => hP.stationaryNormalLaw hk ha h⟩

end NormalRepresentation

end ReflectedFiber.SquareReflection
