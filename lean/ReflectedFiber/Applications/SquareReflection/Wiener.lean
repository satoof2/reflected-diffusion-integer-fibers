/- Existence of the driver: a Brownian motion with continuous paths from the isonormal process of
`L²(ℝ)`, made continuous by dyadic chaining, and its product over the cells. -/
module
public import ReflectedFiber.Applications.SquareReflection.Noise
public import ReflectedFiber.Applications.SquareReflection.Reflect
import ReflectedFiber.Applications.SquareReflection.Doob
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Algebra.Order.Nonneg.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

section Isonormal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [IsProbabilityMeasure P] in
private theorem L2_norm_sq (X : Lp ℝ 2 P) : ∫ ω, X ω ^ 2 ∂P = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])

private theorem L2_dist_one (X Y : Lp ℝ 2 P) : ∫ ω, |X ω - Y ω| ∂P ≤ ‖X - Y‖ := by
  have hm : MemLp (fun ω => |X ω - Y ω|) 2 P := ((Lp.memLp X).sub (Lp.memLp Y)).norm
  have h1 := variance_nonneg (fun ω => |X ω - Y ω|) P
  rw [variance_eq_sub hm] at h1
  have h2 : ∫ ω, |X ω - Y ω| ^ 2 ∂P = ‖X - Y‖ ^ 2 := by
    rw [← L2_norm_sq]
    refine integral_congr_ae ((Lp.coeFn_sub X Y).mono fun ω hω => ?_)
    dsimp only
    rw [sq_abs, hω, Pi.sub_apply]
  simp only [Pi.pow_apply] at h1
  rw [h2] at h1
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- A closed condition singling out the centred Gaussian laws. -/
private def GaussChar (W : H →ₗᵢ[ℝ] Lp ℝ 2 P) (f : H) : Prop :=
  ∀ t : ℝ, ∫ ω, Complex.exp (t * W f ω * Complex.I) ∂P = Complex.exp (-(‖f‖ ^ 2 * t ^ 2 / 2 : ℝ))

private theorem gaussChar_closed (W : H →ₗᵢ[ℝ] Lp ℝ 2 P) : IsClosed {f | GaussChar W f} := by
  simp only [GaussChar, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_eq ?_ (by fun_prop)
  have hi (X : Lp ℝ 2 P) : Integrable (fun ω => Complex.exp (t * X ω * Complex.I)) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · have := (Lp.stronglyMeasurable X).measurable
      exact (by fun_prop : Measurable fun ω => Complex.exp (t * X ω * Complex.I)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine continuous_iff_continuousAt.mpr fun f => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb (g : H) : ‖(∫ ω, Complex.exp (t * W g ω * Complex.I) ∂P) -
      ∫ ω, Complex.exp (t * W f ω * Complex.I) ∂P‖ ≤ |t| * ‖g - f‖ := by
    rw [← integral_sub (hi _) (hi _)]
    calc
      _ ≤ ∫ ω, ‖Complex.exp (t * W g ω * Complex.I) - Complex.exp (t * W f ω * Complex.I)‖ ∂P :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t| * |W g ω - W f ω| ∂P := by
        have h2 : Integrable (fun ω => |t| * |W g ω - W f ω|) P :=
          (((Lp.memLp (W g)).sub (Lp.memLp (W f))).integrable one_le_two).abs.const_mul _
        refine integral_mono ((hi _).sub (hi _)).norm h2 fun ω => ?_
        have e : Complex.exp (t * W g ω * Complex.I) - Complex.exp (t * W f ω * Complex.I) =
            Complex.exp (t * W f ω * Complex.I) *
              (Complex.exp (Complex.I * ((t * (W g ω - W f ω) : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]
          congr 2
          push_cast
          ring
        dsimp only
        rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ _ := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ((L2_dist_one _ _).trans_eq ?_) (abs_nonneg _)
        rw [← map_sub, W.norm_map]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  have : Continuous fun g : H => |t| * ‖g - f‖ := by fun_prop
  simpa using this.tendsto f

private theorem gaussChar_of_gaussian (W : H →ₗᵢ[ℝ] Lp ℝ 2 P) {f : H}
    (hG : HasGaussianLaw (W f) P) (h0 : ∫ ω, W f ω ∂P = 0) : GaussChar W f := by
  intro t
  have hv : Var[W f; P] = ‖f‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp _), h0]
    simp only [Pi.pow_apply]
    rw [L2_norm_sq, W.norm_map]
    ring
  have hmap := hG.map_eq_gaussianReal
  rw [h0, hv] at hmap
  have h1 := charFun_gaussianReal (μ := 0) (v := (‖f‖ ^ 2).toNNReal) t
  rw [← hmap, charFun_apply_real, integral_map hG.aemeasurable (by fun_prop)] at h1
  rw [h1]
  congr 1
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  push_cast
  ring

private theorem GaussChar.law {W : H →ₗᵢ[ℝ] Lp ℝ 2 P} {f : H} (h : GaussChar W f) :
    P.map (W f) = gaussianReal 0 (‖f‖ ^ 2).toNNReal := by
  have hm : Measurable (W f) := (Lp.stronglyMeasurable _).measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), h t, charFun_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast
  ring

/-- A real Hilbert space maps isometrically onto a space of centred Gaussian variables. -/
private theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : H →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ f, P.map (W f) = gaussianReal 0 (‖f‖ ^ 2).toNNReal := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  let P : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
  have hlaw (i : ι) : HasLaw (fun ω : ι → ℝ => ω i) (gaussianReal 0 1) P :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hG (i : ι) : HasGaussianLaw (fun ω : ι → ℝ => ω i) P := (hlaw i).hasGaussianLaw
  have hL (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 P := (hG i).memLp_two
  have hind : iIndepFun (fun i (ω : ι → ℝ) => ω i) P :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hmean (i : ι) : ∫ ω, ω i ∂P = 0 := by
    rw [(hlaw i).integral_eq, integral_id_gaussianReal]
  let ξ (i : ι) : Lp ℝ 2 P := (hL i).toLp _
  have hin (i j : ι) : ⟪ξ i, ξ j⟫ = ∫ ω, ω i * ω j ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL i).coeFn_toLp, (hL j).coeFn_toLp] with ω h1 h2
    simp only [ξ, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hon : Orthonormal ℝ ξ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hin]
    split_ifs with hij
    · subst hij
      have hv := (hlaw i).variance_eq
      rw [variance_id_gaussianReal, variance_eq_sub (hL i), hmean] at hv
      simpa [sq] using hv
    · rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral (hL i).aestronglyMeasurable
        (hL j).aestronglyMeasurable, hmean, zero_mul]
  let V := hon.orthogonalFamily.linearIsometry
  let W : H →ₗᵢ[ℝ] Lp ℝ 2 P := V.comp b.repr.toLinearIsometry
  have hWb (i : ι) : W (b i) = ξ i := by
    change V (b.repr (b i)) = ξ i
    rw [b.repr_self]
    simp [V, OrthogonalFamily.linearIsometry_apply_single]
  refine ⟨ι → ℝ, inferInstance, P, inferInstance, W, fun f => GaussChar.law ?_⟩
  have hspan : (Submodule.span ℝ (range b) : Set H) ⊆ {f | GaussChar W f} := by
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    have he : (W (c.sum fun i a => a • b i)) =ᵐ[P] fun ω => ∑ i : c.support, c i * ω i := by
      have h1 : W (c.sum fun i a => a • b i) = ∑ i ∈ c.support, c i • ξ i := by
        rw [Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hWb]
      rw [h1]
      have h2 : ∀ᵐ ω ∂P, ∀ i : c.support, (c i • ξ i : Lp ℝ 2 P) ω = c i * ω i :=
        ae_all_iff.mpr fun i => by
          filter_upwards [Lp.coeFn_smul (c i) (ξ i), (hL i).coeFn_toLp] with ω a1 a2
          rw [a1, Pi.smul_apply, smul_eq_mul, show ξ i ω = ω i from a2]
      filter_upwards [Lp.coeFn_finsetSum c.support (fun i => c i • ξ i), h2] with ω a1 a2
      rw [a1, Finset.sum_apply, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun i _ => a2 i
    have hg : HasGaussianLaw (fun ω : ι → ℝ => ∑ i : c.support, c i * ω i) P := by
      have h1 : iIndepFun (fun (i : c.support) (ω : ι → ℝ) => c i * ω i) P :=
        (hind.precomp Subtype.val_injective).comp (fun (i : c.support) (x : ℝ) => c i * x)
          fun i => measurable_const.mul measurable_id
      exact h1.hasGaussianLaw_fun_sum fun i => (hG i).fun_smul (c i)
    refine gaussChar_of_gaussian W (hg.congr he.symm) ?_
    rw [integral_congr_ae he, integral_finsetSum Finset.univ
      (f := fun (i : c.support) (ω : ι → ℝ) => c i * ω i)
      fun i _ => ((hL i).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean]
  have hcl := closure_minimal hspan (gaussChar_closed W)
  refine hcl ?_
  rw [← Submodule.topologicalClosure_coe, b.dense_span]
  trivial

end Isonormal

/-- A process with the finite dimensional laws of Brownian motion and measurable coordinates. -/
private theorem exists_preBrownian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (X t)) ∧ IsPreBrownianReal X P := by
  obtain ⟨Ω, _, P, _, W, hW⟩ := exists_isonormal (Lp ℝ 2 (volume : Measure ℝ))
  have hfin (t : ℝ≥0) : (volume : Measure ℝ) (Ioc 0 (t : ℝ)) ≠ ∞ := by simp
  let e (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  have hm (f) : Measurable (W f) := (Lp.stronglyMeasurable _).measurable
  have hG (f) : HasGaussianLaw (W f) P := ⟨(hm f).aemeasurable, by rw [hW]; infer_instance⟩
  have hmean (f) : ∫ ω, W f ω ∂P = 0 := by
    rw [(⟨(hm f).aemeasurable, hW f⟩ : HasLaw (W f) _ P).integral_eq, integral_id_gaussianReal]
  refine ⟨Ω, inferInstance, P, inferInstance, fun t => W (e t), fun t => hm _, ?_⟩
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ?_⟩ (fun t => hmean _) ?_
  · classical
    have hmI : Measurable fun ω => I.restrict fun t => W (e t) ω := Measurable.of_eval fun t => hm _
    refine ⟨hmI.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    let f := ∑ t : I, L (Pi.single t 1) • e t
    refine ⟨0, (‖f‖ ^ 2).toNNReal, ?_⟩
    rw [Measure.map_map (by fun_prop) hmI, ← hW f]
    refine Measure.map_congr ?_
    have h2 : ∀ᵐ ω ∂P, ∀ t : I, (L (Pi.single t 1) • W (e t) : Lp ℝ 2 P) ω =
        L (Pi.single t 1) * W (e t) ω :=
      ae_all_iff.mpr fun t => (Lp.coeFn_smul _ (W (e t))).mono fun ω h => h
    have h1 : W f = ∑ t : I, L (Pi.single t 1) • W (e t) := by
      simp only [f, map_sum, map_smul]
    rw [h1]
    filter_upwards [h2, Lp.coeFn_finsetSum Finset.univ
      (fun t : I => L (Pi.single t 1) • W (e t))] with ω a1 a2
    rw [a2, Finset.sum_apply]
    simp only [a1, Function.comp_apply]
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict fun t => W (e t) ω), map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (Pi.single t (I.restrict (fun t => W (e t) ω) t) : I → ℝ) =
        (W (e t) ω) • Pi.single t (1 : ℝ) := by
      rw [← Pi.single_smul]
      simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  · intro s t hst
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hmean, hmean, mul_zero, sub_zero]
    have h1 : ∫ ω, ((W (e s) : Ω → ℝ) * (W (e t) : Ω → ℝ)) ω ∂P = ⟪W (e s), W (e t)⟫ := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
    have h2 : ⟪W (e s), W (e t)⟫ = ⟪e s, e t⟫ := W.inner_map_map _ _
    refine h1.trans (h2.trans ?_)
    change ⟪indicatorConstLp 2 measurableSet_Ioc (hfin s) (1 : ℝ), e t⟫ = _
    rw [L2.inner_indicatorConstLp_one]
    have h3 : ∫ x in Ioc 0 (s : ℝ), e t x = ∫ x in Ioc 0 (s : ℝ), (1 : ℝ) := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := hfin t) (c := (1 : ℝ))] with x hx hxs
      rw [show e t x = _ from hx]
      exact indicator_of_mem (show x ∈ Ioc 0 (t : ℝ) from ⟨hxs.1, hxs.2.trans hst⟩) _
    rw [h3]
    simp

/-! ### Continuous paths by chaining -/

private def dy (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ⌊t * 2 ^ n⌋₊ / 2 ^ n

private theorem dy_dist (n : ℕ) (t : ℝ≥0) : dy n t ≤ t ∧ (t : ℝ) - dy n t ≤ (1 / 2) ^ n := by
  have h1 : (⌊t * 2 ^ n⌋₊ : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le bot_le
  have h2 := (Nat.lt_floor_add_one (t * 2 ^ n)).le
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · unfold dy
    rw [div_le_iff₀ (by positivity)]
    exact h1
  · have h2' : (t : ℝ) * 2 ^ n ≤ ⌊t * 2 ^ n⌋₊ + 1 := by exact_mod_cast h2
    unfold dy
    push_cast
    rw [one_div, inv_pow, sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hp]
    linarith

/-- The event that the level-`n` dyadic increments before `N` are small. -/
private def smallInc (x : ℝ≥0 → ℝ) (N n : ℕ) : Prop :=
  ∀ j < N * 2 ^ n, |x ((j + 1 : ℕ) / 2 ^ n) - x (j / 2 ^ n)| ≤ (9 / 10) ^ n

private theorem floor_lt {N n : ℕ} {t : ℝ≥0} (ht : t < N) : ⌊t * 2 ^ n⌋₊ < N * 2 ^ n := by
  rw [Nat.floor_lt bot_le]
  push_cast
  gcongr

private theorem dy_step {x : ℝ≥0 → ℝ} {N n : ℕ} (h : smallInc x N (n + 1)) {t : ℝ≥0} (ht : t < N) :
    |x (dy (n + 1) t) - x (dy n t)| ≤ (9 / 10) ^ (n + 1) := by
  let j := ⌊t * 2 ^ n⌋₊
  have h1 : (j : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le bot_le
  have h2 : t * 2 ^ n < j + 1 := Nat.lt_floor_add_one _
  have hd : dy n t = ((2 * j : ℕ) : ℝ≥0) / 2 ^ (n + 1) := by
    simp only [dy, j, pow_succ]
    push_cast
    field_simp
  have hlow : 2 * j ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
    refine Nat.le_floor ?_
    rw [pow_succ, ← mul_assoc]
    push_cast
    calc
      _ = (j : ℝ≥0) * 2 := mul_comm _ _
      _ ≤ _ := by gcongr
  have hup : ⌊t * 2 ^ (n + 1)⌋₊ < 2 * j + 2 := by
    rw [Nat.floor_lt bot_le, pow_succ, ← mul_assoc]
    push_cast
    calc
      _ < ((j : ℝ≥0) + 1) * 2 := by gcongr
      _ = _ := by ring
  rcases (show ⌊t * 2 ^ (n + 1)⌋₊ = 2 * j ∨ ⌊t * 2 ^ (n + 1)⌋₊ = 2 * j + 1 by omega) with he | he
  · have : dy (n + 1) t = dy n t := by rw [hd, dy, he]
    rw [this]
    simp
    positivity
  · have hlt : 2 * j < N * 2 ^ (n + 1) := by
      have := floor_lt (n := n + 1) ht
      omega
    have := h (2 * j) hlt
    rwa [hd, dy, he]

private theorem dy_near {x : ℝ≥0 → ℝ} {N n : ℕ} (h : smallInc x N n) {s t : ℝ≥0} (hs : s < N)
    (hst : s ≤ t) (hd : (t : ℝ) - s < (1 / 2) ^ n) :
    |x (dy n t) - x (dy n s)| ≤ (9 / 10) ^ n := by
  have hle : ⌊s * 2 ^ n⌋₊ ≤ ⌊t * 2 ^ n⌋₊ := Nat.floor_mono (by gcongr)
  have hup : ⌊t * 2 ^ n⌋₊ < ⌊s * 2 ^ n⌋₊ + 2 := by
    rw [Nat.floor_lt bot_le]
    have h2 : s * 2 ^ n < ⌊s * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
    have h3 : (s : ℝ) * 2 ^ n < ⌊s * 2 ^ n⌋₊ + 1 := by exact_mod_cast h2
    have h4 : ((t : ℝ) - s) * 2 ^ n < 1 := by
      calc
        _ < (1 / 2 : ℝ) ^ n * 2 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  rcases (show ⌊t * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ ∨ ⌊t * 2 ^ n⌋₊ = ⌊s * 2 ^ n⌋₊ + 1 by omega) with he | he
  · rw [dy, dy, he]
    simp
    positivity
  · have := h _ (floor_lt hs)
    rwa [dy, dy, he]

/-- Paths whose dyadic increments are eventually small on every bounded interval. -/
private def GoodPath (x : ℝ≥0 → ℝ) : Prop := ∀ N : ℕ, ∀ᶠ n in atTop, smallInc x N n

private def pathLim (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop fun n => x (dy n t)

private theorem pathLim_approx {x : ℝ≥0 → ℝ} {N n₀ : ℕ} (h : ∀ n ≥ n₀, smallInc x N n) {t : ℝ≥0}
    (ht : t < N) :
    Tendsto (fun n => x (dy n t)) atTop (𝓝 (pathLim x t)) ∧
      ∀ n ≥ n₀, |pathLim x t - x (dy n t)| ≤ 9 * (9 / 10) ^ n := by
  let y (n : ℕ) : ℝ := x (dy (n + n₀) t)
  have hy (n : ℕ) : dist (y n) (y (n + 1)) ≤ (9 / 10 * (9 / 10) ^ n₀) * (9 / 10) ^ n := by
    rw [dist_comm, Real.dist_eq]
    have := dy_step (h (n + n₀ + 1) (by omega)) ht
    simp only [y]
    rw [show n + 1 + n₀ = n + n₀ + 1 by omega]
    refine this.trans_eq ?_
    ring
  have hc := cauchySeq_of_le_geometric _ _ (by norm_num : (9 / 10 : ℝ) < 1) hy
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  have hl' : Tendsto (fun n => x (dy n t)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat n₀).mp hl
  have hlim : pathLim x t = l := hl'.limUnder_eq
  rw [hlim]
  refine ⟨hl', fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (9 / 10 : ℝ) < 1) hy hl m
  rw [dist_comm, Real.dist_eq] at this
  refine this.trans_eq ?_
  rw [pow_add]
  ring

private theorem pathLim_continuous {x : ℝ≥0 → ℝ} (h : GoodPath x) : Continuous (pathLim x) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t + 1)
  obtain ⟨n₀, hn₀⟩ := (h N).exists_forall_of_atTop
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hg : Tendsto (fun n : ℕ => 19 * (9 / 10 : ℝ) ^ n) atTop (𝓝 (19 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at hg
  obtain ⟨n, hn, hnn⟩ := ((hg.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop n₀)).exists
  refine ⟨min 1 ((1 / 2) ^ n), by positivity, fun {s} hs => ?_⟩
  have hs1 : dist s t < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : dist s t < (1 / 2) ^ n := hs.trans_le (min_le_right _ _)
  rw [NNReal.dist_eq] at hs1 hs2
  have htN : t < N := lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hN
  have hsN : s < N := by
    refine lt_trans ?_ hN
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith [(abs_lt.mp hs1).2]
  have a1 := (pathLim_approx hn₀ hsN).2 n hnn
  have a2 := (pathLim_approx hn₀ htN).2 n hnn
  have a3 : |x (dy n s) - x (dy n t)| ≤ (9 / 10) ^ n := by
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm]
      exact dy_near (hn₀ n hnn) hsN hst (by linarith [(abs_lt.mp hs2).1])
    · exact dy_near (hn₀ n hnn) htN hst (by linarith [(abs_lt.mp hs2).2])
  rw [Real.dist_eq]
  have : |pathLim x s - pathLim x t| ≤ 19 * (9 / 10) ^ n := by
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  linarith

section Modification
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

private theorem goodPath_measurable (hm : ∀ t, Measurable (X t)) :
    MeasurableSet {ω | GoodPath (X · ω)} := by
  simp only [GoodPath, smallInc, eventually_atTop, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n₀ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (continuous_abs.measurable.comp ((hm _).sub (hm _))) measurable_const

private theorem fourth_moment (hB : IsPreBrownianReal X P) (s t : ℝ≥0) :
    Integrable (fun ω => (X s ω - X t ω) ^ 4) P ∧
      ∫ ω, (X s ω - X t ω) ^ 4 ∂P = ((s : ℝ) - t) ^ 2 * ∫ x, x ^ 4 ∂gaussianReal 0 1 := by
  have hl := hB.hasLaw_sub s t
  have hscale : (gaussianReal 0 1).map (Real.sqrt |(s : ℝ) - t| * ·) =
      gaussianReal 0 (nndist s.1 t.1) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mk, mul_one]
      rw [Real.sq_sqrt (abs_nonneg _)]
      rfl
  constructor
  · have := (hl.hasGaussianLaw.memLp (p := 4) (by simp)).integrable_norm_pow (by norm_num)
    exact this.congr (ae_of_all _ fun ω => Even.pow_abs (by decide) _)
  · have h1 : ∫ ω, (X s ω - X t ω) ^ 4 ∂P = ∫ x, x ^ 4 ∂(P.map (X s - X t)) := by
      rw [integral_map hl.aemeasurable (by fun_prop)]
      rfl
    rw [h1, hl.map_eq, ← hscale, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1
    funext x
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (abs_nonneg _), sq_abs]

private theorem ae_goodPath [IsProbabilityMeasure P] (hB : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, GoodPath (X · ω) := by
  let c := ∫ x, x ^ 4 ∂gaussianReal 0 1
  have hc : 0 ≤ c := integral_nonneg fun x => by positivity
  refine ae_all_iff.mpr fun N => ?_
  have hone (n j : ℕ) : P {ω | (9 / 10 : ℝ) ^ n < |X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω|} ≤
      ENNReal.ofReal (c * ((1 / 4) / (9 / 10) ^ 4) ^ n) := by
    obtain ⟨hi, hv⟩ := fourth_moment hB ((j + 1 : ℕ) / 2 ^ n) (j / 2 ^ n)
    have hk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω =>
      (by positivity : 0 ≤ (X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω) ^ 4)) hi
        (((9 / 10 : ℝ) ^ n) ^ 4)
    have hd : ((((j + 1 : ℕ) / 2 ^ n : ℝ≥0) : ℝ) - ((j / 2 ^ n : ℝ≥0) : ℝ)) ^ 2 = (1 / 4) ^ n := by
      push_cast
      rw [← sub_div, add_sub_cancel_left, div_pow, one_pow, ← pow_mul, mul_comm n 2, pow_mul,
        div_pow, one_pow]
      norm_num
    rw [hv, hd] at hk
    have hr : P.real {ω | ((9 / 10 : ℝ) ^ n) ^ 4 ≤
        (X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω) ^ 4} ≤
          c * ((1 / 4) / (9 / 10) ^ 4) ^ n := by
      rw [← le_div_iff₀' (by positivity)] at hk
      refine hk.trans_eq ?_
      rw [div_pow (1 / 4 : ℝ), ← pow_mul, ← pow_mul, mul_comm n 4]
      change _ * c / _ = _
      ring
    refine (measure_mono fun ω hω => ?_).trans ((ENNReal.ofReal_toReal
      (measure_ne_top P {ω | ((9 / 10 : ℝ) ^ n) ^ 4 ≤
        (X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω) ^ 4})).symm.trans_le
          (ENNReal.ofReal_le_ofReal hr))
    have hω' : (9 / 10 : ℝ) ^ n < |X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω| := hω
    have := pow_le_pow_left₀ (by positivity) hω'.le 4
    rwa [Even.pow_abs (by decide)] at this
  have hbad (n : ℕ) : P {ω | ¬ smallInc (X · ω) N n} ≤
      ENNReal.ofReal (N * c * ((1 / 2) / (9 / 10) ^ 4) ^ n) := by
    have hsub : {ω | ¬ smallInc (X · ω) N n} ⊆ ⋃ j ∈ Finset.range (N * 2 ^ n),
        {ω | (9 / 10 : ℝ) ^ n < |X ((j + 1 : ℕ) / 2 ^ n) ω - X (j / 2 ^ n) ω|} := by
      intro ω hω
      simp only [smallInc, mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨j, hj, h⟩ := hω
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, h⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun j _ => hone n j).trans_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    have : (1 / 2 / (9 / 10) ^ 4 : ℝ) = 2 * (1 / 4 / (9 / 10) ^ 4) := by norm_num
    rw [this, mul_pow]
    ring
  have hsum : ∑' n, P {ω | ¬ smallInc (X · ω) N n} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbad)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).tsum_ofReal_ne_top
  have := ae_eventually_notMem hsum
  filter_upwards [this] with ω hω
  exact hω.mono fun n hn => not_not.mp hn

private theorem pathLim_ae_eq [IsProbabilityMeasure P] (hB : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, pathLim (X · ω) t = X t ω := by
  have hL (s : ℝ≥0) : MemLp (X s) 2 P := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hd (n : ℕ) : MemLp (fun ω => X (dy n t) ω - X t ω) 2 P := (hL _).sub (hL _)
  have h0 : ∀ᵐ ω ∂P, Tendsto (fun n => X (dy n t) ω - X t ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_summable_sq (b := fun n => (1 / 2 : ℝ) ^ n)
      (fun n => (hd n).aestronglyMeasurable.aemeasurable) (fun n => (hd n).integrable_sq)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n => ?_
    have hl := hB.hasLaw_sub (dy n t) t
    have hv := hl.variance_eq
    have hz : ∫ ω, (X (dy n t) - X t) ω ∂P = 0 := by
      rw [hl.integral_eq, integral_id_gaussianReal]
    rw [variance_id_gaussianReal, variance_eq_sub ((hL _).sub (hL _)), hz] at hv
    have h1 : ∫ ω, (X (dy n t) ω - X t ω) ^ 2 ∂P = |((dy n t : ℝ≥0) : ℝ) - t| := by
      have : ∫ ω, (X (dy n t) ω - X t ω) ^ 2 ∂P = P[(X (dy n t) - X t) ^ 2] := rfl
      rw [this]
      have h2 : ((nndist (dy n t).1 t.1 : ℝ≥0) : ℝ) = |((dy n t : ℝ≥0) : ℝ) - t| := rfl
      rw [← h2, ← hv]
      ring
    obtain ⟨a1, a2⟩ := dy_dist n t
    rw [h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr a1))]
    exact a2
  filter_upwards [h0] with ω hω
  have : Tendsto (fun n => X (dy n t) ω) atTop (𝓝 (X t ω)) := by
    simpa using hω.add_const (X t ω)
  exact this.limUnder_eq

end Modification

/-- Brownian motion as a law on continuous paths. -/
theorem exists_wiener : ∃ ν : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure ν ∧
    IsPreBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) ν := by
  classical
  obtain ⟨Ω, _, P, _, X, hm, hB⟩ := exists_preBrownian
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω =>
    if h : GoodPath (X · ω) then ⟨pathLim (X · ω), pathLim_continuous h⟩ else 0
  have hg := goodPath_measurable hm
  have hΦ : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    refine measurable_of_tendsto_metrizable
      (f := fun n => {ω | GoodPath (X · ω)}.indicator (X (dy n t))) (fun n => (hm _).indicator hg)
      (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases h : GoodPath (X · ω)
    · obtain ⟨N, hN⟩ := exists_nat_gt t
      obtain ⟨n₀, hn₀⟩ := (h N).exists_forall_of_atTop
      have he : Φ ω t = pathLim (X · ω) t := by simp only [Φ, dite_eq_left h]; rfl
      simp only [indicator_of_mem (show ω ∈ {ω | GoodPath (X · ω)} from h), he]
      exact (pathLim_approx hn₀ hN).1
    · have he : Φ ω t = 0 := by simp only [Φ, dite_eq_right h]; rfl
      simp only [indicator_of_notMem (show ω ∉ {ω | GoodPath (X · ω)} from h), he]
      exact tendsto_const_nhds
  have hae (t : ℝ≥0) : X t =ᵐ[P] fun ω => Φ ω t := by
    filter_upwards [ae_goodPath hB, pathLim_ae_eq hB t] with ω h1 h2
    simp only [Φ, dite_eq_left h1]
    exact h2.symm
  have hB' : IsPreBrownianReal (fun t ω => Φ ω t) P := hB.congr hae
  refine ⟨P.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance, ⟨fun I => ?_⟩⟩
  have hI : Measurable fun w : C(ℝ≥0, ℝ) => I.restrict fun t => w t :=
    Measurable.of_eval fun t => (continuous_eval_const (t : ℝ≥0)).measurable
  exact ⟨hI.aemeasurable, by rw [Measure.map_map hI hΦ]; exact (hB'.hasLaw I).map_eq⟩

section Driver
open Reflection
variable {k : ℕ}

private def cellPaths (ω : Cell k → C(ℝ≥0, ℝ)) : Driver k :=
  ⟨fun t => WithLp.toLp 2 fun i => ω i (t * 2),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (ω i).continuous.comp (continuous_id.mul continuous_const))⟩

/-- A probability on the space of continuous matrix paths carrying independent
real coordinates of variance rate two. -/
theorem exists_rawBM_driver (k : ℕ) :
    ∃ μ : Measure (Driver k), IsProbabilityMeasure μ ∧ RawBM μ (fun t w => w t) := by
  obtain ⟨ν, _, hν⟩ := exists_wiener
  let ρ : Measure (Cell k → C(ℝ≥0, ℝ)) := Measure.pi fun _ => ν
  have hev (t : ℝ≥0) : Measurable fun w : C(ℝ≥0, ℝ) => w t := (continuous_eval_const t).measurable
  have m : Measurable (cellPaths (k := k)) :=
    ContinuousMap.measurable_iff_eval.mpr fun t => (WithLp.measurable_toLp 2 _).comp
      (Measurable.of_eval fun i => (hev (t * 2)).comp (measurable_pi_apply i))
  have hc (t : ℝ≥0) (i : Cell k) : Measurable fun w : Driver k => w t i := by
    have : Continuous fun w : Driver k => w t i := by fun_prop
    exact this.measurable
  have hprob : IsProbabilityMeasure (ρ.map cellPaths) :=
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine ⟨ρ.map cellPaths, hprob, fun i => ⟨⟨fun I => ?_⟩, ?_⟩, ?_⟩
  · have mX : Measurable fun w : Driver k => I.restrict fun t => w (t / 2) i :=
      Measurable.of_eval fun t => hc _ _
    refine ⟨mX.aemeasurable, ?_⟩
    rw [Measure.map_map mX m]
    have he : (fun w : Driver k => I.restrict fun t => w (t / 2) i) ∘ cellPaths =
        (fun w : C(ℝ≥0, ℝ) => I.restrict fun t => w t) ∘ Function.eval i := by
      funext ω t
      change ω i (t.val / 2 * 2) = ω i t.val
      rw [div_mul_cancel₀ _ two_ne_zero]
    rw [he]
    exact ((hν.hasLaw I).comp (measurePreserving_eval (fun _ => ν) i).hasLaw).map_eq
  · exact ae_of_all _ fun w => (PiLp.continuous_apply 2 _ i).comp
      (w.continuous.comp (continuous_id.div_const _))
  · have mX (i : Cell k) : Measurable fun (w : Driver k) t => w t i :=
      Measurable.of_eval fun t => hc _ _
    have hi : iIndepFun (fun i (ω : Cell k → C(ℝ≥0, ℝ)) t => ω i (t * 2)) ρ :=
      iIndepFun_pi (X := fun _ (w : C(ℝ≥0, ℝ)) t => w (t * 2))
        fun _ => (Measurable.of_eval fun t => hev _).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable,
      Measure.map_map (Measurable.of_eval mX) m]
    refine ((iIndepFun_iff_map_fun_eq_pi_map
      fun i => ((mX i).comp m).aemeasurable).mp hi).trans ?_
    exact congrArg Measure.pi (funext fun i => (Measure.map_map (mX i) m).symm)

end Driver

end ReflectedFiber.SquareReflection
