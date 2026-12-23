module

public import ReflectedFiber.Applications.TriangleFold.Fold
public import ReflectedFiber.Applications.TriangleFold.Modes
public import ReflectedFiber.Applications.TriangleFold.Series
public import ReflectedFiber.Applications.TriangleFold.Fourier

/-!
# The Neumann heat kernel of the triangle is the folded torus kernel

* `heatKernel_eq`: every heat kernel of `(9/4) Δ` on `tri` with conormal reflection, in the sense of
  `Body.IsHeatKernel`, is the group average of the torus kernel, at all points of the closed triangle.
* `heatKernel_vertex`: from the vertex `0` it is the torus kernel itself.
* `tv_vertex`: the TV distance from the vertex equals that of the torus.
* `tv_le_vertex`, `worstTV_eq`: the vertex is a worst starting point.
* `worstTV_eq_integral`, `worstTV_eq_half`: the integral of the numerical appendix.
-/

@[expose] public noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set
open scoped RealInnerProductSpace

theorem continuous_avg {f : P → ℝ} (h : Continuous f) : Continuous (avg f) := by
  unfold avg S T; fun_prop

theorem avg_mul_of_invariant {f H : P → ℝ} (hS : ∀ p, H (S p) = H p) (hT : ∀ p, H (T p) = H p)
    (p : P) : avg (fun p => f p * H p) p = avg f p * H p := by
  simp only [avg, hS, hT]; ring

theorem avg_const (c : ℝ) (p : P) : avg (fun _ => c) p = c := by simp only [avg]; ring

theorem abs_avg_tw_le (k : Index) (θ : ℝ) (p : P) : |avg (tw k θ) p| ≤ 1 := by
  refine (contraction _ p).trans ?_
  have h (q : P) : |tw k θ q| ≤ 1 := abs_cos_le_one _
  unfold avg
  rw [div_le_one (by norm_num)]
  linarith [h p, h (S p), h (T p), h (S (T p)), h (T (S p)), h (S (T (S p)))]

theorem tw_periodic (k : Index) (θ : ℝ) : Periodic (tw k θ) := fun m n p => by
  rw [tw_apply, tw_apply, ← cos_add_int_mul_two_pi (2 * π * dot (dual k.1 k.2) p + θ)
    (k.1 * m + k.2 * n)]
  congr 1
  simp only [dot, dual, period, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem char_neg_eq (k : Index) (u : P) :
    char (-k) u = (tw k 0 (period u) : ℝ) + (tw k (π / 2) (period u) : ℝ) * Complex.I := by
  rw [tw_period, tw_period, cos_add_pi_div_two, add_zero, char, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : 2 * π * ((((-k).1 : ℤ) : ℝ) * u.1 + (((-k).2 : ℤ) : ℝ) * u.2) =
      -(2 * π * (k.1 * u.1 + k.2 * u.2)) := by
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
  rw [e, cos_neg, sin_neg]

theorem hasSum_avg {f : Index → P → ℝ} {F : P → ℝ} (h : ∀ p, HasSum (fun k => f k p) (F p)) (p : P) :
    HasSum (fun k => avg (f k) p) (avg F p) := by
  unfold avg
  exact (((((h _).add (h _)).add (h _)).add (h _)).add (h _)).add (h _) |>.div_const 6

variable {q : ℝ → V → V → ℝ} {t : ℝ}

/-- Torus Fourier coefficients of a folded row of the kernel. -/
theorem coef_real (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {x : V} (hx : x ∈ tri)
    (k : Index) (θ : ℝ) :
    ∫ u in Set.Icc (0 : P) (1, 1), tw k θ (period u) * q t x (embed (fold (period u))) =
      mult t k * avg (tw k θ) (embed.symm x) := by
  have hH : Continuous fun p => q t x (embed (fold p)) :=
    (hq.continuousOn_section ht hx).comp_continuous (embed.continuous.comp continuous_fold)
      fun p => embed_mem_tri.2 (fold_mem p)
  have hc : Continuous fun p => tw k θ p * q t x (embed (fold p)) :=
    (contDiff_wave _ _ θ).continuous.mul hH
  have h := integral_torus_eq_tri (F := fun p => tw k θ p * q t x (embed (fold p)))
    (fun m n p => by simp only [tw_periodic k θ m n p, fold_period m n p])
    (hc.continuousOn.integrableOn_compact isCompact_hexP)
  rw [h, mult, ← heatOp_avg_tw hq ht hx k θ]
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy
  rw [avg_mul_of_invariant (H := fun p => q t x (embed (fold p)))
    (fun p => by rw [fold_S]) (fun p => by rw [fold_T]), fold_of_mem hy,
    ContinuousLinearEquiv.apply_symm_apply, mul_comm]

/-- **Reflected diffusion on the triangle is the folded torus diffusion.** The identity holds for
every heat kernel in the sense of `Body.IsHeatKernel` and up to the boundary in both variables. -/
theorem heatKernel_eq (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {x y : V} (hx : x ∈ tri)
    (hy : y ∈ tri) :
    q t x y = avg (fun p => kernel t (p - embed.symm y)) (embed.symm x) := by
  set X := embed.symm x with hX
  set Y := embed.symm y with hY
  have hHp : Continuous fun p => q t x (embed (fold p)) :=
    (hq.continuousOn_section ht hx).comp_continuous (embed.continuous.comp continuous_fold)
      fun p => embed_mem_tri.2 (fold_mem p)
  have hH : Continuous fun u => q t x (embed (fold (period u))) := hHp.comp periodEquiv.continuous
  let c : Index → ℂ := fun k => ((mult t k * avg (tw k 0) X : ℝ) : ℂ) +
    ((mult t k * avg (tw k (π / 2)) X : ℝ) : ℂ) * Complex.I
  have hcoef (k : Index) : ∫ u in Set.Icc (0 : P) (1, 1),
      char (-k) u * ((q t x (embed (fold (period u))) : ℝ) : ℂ) = c k := by
    have hint (θ : ℝ) : IntegrableOn
        (fun u => tw k θ (period u) * q t x (embed (fold (period u)))) (Set.Icc (0 : P) (1, 1)) :=
      ((((contDiff_wave _ _ θ).continuous.comp periodEquiv.continuous).mul hH).continuousOn).integrableOn_compact
        isCompact_Icc
    have e (u : P) : char (-k) u * ((q t x (embed (fold (period u))) : ℝ) : ℂ) =
        ((tw k 0 (period u) * q t x (embed (fold (period u))) : ℝ) : ℂ) +
        ((tw k (π / 2) (period u) * q t x (embed (fold (period u))) : ℝ) : ℂ) * Complex.I := by
      rw [char_neg_eq]; push_cast; ring
    simp only [e]
    have i₀ : Integrable (fun u => ((tw k 0 (period u) * q t x (embed (fold (period u))) : ℝ) : ℂ))
        (volume.restrict (Set.Icc (0 : P) (1, 1))) := (hint 0).ofReal
    have i₁ : Integrable (fun u =>
        ((tw k (π / 2) (period u) * q t x (embed (fold (period u))) : ℝ) : ℂ))
        (volume.restrict (Set.Icc (0 : P) (1, 1))) := (hint (π / 2)).ofReal
    rw [integral_add i₀ (i₁.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, coef_real hq ht hx, coef_real hq ht hx]
  have hs : Summable c := by
    refine ((summable_mult ht).mul_left 2).of_norm_bounded fun k => ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_mul, norm_mul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mult_pos t k)]
    have h1 := mul_le_mul_of_nonneg_left (abs_avg_tw_le k 0 X) (mult_pos t k).le
    have h2 := mul_le_mul_of_nonneg_left (abs_avg_tw_le k (π / 2) X) (mult_pos t k).le
    linarith
  have hsum := fourier_inversion hH (fun m n u => by
    rw [period_add, fold_period m n]) hcoef hs (periodEquiv.symm Y)
  have hYu : period (periodEquiv.symm Y) = Y := periodEquiv.apply_symm_apply Y
  have hval : embed (fold (period (periodEquiv.symm Y))) = y := by
    rw [hYu, fold_of_mem hy]
    exact embed.apply_symm_apply y
  rw [hval] at hsum
  have hre := Complex.hasSum_re hsum
  rw [Complex.ofReal_re] at hre
  refine hre.unique ?_
  have h3 := hasSum_avg (f := fun k p => mode t (p - Y) k)
    (F := fun p => kernel t (p - Y)) (fun p => (summable_mode ht (p - Y)).hasSum) X
  refine h3.congr_fun fun k => ?_
  have hψ : 2 * π * ((k.1 : ℝ) * (periodEquiv.symm Y).1 + k.2 * (periodEquiv.symm Y).2) =
      2 * π * dot (dual k.1 k.2) Y := by
    rw [← (dualFormula k.1 k.2 (periodEquiv.symm Y) 0).1, hYu]
  have hm (p : P) : mode t (p - Y) k = mult t k *
      (tw k 0 p * cos (2 * π * dot (dual k.1 k.2) Y) -
        tw k (π / 2) p * sin (2 * π * dot (dual k.1 k.2) Y)) := by
    rw [tw_apply, tw_apply, cos_add_pi_div_two, add_zero, mode, mult]
    have e : 2 * π * dot (dual k.1 k.2) (p - Y) =
        2 * π * dot (dual k.1 k.2) p - 2 * π * dot (dual k.1 k.2) Y := by
      simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e, cos_sub]; ring
  have hcr : (c k * char k (periodEquiv.symm Y)).re = mult t k *
      (avg (tw k 0) X * cos (2 * π * dot (dual k.1 k.2) Y) -
        avg (tw k (π / 2)) X * sin (2 * π * dot (dual k.1 k.2) Y)) := by
    rw [char, hψ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [c, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hcr]
  simp only [hm, avg]
  ring

theorem exists_heatKernel : ∃ q, Body.IsHeatKernel tri speed q ∧ Contract.KernelProperties tri q :=
  NeumannKernel.exists_heatKernel isCompact_tri convex_tri nonempty_interior_tri isPosDef_speed

/-- From the vertex `0` the density is the torus density. -/
theorem heatKernel_vertex (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {y : V} (hy : y ∈ tri) :
    q t 0 y = kernel t (embed.symm y) := by
  rw [heatKernel_eq hq ht zero_mem_tri hy, map_zero, avg_kernel_comm]
  simp only [zero_sub, kernel_neg]
  exact (vertex t _).2

/-- **Equality of the TV distances at the vertex.** The right side is the TV distance of the torus
diffusion with respect to its probability area. -/
theorem tv_vertex (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    Body.tv tri q t 0 = tv (kernel t) := by
  have hc : Continuous fun p => |kernel t p - 1| / 2 :=
    (((continuous_kernel ht).sub continuous_const).abs).div_const 2
  have h := integral_torus_eq_tri (F := fun p => |kernel t p - 1| / 2)
    (fun m n p => by simp only [kernel_periodic t m n p])
    (hc.continuousOn.integrableOn_compact isCompact_hexP)
  rw [tv, h, Body.tv, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy
  rw [heatKernel_vertex hq ht hy]
  simp only [avg, invariantS, invariantT]
  ring

/-- **The vertex is a worst starting point.** Folding contracts TV and the torus distance does not
depend on the start. -/
theorem tv_le_vertex (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) {x : V} (hx : x ∈ tri) :
    Body.tv tri q t x ≤ Body.tv tri q t 0 := by
  have := Body.isProbabilityMeasure_vol isCompact_tri nonempty_interior_tri
  set X := embed.symm x with hX
  have hk := continuous_kernel ht
  have hc : Continuous fun p => |kernel t (X - p) - 1| / 2 := by fun_prop
  have hper : Periodic fun p => |kernel t (X - p) - 1| / 2 := fun m n p => by
    have e : X - (p + period ((m : ℝ), (n : ℝ))) = -(p - X + period ((m : ℝ), (n : ℝ))) := by abel
    have e' : X - p = -(p - X) := by abel
    dsimp only
    rw [e, e', kernel_neg, kernel_neg, kernel_periodic t m n]
  have h := integral_torus_eq_tri hper (hc.continuousOn.integrableOn_compact isCompact_hexP)
  have h1 : ∫ u in Set.Icc (0 : P) (1, 1), |kernel t (X - period u) - 1| / 2 = tv (kernel t) := by
    have h2 := integral_translate (F := fun p => |kernel t p - 1| / 2)
      (fun m n p => by simp only [kernel_periodic t m n p]) (-X)
    refine Eq.trans (integral_congr_ae (.of_forall fun u => ?_)) h2
    dsimp only
    rw [show X - period u = -(-X + period u) by abel, kernel_neg]
  rw [tv_vertex hq ht, ← h1, h, Body.tv, ← integral_const_mul]
  have hq1 := hq.continuousOn_section ht hx
  refine integral_mono_ae ?_ ?_ ?_
  · exact ((Body.memLp_of_continuousOn isCompact_tri nonempty_interior_tri
      (hq1.sub continuousOn_const).abs 1).integrable le_rfl).const_mul _
  · exact (Body.memLp_of_continuousOn isCompact_tri nonempty_interior_tri
      ((continuous_avg hc).comp embed.symm.continuous).continuousOn 1).integrable le_rfl
  · filter_upwards [Body.ae_mem_vol isCompact_tri] with y hy
    rw [heatKernel_eq hq ht hx hy, avg_kernel_comm]
    have h3 := contraction (fun r => kernel t (X - r) - 1) (embed.symm y)
    simp only [avg] at h3 ⊢
    rw [← hX]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h3
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_))
    · congr 2; ring
    · ring

theorem worstTV_eq (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    Body.worstTV tri q t = tv (kernel t) := by
  have : Nonempty tri := ⟨⟨0, zero_mem_tri⟩⟩
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · exact (tv_le_vertex hq ht x.2).trans_eq (tv_vertex hq ht)
  · rw [← tv_vertex hq ht]
    exact le_ciSup (f := fun x : tri => Body.tv tri q t x)
      ⟨_, by rintro _ ⟨x, rfl⟩; exact tv_le_vertex hq ht x.2⟩ ⟨0, zero_mem_tri⟩

/-- **The integral of the appendix**, with both members of each pair of frequencies. -/
theorem worstTV_eq_integral (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    Body.worstTV tri q t = ∫ p in Set.Icc (0 : P) (1, 1),
      |(∑' k : Index, exp (-2 * π ^ 2 * t * Q k.1 k.2) *
        cos (2 * π * (k.1 * p.1 + k.2 * p.2))) - 1| / 2 :=
  (worstTV_eq hq ht).trans (vertexIntegral t).2

/-- One representative of each pair `{k, -k}` of nonzero frequencies. -/
def Half : Set Index := {k | 0 < k.1 ∨ (k.1 = 0 ∧ 0 < k.2)}

/-- The series over all frequencies is one plus twice the series over the pairs. -/
theorem tsum_eq_half (ht : 0 < t) (p : P) :
    ∑' k : Index, exp (-2 * π ^ 2 * t * Q k.1 k.2) * cos (2 * π * (k.1 * p.1 + k.2 * p.2)) =
      1 + 2 * ∑' k : Half, exp (-2 * π ^ 2 * t * Q (k : Index).1 (k : Index).2) *
        cos (2 * π * ((k : Index).1 * p.1 + (k : Index).2 * p.2)) := by
  set f : Index → ℝ := fun k =>
    exp (-2 * π ^ 2 * t * Q k.1 k.2) * cos (2 * π * (k.1 * p.1 + k.2 * p.2)) with hf
  have hs : Summable f := by
    refine (summable_mult ht).of_norm_bounded fun k => ?_
    rw [hf, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have hneg (k : Index) : f (-k) = f k := by
    simp only [hf, Q, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [show 2 * π * (-(k.1 : ℝ) * p.1 + -(k.2 : ℝ) * p.2) =
      -(2 * π * (k.1 * p.1 + k.2 * p.2)) by ring, cos_neg]
    congr 2; ring
  have h0 : f 0 = 1 := by simp [hf, Q]
  have hdec (k : Index) : f k = Set.indicator {0} f k + (Half.indicator f k + Half.indicator f (-k)) := by
    by_cases h1 : k = 0
    · subst h1
      have : (0 : Index) ∉ Half := by simp [Half]
      simp [this]
    · have h1' : k ∉ ({0} : Set Index) := h1
      rw [indicator_of_notMem h1', zero_add]
      have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact h1 (Prod.ext h.1 h.2)
      by_cases h2 : k ∈ Half
      · have h3 : -k ∉ Half := by
          simp only [Half, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at h2 ⊢; omega
        rw [indicator_of_mem h2, indicator_of_notMem h3, add_zero]
      · have h3 : -k ∈ Half := by
          simp only [Half, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at h2 ⊢; omega
        rw [indicator_of_notMem h2, indicator_of_mem h3, zero_add, hneg]
  have s1 : Summable (Half.indicator f) := hs.indicator _
  have s2 : Summable fun k => Half.indicator f (-k) := (Equiv.neg Index).summable_iff.2 s1
  have s3 : Summable (Set.indicator {0} f) := hs.indicator _
  have e2 : ∑' k, Half.indicator f (-k) = ∑' k, Half.indicator f k :=
    (Equiv.neg Index).tsum_eq (Half.indicator f)
  have e3 : ∑' k, Set.indicator {0} f k = 1 := by
    rw [tsum_eq_single 0 fun k hk => indicator_of_notMem hk _,
      indicator_of_mem (mem_singleton _), h0]
  calc ∑' k, f k = ∑' k, (Set.indicator {0} f k + (Half.indicator f k + Half.indicator f (-k))) :=
        tsum_congr hdec
    _ = 1 + (∑' k, Half.indicator f k + ∑' k, Half.indicator f k) := by
        rw [s3.tsum_add (s1.add s2), s1.tsum_add s2, e2, e3]
    _ = 1 + 2 * ∑' k : Half, f k := by rw [tsum_subtype Half f]; ring

/-- **The integral of the appendix** as displayed there: one term per opposite pair of nonzero
frequencies. The factor two of the pairs cancels the factor one half of TV. -/
theorem worstTV_eq_half (hq : Body.IsHeatKernel tri speed q) (ht : 0 < t) :
    Body.worstTV tri q t = ∫ p in Set.Icc (0 : P) (1, 1),
      |∑' k : Half, exp (-2 * π ^ 2 * t * Q (k : Index).1 (k : Index).2) *
        cos (2 * π * ((k : Index).1 * p.1 + (k : Index).2 * p.2))| := by
  rw [worstTV_eq_integral hq ht]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [tsum_eq_half ht, add_sub_cancel_left, abs_mul, abs_two]
  ring

end ReflectedFiber.TriangleFold
