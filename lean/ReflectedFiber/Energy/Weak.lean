module

public import ReflectedFiber.Neumann
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Weak gradients from a lower bound

The last step of the lower bound in "The two energy inequalities" of `paper/forms.tex`. If
`-2 ∫ u div (C η) - ∫ ⟪C η, η⟫ ≤ J` for all smooth fields `η` with compact support in the interior,
then `u` has a weak gradient in `L²` and its energy is at most `J` (`exists_weakGrad`). Membership in
`H¹(K)` is a conclusion. The proof represents the linear functional `η ↦ -∫ u div (C η)` in the
Hilbert space with the norm `∫ ⟪C η, η⟫`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Energy

/-- A linear functional bounded by `c ‖ι t‖` is represented by a vector of norm at most `c`. -/
theorem exists_riesz {T H : Type*} [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (l : T →ₗ[ℝ] ℝ) (ι : T →ₗ[ℝ] H) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, |l t| ≤ c * ‖ι t‖) : ∃ x : H, ‖x‖ ≤ c ∧ ∀ t, l t = ⟪x, ι t⟫ := by
  obtain ⟨s, hs⟩ := ι.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict ι)
  have hs' (y : LinearMap.range ι) : ι (s y) = y := congrArg Subtype.val (LinearMap.congr_fun hs y)
  let f : LinearMap.range ι →L[ℝ] ℝ := (l ∘ₗ s).mkContinuous c fun y => by
    have := h (s y)
    rwa [hs'] at this
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq _ f
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, fun t => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact LinearMap.mkContinuous_norm_le _ hc _
  · rw [InnerProductSpace.toDual_symm_apply]
    have h1 : g (ι t) = l (s (ι.rangeRestrict t)) := hg (ι.rangeRestrict t)
    have h2 := h (t - s (ι.rangeRestrict t))
    have h3 : ι (t - s (ι.rangeRestrict t)) = 0 := by
      rw [map_sub, hs']
      exact sub_self _
    rw [h3, norm_zero, mul_zero, map_sub] at h2
    rw [h1]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth vector fields with compact support in `U`. -/
def testFields (U : Set V) : Submodule ℝ (V → V) where
  carrier := {η | ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  add_mem' := fun {η η'} h h' => ⟨h.1.add h'.1, h.2.1.add h'.2.1,
    (tsupport_add η η').trans (union_subset h.2.2 h'.2.2)⟩
  smul_mem' := fun r η h => ⟨contDiff_const.smul h.1, h.2.1.smul_left (f := fun _ => r),
    (tsupport_smul_subset_right (fun _ => r) η).trans h.2.2⟩

/-- `div (C η)` in terms of the derivative of `η`. -/
noncomputable def divC (C : V →L[ℝ] V) (η : V → V) (x : V) : ℝ :=
  ∑ i, ⟪C (fderiv ℝ η x (stdOrthonormalBasis ℝ V i)), stdOrthonormalBasis ℝ V i⟫

theorem continuous_divC (C : V →L[ℝ] V) {η : V → V} (h : ContDiff ℝ 1 η) :
    Continuous (divC C η) := by
  have := h.continuous_fderiv one_ne_zero
  unfold divC
  fun_prop

theorem divC_add (C : V →L[ℝ] V) {η η' : V → V} (h : Differentiable ℝ η)
    (h' : Differentiable ℝ η') (x : V) : divC C (η + η') x = divC C η x + divC C η' x := by
  simp only [divC, fderiv_add (h x) (h' x), add_apply, map_add, inner_add_left,
    Finset.sum_add_distrib]

theorem divC_smul (C : V →L[ℝ] V) {η : V → V} (h : Differentiable ℝ η) (r : ℝ) (x : V) :
    divC C (r • η) x = r * divC C η x := by
  simp only [divC, fderiv_const_smul (h x), smul_apply, map_smul,
    real_inner_smul_left, Finset.mul_sum]

variable [MeasurableSpace V] [BorelSpace V] {K : Set V}

theorem exists_weakGrad (hK : IsCompact K) (hi : (interior K).Nonempty) {C : V →L[ℝ] V}
    (hC : Body.IsPosDef C) {u : V → ℝ} (hu : MemLp u 2 (Body.vol K)) {J : ℝ}
    (h : ∀ η ∈ testFields (interior K), 2 * -∫ x, u x * divC C η x ∂Body.vol K -
      ∫ x, ⟪C (η x), η x⟫ ∂Body.vol K ≤ J) :
    ∃ G, Body.HasWeakGrad K u G ∧ Body.form K C G G ≤ J := by
  have := Body.isProbabilityMeasure_vol hK hi
  obtain ⟨e, he, -, hsq⟩ := Neumann.exists_sqrt hC.symm hC.pos
  have he' (v w : V) : ⟪e.symm v, w⟫ = ⟪v, e.symm w⟫ := by
    rw [← e.apply_symm_apply w, e.symm_apply_apply, ← he, e.apply_symm_apply]
  have cont (η : testFields (interior K)) : ContDiff ℝ ∞ η.1 := η.2.1
  have diff (η : testFields (interior K)) : Differentiable ℝ η.1 := (cont η).differentiable (by simp)
  have hL (η : testFields (interior K)) : MemLp (fun x => e (η.1 x)) 2 (Body.vol K) := by
    have h1 : MemLp (fun x => ‖e (η.1 x)‖) 2 (Body.vol K) := Body.memLp_of_continuousOn hK hi
      ((e.continuous.comp (cont η).continuous).norm.continuousOn) 2
    exact (memLp_norm_iff (e.continuous.comp (cont η).continuous).aestronglyMeasurable).1 h1
  have hdiv (η : testFields (interior K)) : MemLp (divC C η.1) 2 (Body.vol K) :=
    Body.memLp_of_continuousOn hK hi
      (continuous_divC C ((cont η).of_le (by simp))).continuousOn 2
  have hint (η : testFields (interior K)) : Integrable (fun x => u x * divC C η.1 x) (Body.vol K) :=
    hu.integrable_mul (hdiv η)
  let l : testFields (interior K) →ₗ[ℝ] ℝ :=
    { toFun := fun η => -∫ x, u x * divC C η.1 x ∂Body.vol K
      map_add' := fun η η' => by
        rw [← neg_add, ← integral_add (hint η) (hint η')]
        congr 1
        exact integral_congr_ae (.of_forall fun x => by
          simp only [Submodule.coe_add]
          rw [divC_add C (diff η) (diff η')]; ring)
      map_smul' := fun r η => by
        rw [RingHom.id_apply, smul_eq_mul, mul_neg, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (.of_forall fun x => by
          simp only [Submodule.coe_smul]
          rw [divC_smul C (diff η)]; ring) }
  let ι : testFields (interior K) →ₗ[ℝ] Lp V 2 (Body.vol K) :=
    { toFun := fun η => (hL η).toLp _
      map_add' := fun η η' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp)
      map_smul' := fun r η => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp) }
  have hι (η : testFields (interior K)) :
      ∫ x, ⟪C (η.1 x), η.1 x⟫ ∂Body.vol K = ‖ι η‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL η).coeFn_toLp] with x hx
    change _ = ⟪(hL η).toLp _ x, (hL η).toLp _ x⟫
    rw [hx, ← hsq, he]
  have hJ : 0 ≤ J := by
    have := h 0 (Submodule.zero_mem _)
    simpa [divC] using this
  have hb (η : testFields (interior K)) : |l η| ≤ √J * ‖ι η‖ := by
    have h1 (a : ℝ) : 2 * (a * l η) - a ^ 2 * ‖ι η‖ ^ 2 ≤ J := by
      have h2 := h (a • η : testFields (interior K)) (a • η).2
      rw [hι (a • η), map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2
      have h3 : -∫ x, u x * divC C (a • η : testFields (interior K)).1 x ∂Body.vol K = a * l η :=
        l.map_smul a η
      rwa [h3] at h2
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hJ]
    rcases (sq_nonneg ‖ι η‖).eq_or_lt with h0 | h0
    · rw [← h0] at h1 ⊢
      by_contra! hne
      have hne : 0 < l η ^ 2 := by simpa using hne
      have h2 := h1 ((J + 1) / l η)
      rw [div_mul_cancel₀ _ (fun h => by simp [h] at hne)] at h2
      linarith
    · have h2 := h1 (l η / ‖ι η‖ ^ 2)
      have h3 : 2 * (l η / ‖ι η‖ ^ 2 * l η) - (l η / ‖ι η‖ ^ 2) ^ 2 * ‖ι η‖ ^ 2 =
          l η ^ 2 / ‖ι η‖ ^ 2 := by
        field_simp
        ring
      rwa [h3, div_le_iff₀ h0] at h2
  obtain ⟨g, hg, hrep⟩ := exists_riesz l ι (Real.sqrt_nonneg J) hb
  have hgL : MemLp g 2 (Body.vol K) := Lp.memLp g
  refine ⟨fun x => e.symm (g x), ⟨hu,
    (e.symm : V →L[ℝ] V).comp_memLp' hgL, fun φ h1 h2 h3 w => ?_⟩, ?_⟩
  · let v := e.symm (e.symm w)
    have hv : C v = w := by rw [← hsq]; simp [v]
    have hη : (fun x => φ x • v) ∈ testFields (interior K) :=
      ⟨h1.smul contDiff_const, h2.smul_right, (tsupport_smul_subset_left φ _).trans h3⟩
    have h4 := hrep ⟨_, hη⟩
    have h5 : l ⟨_, hη⟩ = -∫ x, u x * fderiv ℝ φ x w ∂Body.vol K := by
      change -∫ x, u x * divC C (fun x => φ x • v) x ∂Body.vol K = _
      congr 1
      refine integral_congr_ae (.of_forall fun x => ?_)
      have h6 : fderiv ℝ (fun x => φ x • v) x = (fderiv ℝ φ x).smulRight v :=
        fderiv_smul_const ((h1.differentiable (by simp)) x) v
      have h7 : divC C (fun x => φ x • v) x = fderiv ℝ φ x w := by
        simp only [divC, h6, ContinuousLinearMap.smulRight_apply, map_smul, hv,
          real_inner_smul_left]
        conv_rhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr w, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm, mul_comm]
      simp only [h7]
    have h8 : ⟪g, ι ⟨_, hη⟩⟫ = ∫ x, φ x * ⟪e.symm (g x), w⟫ ∂Body.vol K := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL ⟨_, hη⟩).coeFn_toLp] with x hx
      change ⟪g x, (hL ⟨_, hη⟩).toLp _ x⟫ = _
      rw [hx]
      simp only [v, map_smul, e.apply_symm_apply, real_inner_smul_right, he']
    rw [h5, h8] at h4
    rw [← h4, neg_neg]
  · have h1 : Body.form K C (fun x => e.symm (g x)) (fun x => e.symm (g x)) = ‖g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, Body.form]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change ⟪C (e.symm (g x)), e.symm (g x)⟫ = ⟪g x, g x⟫
      rw [← hsq, e.apply_symm_apply, he, e.apply_symm_apply]
    rw [h1]
    calc ‖g‖ ^ 2 ≤ √J ^ 2 := by gcongr
      _ = J := Real.sq_sqrt hJ

end ReflectedFiber.Energy
