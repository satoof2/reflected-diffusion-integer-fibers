module

public import ReflectedFiber.Operators.Basic
public import ReflectedFiber.Energy
public import ReflectedFiber.Operators.Continuum
import ReflectedFiber.ColumnsContract

/-!
# Strong convergence of the resolvents

`resolventLimit` proves `Contract.ResolventLimit S C` for the effective matrix `C` of Theorem A. The
compactness of Compact and the energy inequalities of Energy are applied along subsequences,
and the limit is identified by the uniqueness of the continuum minimizer.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Operators

open Compact Neumann

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-! ### Subsequences of the data of Theorem A -/

/-- The labels of Theorem A along a further subsequence. -/
def subseqLabels (Λ : BoundedLabels F) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    BoundedLabels (F.subseq φ hφ) where
  H := Λ.H
  bounded i hi := (Λ.bounded i hi).imp fun _ h k => h (φ k)
  diverging i hi := (Λ.diverging i hi).comp hφ.tendsto_atTop
  Y := Λ.Y
  shift := Λ.shift ∘ φ
  image_eq k := Λ.image_eq (φ k)

/-- The effective matrix does not change along a subsequence. -/
theorem isEffective_subseq {S : ScalingLimit F} {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    IsEffective (S.subseq φ hφ) (subseqLabels Λ φ hφ) C :=
  ⟨hC.toIsPosDef, hC.formula⟩

/-! ### The discrete minimum -/

/-- The solution of the discrete resolvent equation minimizes the discrete objective. -/
theorem resolvent_discrete_minimum {k : ℕ} {α : ℝ} (hα : 0 < α) {g f : F.State k → ℝ}
    (h : α • f + (F.scale k : ℝ) ^ 2 • (f - (F.P k).mulVec f) = g) (w : F.State k → ℝ) :
    F.energy k f + α * nsq F k f - 2 * F.inner k g f ≤
      F.energy k w + α * nsq F k w - 2 * F.inner k g w := by
  have hg (r : F.State k → ℝ) :
      F.inner k g r = α * F.inner k r f + Energy.energyForm F k r f := by
    rw [inner_comm F g r, ← h]
    simp only [FiberFamily.inner, Energy.energyForm, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ α,
      mul_left_comm _ ((F.scale k : ℝ) ^ 2), ← Finset.mul_sum]
  have h1 := Energy.energy_add (F := F) k (w - f) f
  rw [sub_add_cancel] at h1
  have h2 : nsq F k (w - f) = nsq F k w - 2 * F.inner k f w + nsq F k f := nsq_sub F w f
  have h3 : Energy.energyForm F k (w - f) f =
      Energy.energyForm F k w f - Energy.energyForm F k f f := by
    simp only [Energy.energyForm, FiberFamily.inner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub]
    ring
  have h4 := energy_nonneg F (w - f)
  have h5 := mul_nonneg hα.le (nsq_nonneg F (w - f))
  rw [h2, inner_comm F f w] at h5
  rw [h3] at h1
  rw [hg f, hg w]
  have h6 : Energy.energyForm F k f f = F.energy k f := rfl
  change F.energy k f + α * F.inner k f f - _ ≤ F.energy k w + α * F.inner k w w - _
  change 0 ≤ α * (F.inner k w w - 2 * F.inner k w f + F.inner k f f) at h5
  linarith

/-! ### Uniqueness of the continuum minimum -/

section Continuum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V}

/-- A solution of the weak resolvent equation is the resolvent of the reflected form. -/
theorem ae_eq_res_of_weak (hC : Body.IsPosDef C) {α : ℝ} (hα : 0 < α) {v u : V → ℝ} {G : V → V}
    (hv : MemLp v 2 (Body.vol K)) (hu : Body.HasWeakGrad K u G)
    (h : ∀ w Gw, Body.HasWeakGrad K w Gw → Body.form K C G Gw +
      α * ∫ x, u x * w x ∂Body.vol K = ∫ x, v x * w x ∂Body.vol K) :
    (bodyForm K hC).res α (hv.toLp v) =ᵐ[Body.vol K] u := by
  obtain ⟨p, hp, hp'⟩ := exists_sobolev hu
  have hsol : p = (bodyForm K hC).sol α (hv.toLp v) := ClosedForm.eq_sol hα fun w => by
    rw [reflectedForm_eq_form, form_congr_ae hp' .rfl]
    change _ + α * ⟪incl K p, incl K w⟫ = ⟪hv.toLp v, incl K w⟫
    have h1 : ⟪incl K p, incl K w⟫ = ∫ x, u x * incl K w x ∂Body.vol K := inner_L2 hp .rfl
    have h2 : ⟪(hv.toLp v : L2 K), incl K w⟫ = ∫ x, v x * incl K w x ∂Body.vol K :=
      inner_L2 hv.coeFn_toLp .rfl
    rw [h1]
    exact (h _ _ (hasWeakGrad_sobolev w)).trans h2.symm
  rw [ClosedForm.res_apply, ← hsol]
  exact hp

/-- A function whose objective does not exceed that of any competitor is the resolvent. -/
theorem ae_eq_res_of_minimum (hC : Body.IsPosDef C) {α : ℝ} (hα : 0 < α) {v u : V → ℝ}
    {G : V → V} (hv : MemLp v 2 (Body.vol K)) (hu : Body.HasWeakGrad K u G)
    (h : ∀ w Gw, Body.HasWeakGrad K w Gw →
      Body.form K C G G + α * (∫ x, u x ^ 2 ∂Body.vol K) - 2 * (∫ x, v x * u x ∂Body.vol K) ≤
      Body.form K C Gw Gw + α * (∫ x, w x ^ 2 ∂Body.vol K) -
        2 * (∫ x, v x * w x ∂Body.vol K)) :
    (bodyForm K hC).res α (hv.toLp v) =ᵐ[Body.vol K] u := by
  obtain ⟨p, hp, hp'⟩ := exists_sobolev hu
  let Q := bodyForm K hC
  let r := Q.sol α (hv.toLp v)
  have hmin := h _ _ (hasWeakGrad_sobolev r)
  have e1 : ‖incl K p‖ ^ 2 = ∫ x, u x ^ 2 ∂Body.vol K := norm_sq_L2 hp
  have e2 : ‖incl K r‖ ^ 2 = ∫ x, incl K r x ^ 2 ∂Body.vol K := norm_sq_L2 .rfl
  have e3 : ⟪(hv.toLp v : L2 K), incl K p⟫ = ∫ x, v x * u x ∂Body.vol K :=
    inner_L2 hv.coeFn_toLp hp
  have e4 : ⟪(hv.toLp v : L2 K), incl K r⟫ = ∫ x, v x * incl K r x ∂Body.vol K :=
    inner_L2 hv.coeFn_toLp .rfl
  have e5 : Q.a p p = Body.form K C G G :=
    (reflectedForm_eq_form hC.symm hC.pos p p).trans (form_congr_ae hp' hp')
  have e6 : Q.a r r = Body.form K C (grad K r) (grad K r) :=
    reflectedForm_eq_form hC.symm hC.pos r r
  have heq := ClosedForm.functional_eq (Q := Q) hα (hv.toLp v) p
  have hnon := Q.nonneg (p - r)
  change Q.a p p + α * ‖incl K p‖ ^ 2 - 2 * ⟪hv.toLp v, incl K p⟫ =
    (Q.a r r + α * ‖incl K r‖ ^ 2 - 2 * ⟪hv.toLp v, incl K r⟫) +
      (Q.a (p - r) (p - r) + α * ‖incl K p - incl K r‖ ^ 2) at heq
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6] at hmin
  have hsum : Q.a (p - r) (p - r) + α * ‖incl K p - incl K r‖ ^ 2 ≤ 0 :=
    (add_le_iff_nonpos_right _).1 (heq.ge.trans hmin)
  have hz : ‖incl K p - incl K r‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hα
  have he : incl K p = incl K r :=
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hz.antisymm (sq_nonneg _))))
  change incl K r =ᵐ[Body.vol K] u
  rw [← he]
  exact hp

end Continuum

/-! ### The limit -/

theorem convex_body (S : ScalingLimit F) : Convex ℝ S.body :=
  (Columns.convex_K S).linear_preimage S.V.subtype

/-- **Strong convergence of the resolvents**, `Contract.ResolventLimit`, for the effective matrix. -/
theorem resolventLimit (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) : Contract.ResolventLimit S C := by
  intro α hα g f v hg hf u G hu heq
  have hμ := Compact.measureLimit S
  obtain ⟨B, hB⟩ := resolvent_bounded hμ hα hg hf
  refine strong_of_extractions hμ hu.memLp
    ⟨B, fun k => (le_add_of_nonneg_right (energy_nonneg F (f k))).trans (hB k)⟩ fun φ hφ => ?_
  obtain ⟨ψ, hψ, u', hu'⟩ := energyCompact (S.subseq φ hφ) (fun k => f (φ k)) ⟨B, fun k => hB (φ k)⟩
  refine ⟨ψ, hψ, ?_⟩
  have hχ := hφ.comp hψ
  let S' := S.subseq (φ ∘ ψ) hχ
  have hs : S'.Strong (fun k => f (φ (ψ k))) u' := hu'
  have hC' := isEffective_subseq hC (φ ∘ ψ) hχ
  obtain ⟨G', hG', hmin⟩ := resolvent_minimum_of_strong (S := S')
    (measureLimit_subseq hμ hχ) (Energy.energyLower S' _ hC') (Energy.energyUpper S' _ hC')
    (α := α) (Strong.subseq hg hχ) hs
    (fun h h' => weakGrad_unique (convex_body S) S.isCompact_body.measurableSet h.memLp_grad
      h'.memLp_grad (fun φ hφ => h.integral_eq φ hφ.1 hφ.2 hφ.3)
      (fun φ hφ => h'.integral_eq φ hφ.1 hφ.2 hφ.3))
    (fun k w => resolvent_discrete_minimum hα (hf (φ (ψ k))) w)
  have h1 := ae_eq_res_of_weak hC.toIsPosDef hα hg.1 hu heq
  have h2 := ae_eq_res_of_minimum (K := S.body) hC.toIsPosDef hα hg.1 hG' hmin
  exact Strong.congr hs (h2.symm.trans h1)

end ReflectedFiber.Operators
