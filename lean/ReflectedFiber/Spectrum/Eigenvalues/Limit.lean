module

public import ReflectedFiber.NeumannSpectral

/-!
# Trial spaces of the limiting problem

Two consequences of the minimax theory of Neumann spectrum, stated for functions on a convex body and for
every `Body.IsSpectrum`. No walk appears here.

* `form_eigen_sum`: the energy of a combination of eigenfunctions of distinct ranks.
* `eigenvalue_le_of_orthonormal`: `i + 1` orthonormal functions whose combinations all have energy
  at most `M` times their squared norm force `β i ≤ M`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ReflectedFiber.Spectrum

section Abstract

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : Neumann.ClosedForm H V}
  {β : ℕ → ℝ} {e : ℕ → V}

theorem closedForm_eigen_sum (h : Q.IsSpectrum β e) {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Function.Injective r) (c : ι → ℝ) :
    Q.a (∑ j, c j • e (r j)) (∑ j, c j • e (r j)) = ∑ j, β (r j) * c j ^ 2 := by
  classical
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Q.symm, h.eigen, map_sum, _root_.inner_sum]
  simp only [map_smul, real_inner_smul_right, h.inner_eq, hr.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
  ring

end Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {β : ℕ → ℝ} {u : ℕ → V → ℝ}

/-- The energy of a combination of eigenfunctions, for any choice of its weak gradient. -/
theorem form_eigen_sum (hK : IsCompact K) (hc : Convex ℝ K) (hC : Body.IsPosDef C)
    (h : Body.IsSpectrum K C β u) {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (hr : Function.Injective r) (c : ι → ℝ) {G : V → V}
    (hG : Body.HasWeakGrad K (fun x => ∑ j, c j * u (r j) x) G) :
    Body.form K C G G = ∑ j, β (r j) * c j ^ 2 := by
  obtain ⟨e, he, heu⟩ := Neumann.exists_l2_of_isSpectrum hC h
  obtain ⟨v, hv, hv'⟩ := Neumann.exists_sobolev hG
  have hs : Neumann.incl K (∑ j, c j • e (r j)) =ᵐ[Body.vol K]
      fun x => ∑ j, c j * u (r j) x := by
    simp only [map_sum, map_smul]
    exact Neumann.coeFn_sum_smul _ c _ fun j => heu (r j)
  have hve : v = ∑ j, c j • e (r j) :=
    Neumann.incl_injective hc hK.measurableSet (Lp.ext (hv.trans hs.symm))
  rw [← closedForm_eigen_sum he hr c, ← hve, Neumann.reflectedForm_eq_form,
    Neumann.form_congr_ae hv' hv']

/-- **Lower trial space.** The gradient may depend on the coefficients. -/
theorem eigenvalue_le_of_orthonormal (hK : IsCompact K) (hc : Convex ℝ K) (hC : Body.IsPosDef C)
    (h : Body.IsSpectrum K C β u) {i : ℕ} {f : Fin (i + 1) → V → ℝ}
    (ho : ∀ a b, ∫ x, f a x * f b x ∂Body.vol K = if a = b then 1 else 0) {M : ℝ}
    (hM : ∀ c : Fin (i + 1) → ℝ, ∃ G, Body.HasWeakGrad K (fun x => ∑ j, c j * f j x) G ∧
      Body.form K C G G ≤ M * ∑ j, c j ^ 2) : β i ≤ M := by
  classical
  have hf (j : Fin (i + 1)) : ∃ G, Body.HasWeakGrad K (f j) G := by
    obtain ⟨G, hG, -⟩ := hM (Pi.single j 1)
    refine ⟨G, ?_⟩
    have e : (fun x => ∑ l, (Pi.single j 1 : Fin (i + 1) → ℝ) l * f l x) = f j := by
      funext x
      simp [Pi.single_apply]
    rwa [e] at hG
  choose G₀ hG₀ using hf
  obtain ⟨e, he, -⟩ := Neumann.exists_l2_of_isSpectrum hC h
  choose w hw _hw' using fun j => Neumann.exists_sobolev (hG₀ j)
  have hon : Orthonormal ℝ fun j => Neumann.incl K (w j) :=
    orthonormal_iff_ite.2 fun a b => (Neumann.inner_L2 (hw a) (hw b)).trans (ho a b)
  refine he.le_of_family (f := w) ?_ fun c => ?_
  · exact LinearIndependent.of_comp (Neumann.incl K : Neumann.sobolev K →ₗ[ℝ] Neumann.L2 K)
      hon.linearIndependent
  · obtain ⟨G, hG, hGM⟩ := hM c
    obtain ⟨v, hv, hv'⟩ := Neumann.exists_sobolev hG
    have hs : Neumann.incl K (∑ j, c j • w j) =ᵐ[Body.vol K] fun x => ∑ j, c j * f j x := by
      simp only [map_sum, map_smul]
      exact Neumann.coeFn_sum_smul _ c _ hw
    have hve : v = ∑ j, c j • w j :=
      Neumann.incl_injective hc hK.measurableSet (Lp.ext (hv.trans hs.symm))
    have hn : ‖Neumann.incl K (∑ j, c j • w j)‖ ^ 2 = ∑ j, c j ^ 2 := by
      simp only [map_sum, map_smul]
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum]
      simp [sq]
    have h1 : (Neumann.bodyForm K hC).a (∑ j, c j • w j) (∑ j, c j • w j) = Body.form K C G G := by
      rw [← hve, Neumann.reflectedForm_eq_form, Neumann.form_congr_ae hv' hv']
    rw [h1]
    exact hGM.trans_eq (congrArg _ hn.symm)

end ReflectedFiber.Spectrum
