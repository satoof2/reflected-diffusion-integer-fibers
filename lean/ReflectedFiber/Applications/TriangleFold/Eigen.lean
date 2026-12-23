module

public import ReflectedFiber.NeumannKernel.Existence

/-!
# Heat kernels act on weak eigenfunctions by the exponential

`heatOp_eigen` holds for every heat kernel of a convex body in the sense of `Body.IsHeatKernel` and
at every point of the body, the boundary included.
-/

@[expose] public section

namespace ReflectedFiber.TriangleFold

open MeasureTheory Set ReflectedFiber.Neumann ReflectedFiber.NeumannKernel
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {K : Set W} {C : W →L[ℝ] W}

theorem heatOp_eigen (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hC : Body.IsPosDef C) {q : ℝ → W → W → ℝ} (hq : Body.IsHeatKernel K C q)
    {u : W → ℝ} {G : W → W} {β : ℝ} (hu : ContinuousOn u K) (hw : Body.HasWeakGrad K u G)
    (he : ∀ v Gv, Body.HasWeakGrad K v Gv →
      Body.form K C G Gv = β * ∫ x, u x * v x ∂Body.vol K)
    {t : ℝ} (ht : 0 < t) {x : W} (hx : x ∈ K) :
    Body.heatOp K q t u x = Real.exp (-β * t) * u x := by
  have hB : IsBody K := ⟨hK, hc, hi⟩
  have hS := smoothing_heat hB hC (smoothDense hK hc hi)
  have hT := l2Semigroup_heat hB hC
  have hq' := isHeatKernel_of_smoothing hB hC hS
  have e : Body.heatOp K q t u x =
      Body.heatOp K (kernel (reflectedForm K hC.symm hC.pos).heat) t u x := by
    refine integral_congr_ae ?_
    filter_upwards [Body.ae_mem_vol hK] with y hy
    rw [hq.eq hK hc hi hC hq' ht hx hy]
  rw [e]
  obtain ⟨w, h1, h2⟩ := exists_sobolev hw
  have hev (v : sobolev K) : (reflectedForm K hC.symm hC.pos).a w v =
      β * ⟪(reflectedForm K hC.symm hC.pos).ι w, (reflectedForm K hC.symm hC.pos).ι v⟫ := by
    have h3 := he _ _ (hasWeakGrad_sobolev v)
    have h4 : ⟪(reflectedForm K hC.symm hC.pos).ι w, (reflectedForm K hC.symm hC.pos).ι v⟫ =
        ∫ x, u x * incl K v x ∂Body.vol K := inner_L2 h1 .rfl
    rw [h4, ← h3, reflectedForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x hx
    rw [hx]
  have h5 := heat_of_eigenvector (Q := reflectedForm K hC.symm hC.pos)
    (denseRange_incl hc hK.measurableSet) hev ht
  have h6 := heatOp_kernel_ae hT hS hB ht h1
  have h7 : (fun x => Body.heatOp K (kernel (reflectedForm K hC.symm hC.pos).heat) t u x) =ᵐ[Body.vol K]
      fun x => Real.exp (-β * t) * u x := by
    have h8 : (reflectedForm K hC.symm hC.pos).heat t (incl K w) =
        Real.exp (-β * t) • incl K w := h5
    rw [h8] at h6
    filter_upwards [h6, h1, Lp.coeFn_smul (Real.exp (-β * t)) (incl K w)] with x a b c
    rw [← a, c, Pi.smul_apply, smul_eq_mul, b]
  refine Body.eqOn_of_ae_eq_vol hK hc hi ?_ (continuousOn_const.mul hu) h7 hx
  exact (hq'.continuousOn_heatOp hK hi hu).comp (f := fun x => (t, x)) (by fun_prop)
    fun x hx => ⟨ht, hx⟩

end ReflectedFiber.TriangleFold
