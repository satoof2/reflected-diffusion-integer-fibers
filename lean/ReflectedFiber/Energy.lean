module

public import ReflectedFiber.Energy.Upper
public import ReflectedFiber.CompactContract
import ReflectedFiber.ColumnsContract
import ReflectedFiber.NeumannSobolev.Density

/-!
# The two energy inequalities

The statements of Energy in `Contracts`, for the matrix `C` of Theorem A.

* `energyLower`: `Contract.EnergyLower S C`.
* `energyUpper`: `Contract.EnergyUpper S C`.
* `exists_energyLimits`: both hold for one matrix, the effective matrix of Theorem A.
* `tendsto_energyForm_recovery`: the bilinear energies of the smooth recovery functions converge.
  The recovery is linear, so it applies to finitely many functions at once.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Cell
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Energy

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

/-- The finite matrices of Theorem A converge, in every chart. -/
theorem cellLimit {S : ScalingLimit F} (c : Chart S) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C) : CellLimit c C := tendsto_cellMatrix c Λ hC

/-- **Lower bound.** `u ∈ H¹(K)` and `E(u) ≤ liminf E_L(f_L)` for every weakly convergent sequence. -/
theorem energyLower (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) :
    Contract.EnergyLower S C := by
  intro f u hf J hJ
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hJ
  let S' := S.subseq φ hφ
  have hs : S'.Strong (fun k => f (φ k)) u :=
    Compact.strong_of_weak_of_energy (S := S') (Compact.Weak.subseq hf hφ) ⟨J, h⟩
  obtain ⟨c⟩ := nonempty_chart S'
  have hc : CellLimit c (C := (C : S'.V →L[ℝ] S'.V)) :=
    cellLimit_of_widthForm c hC.symm fun v => (tendsto_widthForm S Λ hC v).comp hφ.tendsto_atTop
  exact hc.lower hC.toIsPosDef hs (Frequently.of_forall h)

/-- **Recovery sequences.** -/
theorem energyUpper (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) :
    Contract.EnergyUpper S C := by
  obtain ⟨c⟩ := nonempty_chart S
  exact (cellLimit c Λ hC).upper (Neumann.smoothDense S.isCompact_body
    ((convex_K S).linear_preimage S.V.subtype) (polytope S).2)

/-- **The two energy inequalities**, with one matrix `C`. By `IsEffective.eq` it is unique. -/
theorem exists_energyLimits (Λ : BoundedLabels F) :
    ∃ C, IsEffective S Λ C ∧ Contract.EnergyLower S C ∧ Contract.EnergyUpper S C := by
  obtain ⟨C, hC⟩ := exists_isEffective S Λ
  exact ⟨C, hC, energyLower S Λ hC, energyUpper S Λ hC⟩

/-! ### The bilinear form -/

/-- The bilinear form `⟨f, L² (1 - P) g⟩_L`. -/
noncomputable def energyForm (F : FiberFamily D) (k : ℕ) (f g : F.State k → ℝ) : ℝ :=
  (F.scale k : ℝ) ^ 2 * F.inner k f (g - (F.P k).mulVec g)

theorem energyForm_self (k : ℕ) (f : F.State k → ℝ) : energyForm F k f f = F.energy k f := rfl

theorem inner_mulVec_comm (k : ℕ) (f g : F.State k → ℝ) :
    F.inner k f ((F.P k).mulVec g) = F.inner k g ((F.P k).mulVec f) := by
  simp only [FiberFamily.inner, Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  rw [show F.P k w z = F.P k z w from D.P_comm w z]
  ring

theorem energy_add (k : ℕ) (f g : F.State k → ℝ) :
    F.energy k (f + g) = F.energy k f + 2 * energyForm F k f g + F.energy k g := by
  have h := inner_mulVec_comm k f g
  have e (f g h : F.State k → ℝ) : F.inner k f (g - h) = F.inner k f g - F.inner k f h :=
    Compact.inner_sub_right F f g h
  have e1 (f g h : F.State k → ℝ) : F.inner k f (g + h) = F.inner k f g + F.inner k f h := by
    simp only [FiberFamily.inner, Pi.add_apply, mul_add, sum_add_distrib]
  have e2 (f g h : F.State k → ℝ) : F.inner k (f + g) h = F.inner k f h + F.inner k g h := by
    simp only [FiberFamily.inner, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  rw [energyForm, FiberFamily.energy, FiberFamily.energy, FiberFamily.energy, Matrix.mulVec_add]
  simp only [e, e1, e2]
  rw [Compact.inner_comm F g f, ← h]
  ring

/-- **Smooth recovery for several functions.** -/
theorem tendsto_energyForm_recovery {S : ScalingLimit F} {c : Chart S} {C : S.V →L[ℝ] S.V}
    (h : CellLimit c C) (hs : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) {g g' : S.V → ℝ}
    (hg : ContDiff ℝ 2 g) (hg' : ContDiff ℝ 2 g') (hc : HasCompactSupport g)
    (hc' : HasCompactSupport g') :
    Tendsto (fun k => energyForm F k (recovery c g k) (recovery c g' k)) atTop
      (𝓝 (Body.form S.body C (gradient g) (gradient g'))) := by
  have hd := hg.differentiable (by norm_num)
  have hd' := hg'.differentiable (by norm_num)
  have hadd : ContDiff ℝ 2 (g + g') := hg.add hg'
  have hcadd : HasCompactSupport (g + g') := hc.add hc'
  have h1 := (((h.recovery_energy hadd hcadd).sub (h.recovery_energy hg hc)).sub
    (h.recovery_energy hg' hc')).div_const 2
  convert h1 using 2 with k
  · have h2 : recovery c (g + g') k = recovery c g k + recovery c g' k :=
      funext fun z => recovery_add c hd hd' k z
    rw [h2, energy_add]
    ring
  · have hG := continuous_gradient (hg.of_le (by norm_num) : ContDiff ℝ 1 g)
    have hG' := continuous_gradient (hg'.of_le (by norm_num) : ContDiff ℝ 1 g')
    have i1 := integrable_of_continuous (S := S) (φ := fun x => ⟪C (gradient g x), gradient g x⟫)
      (by fun_prop)
    have i2 := integrable_of_continuous (S := S) (φ := fun x => ⟪C (gradient g x), gradient g' x⟫)
      (by fun_prop)
    have i12 : Integrable (fun x => ⟪C (gradient g x), gradient g x⟫ +
        2 * ⟪C (gradient g x), gradient g' x⟫) (Body.vol S.body) := i1.add (i2.const_mul 2)
    have i3 := integrable_of_continuous (S := S)
      (φ := fun x => ⟪C (gradient g' x), gradient g' x⟫) (by fun_prop)
    have e : Body.form S.body C (gradient (g + g')) (gradient (g + g')) =
        Body.form S.body C (gradient g) (gradient g) +
          2 * Body.form S.body C (gradient g) (gradient g') +
          Body.form S.body C (gradient g') (gradient g') := by
      simp only [Body.form]
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2),
        ← integral_add i12 i3]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have e1 : gradient (g + g') x = gradient g x + gradient g' x := by
        simp only [gradient, fderiv_add (hd x) (hd' x), map_add]
      have e2 : ⟪C (gradient g' x), gradient g x⟫ = ⟪C (gradient g x), gradient g' x⟫ :=
        (hs _ _).trans (real_inner_comm _ _)
      simp only [e1, map_add, inner_add_left, inner_add_right, e2]
      ring
    rw [e]
    ring

end ReflectedFiber.Energy
