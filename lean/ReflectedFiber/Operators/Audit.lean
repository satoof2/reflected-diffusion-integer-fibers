module

import ReflectedFiber.Operators
import ReflectedFiber.ColumnsContract

#check ReflectedFiber.Operators.discrete_clock
#check ReflectedFiber.Operators.fiber_discrete_clock
#check ReflectedFiber.Operators.resolvent_bounds
#check ReflectedFiber.Operators.resolvent_equation_bounds
#check ReflectedFiber.Operators.resolvent_bounded
#check ReflectedFiber.Operators.resolvent_minimum_of_strong
#check ReflectedFiber.Operators.strong_of_extractions
#check ReflectedFiber.Operators.strong_of_approx
#check ReflectedFiber.Operators.polynomial_limit
#check ReflectedFiber.Operators.functional_limit

#print axioms ReflectedFiber.Operators.discrete_clock
#print axioms ReflectedFiber.Operators.fiber_discrete_clock
#print axioms ReflectedFiber.Operators.resolvent_bounds
#print axioms ReflectedFiber.Operators.resolvent_equation_bounds
#print axioms ReflectedFiber.Operators.resolvent_bounded
#print axioms ReflectedFiber.Operators.resolvent_minimum_of_strong
#print axioms ReflectedFiber.Operators.strong_of_extractions
#print axioms ReflectedFiber.Operators.strong_of_approx
#print axioms ReflectedFiber.Operators.polynomial_limit
#print axioms ReflectedFiber.Operators.functional_limit

#check ReflectedFiber.Operators.resolvent_discrete_minimum
#check ReflectedFiber.Operators.ae_eq_res_of_weak
#check ReflectedFiber.Operators.ae_eq_res_of_minimum
#check ReflectedFiber.Operators.isEffective_subseq
#check ReflectedFiber.Operators.resolventLimit
#check ReflectedFiber.Operators.level_mem
#check ReflectedFiber.Operators.pow_mulVec_mode
#check ReflectedFiber.Operators.nsq_le_of_modes
#check ReflectedFiber.Operators.resolvent_spec
#check ReflectedFiber.Operators.aeval_resolvent_mode
#check ReflectedFiber.Operators.heatSymbol_inv
#check ReflectedFiber.Operators.abs_exp_sub_exp_le
#check ReflectedFiber.Operators.inner_aeval_res
#check ReflectedFiber.Operators.norm_sq_sub_le_of_coeff
#check ReflectedFiber.Operators.exists_spectrum_heat
#check ReflectedFiber.Operators.heat_ae_eq_heatOp
#check ReflectedFiber.Operators.continuousOn_heatOp_of_memLp
#check ReflectedFiber.Operators.spectral_limit
#check ReflectedFiber.Operators.heat_limit
#check ReflectedFiber.Operators.semigroupLimit_of_resolventLimit
#check ReflectedFiber.Operators.semigroupLimit
#check ReflectedFiber.Operators.Strong.tendsto_nsq_sub
#check ReflectedFiber.Operators.eventually_nsq_clock_sub_le
#check ReflectedFiber.Operators.uniform_of_semigroupLimit
#check ReflectedFiber.Operators.semigroup_uniform
#check ReflectedFiber.Operators.semigroup_moving
#check ReflectedFiber.Operators.semigroup_pairing

#print axioms ReflectedFiber.Operators.resolvent_discrete_minimum
#print axioms ReflectedFiber.Operators.ae_eq_res_of_weak
#print axioms ReflectedFiber.Operators.ae_eq_res_of_minimum
#print axioms ReflectedFiber.Operators.isEffective_subseq
#print axioms ReflectedFiber.Operators.resolventLimit
#print axioms ReflectedFiber.Operators.level_mem
#print axioms ReflectedFiber.Operators.pow_mulVec_mode
#print axioms ReflectedFiber.Operators.nsq_le_of_modes
#print axioms ReflectedFiber.Operators.resolvent_spec
#print axioms ReflectedFiber.Operators.aeval_resolvent_mode
#print axioms ReflectedFiber.Operators.heatSymbol_inv
#print axioms ReflectedFiber.Operators.abs_exp_sub_exp_le
#print axioms ReflectedFiber.Operators.inner_aeval_res
#print axioms ReflectedFiber.Operators.norm_sq_sub_le_of_coeff
#print axioms ReflectedFiber.Operators.exists_spectrum_heat
#print axioms ReflectedFiber.Operators.heat_ae_eq_heatOp
#print axioms ReflectedFiber.Operators.continuousOn_heatOp_of_memLp
#print axioms ReflectedFiber.Operators.spectral_limit
#print axioms ReflectedFiber.Operators.heat_limit
#print axioms ReflectedFiber.Operators.semigroupLimit_of_resolventLimit
#print axioms ReflectedFiber.Operators.semigroupLimit
#print axioms ReflectedFiber.Operators.Strong.tendsto_nsq_sub
#print axioms ReflectedFiber.Operators.eventually_nsq_clock_sub_le
#print axioms ReflectedFiber.Operators.uniform_of_semigroupLimit
#print axioms ReflectedFiber.Operators.semigroup_uniform
#print axioms ReflectedFiber.Operators.semigroup_moving
#print axioms ReflectedFiber.Operators.semigroup_pairing

/-! The conclusions for Kernel, from the data of Theorem A only. -/

open ReflectedFiber Filter

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- One matrix and one kernel satisfy every hypothesis, so the limits are not vacuous. -/
theorem ReflectedFiber.Operators.Audit.exists_limits (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ C q, IsEffective S Λ C ∧ Body.IsHeatKernel S.body C q ∧ Contract.ResolventLimit S C ∧
      Contract.SemigroupLimit S q := by
  obtain ⟨C, hC, -⟩ := Energy.exists_energyLimits S Λ
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body
    (Operators.convex_body S) (Columns.polytope S).2 hC.toIsPosDef
  exact ⟨C, q, hC, hq, Operators.resolventLimit S Λ hC, Operators.semigroupLimit S Λ hC hq⟩

/-- Uniformity on `[a, b]` with the rounding `⌊t L²⌋` written out. -/
example (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C)
    {q : ℝ → S.V → S.V → ℝ} (hq : Body.IsHeatKernel S.body C q) {f : ∀ k, F.State k → ℝ}
    {u : S.V → ℝ} (hf : S.Strong f u) {a b : ℝ} (ha : 0 < a) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t, a ≤ t → t ≤ b →
      (F.card k : ℝ)⁻¹ * ∑ z, ((F.P k ^ ⌊t * (F.scale k : ℝ) ^ 2⌋₊).mulVec (f k) z -
        ∫ y, q t (S.pos k z) y * u y ∂Body.vol S.body) ^ 2 < ε := by
  intro ε hε
  filter_upwards [Operators.semigroup_uniform S Λ hC hq hf (b := b) ha ε hε] with k hk t ht ht'
  have h := hk t ⟨ht, ht'⟩
  simp only [FiberFamily.inner, ← sq] at h
  exact h

#print axioms ReflectedFiber.Operators.Audit.exists_limits
