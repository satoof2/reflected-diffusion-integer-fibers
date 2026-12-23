import ReflectedFiber.Kernel
import ReflectedFiber.Cell
import ReflectedFiber.NeumannKernel.Existence

/-!
# Mixing times at two fixed accuracies: no cutoff

This file proves the statement of Chapter 6 (`paper/consequences.tex`, "What the spectral statement
measures") that there is no worst-case cutoff along a fixed limiting problem of positive dimension:
the ratio of the mixing times at two distinct fixed accuracies converges to the ratio of two
distinct positive numbers.

* `noCutoff`: `Contract.NoCutoff` for the matrix of Theorem A and every heat kernel of the limiting
  problem. `exists_noCutoff` adds the existence of both.
* `one_lt_ratio`: the limit of the ratio is larger than one.
* `eventually_mixTime_pos`: the discrete mixing times in the denominator are eventually positive, so
  the convention `x / 0 = 0` plays no role in the limit.
* `not_tendsto_one`: the ratio does not tend to one along any sequence of indices tending to
  infinity. This is the absence of cutoff in the usual sense.

The kernel limit is `Kernel.kernelLimit`, the strict crossing and the convergence at
fixed accuracy are `Profile.strictProfile_body` and `Profile.fixedPrecision`. The spectral
limits and the uniformity down to accuracy zero are not used.
-/

open Filter Set Topology

namespace ReflectedFiber.NoCutoff

open Body Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} {ε ε' : ℝ}

/-! ### From the kernel limit -/

section KernelLimit

/-- The limiting mixing time is positive, and the limiting worst distance equals `ε` there. -/
theorem mixTime_spec (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q) (h0 : 0 < ε)
    (h1 : ε < 1) :
    0 < Body.mixTime S.body q ε ∧ Body.worstTV S.body q (Body.mixTime S.body q ε) = ε :=
  Profile.mixTime_spec (Profile.continuousOn_worstTV S.isCompact_body
    (Columns.interior_nonempty S) h) (Profile.strictProfile_body h hp) ⟨h0, h1⟩

/-- The limiting mixing time is strictly decreasing in the accuracy. -/
theorem mixTime_lt (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q) (h0 : 0 < ε)
    (h1 : ε < ε') (h2 : ε' < 1) : Body.mixTime S.body q ε' < Body.mixTime S.body q ε := by
  obtain ⟨a, b⟩ := mixTime_spec h hp h0 (h1.trans h2)
  obtain ⟨a', b'⟩ := mixTime_spec h hp (h0.trans h1) h2
  have key : Body.worstTV S.body q (Body.mixTime S.body q ε) <
      Body.worstTV S.body q (Body.mixTime S.body q ε') := by rwa [b, b']
  exact ((Profile.strictProfile_body h hp).1.lt_iff_gt a a').1 key

/-- At one fixed accuracy, `T_L(ε) / L²` converges to the limiting mixing time. -/
theorem tendsto_mixTime (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hk : KernelLimit S q) (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
      (𝓝 (Body.mixTime S.body q ε)) := by
  have hτ := (mixTime_spec h hp h0 h1).1
  have hr : Tendsto (fun k => (F.mixTime k ε : ℝ) /
      ((F.scale k : ℝ) ^ 2 * Body.mixTime S.body q ε)) atTop (𝓝 1) :=
    Metric.tendsto_nhds.2 fun η hη =>
      (Profile.fixedPrecision h hp hk ε ε h0 le_rfl h1 η hη).mono fun k hk => by
        rw [Real.dist_eq]
        exact hk ε le_rfl le_rfl
  have := hr.mul_const (Body.mixTime S.body q ε)
  rw [one_mul] at this
  refine this.congr fun k => ?_
  rw [← div_div, div_mul_cancel₀ _ hτ.ne']

/-- The discrete mixing time at a fixed accuracy is eventually positive. -/
theorem eventually_mixTime_pos_of (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hk : KernelLimit S q) (h0 : 0 < ε) (h1 : ε < 1) : ∀ᶠ k in atTop, 0 < F.mixTime k ε := by
  filter_upwards [(tendsto_mixTime h hp hk h0 h1).eventually_const_lt (mixTime_spec h hp h0 h1).1]
    with k hk
  refine Nat.pos_of_ne_zero fun e => ?_
  simp [e] at hk

/-- **No cutoff**, from the kernel limit. -/
theorem noCutoff_of (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hk : KernelLimit S q) : NoCutoff S q := by
  intro ε ε' h0 h1 h2
  have hτ := (mixTime_spec h hp (h0.trans h1) h2).1
  refine ⟨hτ, mixTime_lt h hp h0 h1 h2, ?_⟩
  refine ((tendsto_mixTime h hp hk h0 (h1.trans h2)).div
    (tendsto_mixTime h hp hk (h0.trans h1) h2) hτ.ne').congr fun k => ?_
  exact div_div_div_cancel_right₀ (pow_pos (F.scale_cast_pos k) 2).ne' _ _

end KernelLimit

/-! ### For the matrix of Theorem A -/

section Effective

variable {Λ : BoundedLabels F}

theorem kernelProperties (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    KernelProperties S.body q :=
  NeumannKernel.kernelProperties_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef h

/-- **There is no worst-case cutoff.** For `0 < ε < ε' < 1` the limiting mixing times satisfy
`0 < τ(ε') < τ(ε)`, and `T_L(ε) / T_L(ε')` converges to `τ(ε) / τ(ε')`. -/
theorem noCutoff (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) : NoCutoff S q :=
  noCutoff_of h (kernelProperties hC h) (Kernel.kernelLimit S Λ hC h)

/-- The discrete mixing time at a fixed accuracy is eventually positive. -/
theorem eventually_mixTime_pos (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) (h0 : 0 < ε)
    (h1 : ε < 1) : ∀ᶠ k in atTop, 0 < F.mixTime k ε :=
  eventually_mixTime_pos_of h (kernelProperties hC h) (Kernel.kernelLimit S Λ hC h) h0 h1

/-- The limit of the ratio is larger than one. -/
theorem one_lt_ratio (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) (h0 : 0 < ε)
    (h1 : ε < ε') (h2 : ε' < 1) : 1 < Body.mixTime S.body q ε / Body.mixTime S.body q ε' :=
  have ⟨a, b, _⟩ := noCutoff hC h ε ε' h0 h1 h2
  (one_lt_div a).2 b

variable (S Λ)

/-- The limiting problem exists for all data of Chapter 4, and it has no cutoff. -/
theorem exists_noCutoff : ∃ C q, IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧ NoCutoff S q := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA S Λ
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef
  exact ⟨C, q, hC, hq, noCutoff hC hq⟩

include S Λ in
/-- The ratio of the mixing times at two fixed accuracies does not tend to one, not even along a
subsequence. -/
theorem not_tendsto_one (h0 : 0 < ε) (h1 : ε < ε') (h2 : ε' < 1) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    ¬ Tendsto (fun i => (F.mixTime (φ i) ε : ℝ) / F.mixTime (φ i) ε') atTop (𝓝 1) := by
  obtain ⟨C, q, hC, hq, hn⟩ := exists_noCutoff S Λ
  intro h
  exact (one_lt_ratio hC hq h0 h1 h2).ne
    (tendsto_nhds_unique h ((hn ε ε' h0 h1 h2).2.2.comp hφ))

end Effective

end ReflectedFiber.NoCutoff
