import ReflectedFiber.Applications.DesignHeat.Family
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The heat equation of the five-dimensional design polytope and a lower bound

`paper/special.tex`, Chapter "A five-dimensional design constant"; `paper/families.tex`, Chapter 13.

The walk is the half-lazy walk with the twenty quartic moves on the strength-two designs with four
binary factors and `N = 4 λ` runs. `designTime λ ε` is its worst-case mixing time (`hit_designTime`).

* `generator_speed`: the operator `div (speed5 ∇)` is `(32/5) Δ`.
* `kernel_limit`: on the clock `N²` the transition densities converge uniformly to the heat kernel of
  `(32/5) Δ` on `K5` with normal reflection, in the coordinates `y = Uᵀ v`.
* `profile_limit`: the worst distance converges, uniformly in time, to the maximum in the integral
  equation.
* `design_time`: the main statement. The integral equation at level `1/4` has exactly one positive
  solution `τ`, the mixing times divided by `N²` tend to `τ`, and `25 log 2 / 3024 ≤ τ`.
* `design_lower`: the displayed lower bound, without reference to the kernel.

Nothing is said about the starting point at which the maximum is attained. No starting value of `N` is
given.
-/

noncomputable section

namespace ReflectedFiber.DesignHeat

open Finset FiberMix FiberMix.Walsh Filter Topology Set
open scoped RealInnerProductSpace Gradient ContDiff Laplacian

/-! ### The mixing time of the designs -/

/-- The worst-case mixing time of the walk on the designs with `4 λ` runs, for `λ ≥ 2`. -/
def designTime (lam : ℕ) (ε : ℝ) : ℕ := if h : 2 ≤ lam then sliceTime (oaSlice lam h) ε else 0

theorem designTime_eq {lam : ℕ} (h : 2 ≤ lam) (ε : ℝ) :
    designTime lam ε = sliceTime (oaSlice lam h) ε := dite_eq_left h

/-- `designTime` is the first time at which the worst distance is at most `ε`. -/
theorem hit_designTime {lam : ℕ} (h : 2 ≤ lam) {ε : ℝ} (hε : 0 < ε) :
    Hit (oaSlice lam h).P ε (designTime lam ε) := by
  let S := fiber cell con (oaSlice lam h)
  have hS : 1 < S.card := SingleFiber.one_lt_card_ofSlice
    (D := MoveData.ofMoves (mat cell con (balanceMatrix 4)) (moves oaMoves cell con))
    (slice cell con (oaSlice lam h))
  have h1 := (S.hit_slice_P hS hε).2 rfl
  rw [designTime_eq h, ← mixTime_fiber cell con]
  exact ((modelEquiv cell con (oaSlice lam h)).hit_iff _ _).1 h1

theorem mixTime_eq_designTime (k : ℕ) (ε : ℝ) : family.mixTime k ε = designTime (k + 2) ε := by
  rw [mixTime_family, designTime_eq (by omega)]

/-! ### The generator -/

/-- **The generator** `div (speed5 ∇ f) = (32/5) Δ f` for `f` of class `C²`. -/
theorem generator_speed {f : E 5 → ℝ} (hf : ContDiff ℝ 2 f) (x : E 5) :
    Reflection.generator speed5 f x = 32 / 5 * Δ f x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiable (by norm_num) x
  have hg : DifferentiableAt ℝ (∇ f) x :=
    (InnerProductSpace.toDual ℝ (E 5)).symm.toContinuousLinearEquiv.differentiableAt.comp x hd
  have h2 : HasFDerivAt (fun y => speed5 (∇ f y)) (speed5.comp (fderiv ℝ (∇ f) x)) x :=
    speed5.hasFDerivAt.comp x hg.hasFDerivAt
  rw [Reflection.generator, Reflection.divergence_eq_sum, h2.fderiv,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  set b := stdOrthonormalBasis ℝ (E 5) i
  have h3 : HasFDerivAt (fun y => ⟪b, ∇ f y⟫) ((innerSL ℝ b).comp (fderiv ℝ (∇ f) x)) x :=
    (innerSL ℝ b).hasFDerivAt.comp x hg.hasFDerivAt
  have h4 : HasFDerivAt (fun y => fderiv ℝ f y b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x hd.hasFDerivAt
  have h5 : (fun y => ⟪b, ∇ f y⟫) = fun y => fderiv ℝ f y b := by
    funext y
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  rw [h5] at h3
  have h6 : ⟪b, fderiv ℝ (∇ f) x b⟫ = fderiv ℝ (fderiv ℝ f) x b b :=
    congrArg (fun L : E 5 →L[ℝ] ℝ => L b) (h3.unique h4)
  change ⟪b, speed5 (fderiv ℝ (∇ f) x b)⟫ = _
  rw [speed5_apply, real_inner_smul_right, h6]
  rfl

/-! ### Transport of the limiting diffusion -/

/-- The kernel on `K5` in the coordinates of the tables. -/
def pull (q : ℝ → E 5 → E 5 → ℝ) (t : ℝ) (v w : lim.V) : ℝ := q t (contrast v) (contrast w)

variable {q : ℝ → E 5 → E 5 → ℝ}

theorem isHeatKernel_pull (hq : Body.IsHeatKernel K5 speed5 q) {C : lim.V →L[ℝ] lim.V}
    (hC : IsEffective lim labels C) : Body.IsHeatKernel lim.body C (pull q) := by
  have h1 := Neumann.isHeatKernel_comp_chart contrast 0 contrast_speed hq
  rw [body_eq, ← effective_eq hC] at h1
  simp only [Neumann.chart_apply, zero_add] at h1
  exact h1

theorem worstTV_pull (hq : Body.IsHeatKernel K5 speed5 q) {t : ℝ} (ht : 0 < t) :
    Body.worstTV lim.body (pull q) t = maxTV q t := by
  rw [← worstTV_eq hq ht]
  let T := Neumann.chart contrast 0
  let e : lim.body ≃ K5 :=
    { toFun x := ⟨T x, (Set.ext_iff.1 body_eq (x : lim.V)).2 x.2⟩
      invFun y := ⟨T.symm y, by
        rw [← body_eq, Set.mem_preimage, Homeomorph.apply_symm_apply]; exact y.2⟩
      left_inv x := Subtype.ext (T.symm_apply_apply x)
      right_inv y := Subtype.ext (T.apply_symm_apply y) }
  refine e.iSup_congr fun x => ?_
  have h := Neumann.tv_comp_chart contrast 0 (K := K5) q t (x : lim.V)
  rw [body_eq] at h
  simp only [Neumann.chart_apply, zero_add] at h
  change Body.tv K5 q t (Neumann.chart contrast 0 x) = _
  rw [Neumann.chart_apply, zero_add]
  exact h.symm

/-! ### Convergence on the clock `N²` -/

/-- **The generator on the clock `N²` is `(32/5) Δ`**: for the heat kernel `q` of `(32/5) Δ` on `K5`
with normal reflection, the density of the walk after `⌊t N²⌋` proposals is close to `q t y y'`,
uniformly in the two states and in `t ≥ b` for each `b > 0`. Here `y`, `y'` are the contrast
coordinates of the scaled states, measured from the state nearest to the uniform proportions and moved
to the nearest point of the body, as in Theorem B. -/
theorem kernel_limit (hq : Body.IsHeatKernel K5 speed5 q) : KernelLimit lim (pull q) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim labels
  exact Kernel.kernelLimit lim labels hC (isHeatKernel_pull hq hC)

/-- **The worst distance converges to the maximum in the integral equation**, uniformly in time. -/
theorem profile_limit (hq : Body.IsHeatKernel K5 speed5 q) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t > 0,
    |family.worstTV k (family.clock k t) - maxTV q t| < ε := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim labels
  have h1 := isHeatKernel_pull hq hC
  have hp := NeumannKernel.kernelProperties_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef h1
  intro ε hε
  filter_upwards [Profile.profileLimit h1 hp (kernel_limit hq) ε hε] with k h t ht
  have h2 := h t ht
  rwa [worstTV_pull hq ht] at h2

/-- For each accuracy the mixing times divided by `N²` tend to the solution of the integral
equation at that level. -/
theorem tendsto_designTime (hq : Body.IsHeatKernel K5 speed5 q) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ τ, 0 < τ ∧ maxTV q τ = ε ∧ (∀ s, 0 < s → maxTV q s = ε → s = τ) ∧
      Tendsto (fun lam : ℕ => (designTime lam ε : ℝ) / (4 * lam : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim labels
  have h2 := isHeatKernel_pull hq hC
  have hp := NeumannKernel.kernelProperties_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef h2
  obtain ⟨a, b⟩ := NoCutoff.mixTime_spec h2 hp h0 h1
  rw [worstTV_pull hq a] at b
  refine ⟨_, a, b, fun s hs h => (existsUnique_time hq h0 h1).unique ⟨hs, h⟩ ⟨a, b⟩, ?_⟩
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine (NoCutoff.tendsto_mixTime h2 hp (kernel_limit hq) h0 h1).congr fun k => ?_
  rw [mixTime_eq_designTime, scale_family]

/-- **The leading mixing time of the four-factor designs.** Let `q` be the heat kernel of `(32/5) Δ`
on `K5` with normal reflection. Exactly one `τ > 0` satisfies

  `max_{a ∈ F} (1/3840) ∫_F ∑_{g ∈ G} |q τ a (g y) - 1| dν_F(y) = 1/4`,

the mixing times at accuracy `1/4` divided by `N²` tend to `τ`, and `τ ≥ 25 log 2 / 3024`. -/
theorem design_time (hq : Body.IsHeatKernel K5 speed5 q) :
    ∃ τ, (0 < τ ∧ IsGreatest (chamberTV q τ '' F5) (1 / 4)) ∧
      (∀ s, 0 < s → IsGreatest (chamberTV q s '' F5) (1 / 4) → s = τ) ∧
      Tendsto (fun lam : ℕ => (designTime lam (1 / 4) : ℝ) / (4 * lam : ℝ) ^ 2) atTop (𝓝 τ) ∧
      25 * Real.log 2 / 3024 ≤ τ := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := tendsto_designTime hq (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨τ, ⟨h1, h2 ▸ isGreatest_maxTV hq h1⟩, fun s hs h => h3 s hs ?_, h4, lower_bound hq h1 h2⟩
  exact h.csSup_eq

/-- **The explicit lower bound** `lim T_N(1/4) / N² ≥ 25 log 2 / 3024`. The limit exists. -/
theorem design_lower : ∃ τ, 25 * Real.log 2 / 3024 ≤ τ ∧
    Tendsto (fun lam : ℕ => (designTime lam (1 / 4) : ℝ) / (4 * lam : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨q, hq, -⟩ := exists_heatKernel
  obtain ⟨τ, -, -, h, h'⟩ := design_time hq
  exact ⟨τ, h', h⟩

/-- The same bound for the thresholds `Hit` of the walk on `Design 4 λ`. -/
theorem design_lower_hit {T : ℕ → ℕ}
    (hT : ∀ lam (h : 2 ≤ lam), Hit (oaSlice lam h).P (1 / 4) (T lam)) :
    ∃ τ, 25 * Real.log 2 / 3024 ≤ τ ∧
      Tendsto (fun lam : ℕ => (T lam : ℝ) / (4 * lam : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨τ, h, h'⟩ := design_lower
  refine ⟨τ, h, h'.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with lam hl
  rw [designTime_eq hl, sliceTime_eq_of_hit (hT lam hl)]

end ReflectedFiber.DesignHeat
