module

public import ReflectedFiber.Contracts
import ReflectedFiber.Columns
import ReflectedFiber.Gaussian
import ReflectedFiber.Profile

/-!
# Decay at late times

The last paragraph of "Identification everywhere" in `paper/kernels.tex`. The kernel of the
limiting problem has a positive minimum at time one, so its distance to equilibrium contracts by a
fixed factor over blocks of length one (`Profile.worstTV_add_le`, used through
`Profile.strictProfile_body`). Smoothing over one more unit of time turns this into a bound that
holds at every pair of points.

The paper repeats the block argument for the walk. Here the walk needs only the maximum principle
`density_sub_one_le`: the uniform distance of the density to one does not increase with the number
of steps. Its smallness at one late time follows from the convergence at that time.
-/

public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Kernel

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- The uniform distance of the density to equilibrium does not increase. -/
theorem density_sub_one_le {k l r : ℕ} (hlr : l ≤ r) {B : ℝ}
    (hB : ∀ z w : F.State k, |F.density k l z w - 1| ≤ B) (z w : F.State k) :
    |F.density k r z w - 1| ≤ B := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hlr
  have e : F.density k (j + l) z w - 1 =
      ((F.P k ^ j).mulVec fun x => F.density k l x w - 1) z := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, mul_one, Finset.sum_sub_distrib,
      Gaussian.sum_P_pow, FiberFamily.density, pow_add, Matrix.mul_apply, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact Gaussian.abs_mulVec_le j (fun x => hB x w) z

/-- The limiting kernel tends to one uniformly in both endpoints. -/
theorem body_kernel_tail (S : ScalingLimit F) {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (h : Body.IsHeatKernel S.body C q) (hp : Contract.KernelProperties S.body q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T > 0, ∀ t ≥ T, ∀ x ∈ S.body, ∀ y ∈ S.body, |q t x y - 1| ≤ ε := by
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  have := Body.isProbabilityMeasure_vol hK hi
  obtain ⟨B, hB⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (Profile.continuousOn_kernel h one_pos)
  let A := |B| + 1
  have hA : 0 < A := by positivity
  have hBA (x : S.V) (hx : x ∈ S.body) (y : S.V) (hy : y ∈ S.body) : |q 1 x y| ≤ A :=
    (hB (x, y) ⟨hx, hy⟩).trans ((le_abs_self B).trans (lt_add_one _).le)
  have hlim := (Profile.strictProfile_body h hp).2.2
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hlim.eventually_lt_const (show 0 < ε / (2 * A) by positivity))
  refine ⟨max T 1 + 1, by positivity, fun t ht x hx y hy => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by ring⟩
  have hs : max T 1 ≤ s := by linarith
  have hs0 : 0 < s := one_pos.trans_le ((le_max_right _ _).trans hs)
  have c1 := h.continuousOn_section hs0 hx
  have c2 : ContinuousOn (fun w => q 1 w y) S.body :=
    (Profile.continuousOn_kernel h one_pos).comp (f := fun w => (w, y)) (by fun_prop)
      fun w hw => ⟨hw, hy⟩
  have i1 := Profile.integrable_of_continuousOn hK hi (c1.mul c2)
  have i2 := Profile.integrable_of_continuousOn hK hi c2
  have hmass : ∫ w, q 1 w y ∂Body.vol S.body = 1 := by
    refine Eq.trans (integral_congr_ae ?_) (hp.mass 1 one_pos y hy)
    filter_upwards [Body.ae_mem_vol hK] with w hw using hp.symm 1 one_pos w hw y hy
  have e : q (s + 1) x y - 1 = ∫ w, (q s x w - 1) * q 1 w y ∂Body.vol S.body := by
    rw [← hp.comp s hs0 1 one_pos x hx y hy]
    nth_rewrite 2 [← hmass]
    refine (integral_sub i1 i2).symm.trans (integral_congr_ae (.of_forall fun w => ?_))
    simp only [Pi.mul_apply]
    ring
  have hb : |q (s + 1) x y - 1| ≤ ∫ w, A * |q s x w - 1| ∂Body.vol S.body := by
    rw [e]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae
      (Profile.integrable_of_continuousOn hK hi ((c1.sub continuousOn_const).mul c2)).abs
      (Profile.integrable_of_continuousOn hK hi
        (continuousOn_const.mul (c1.sub continuousOn_const).abs)) ?_)
    filter_upwards [Body.ae_mem_vol hK] with w hw
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hBA w hw y hy) (abs_nonneg _)
  rw [integral_const_mul] at hb
  have h1 := Profile.tv_le_worstTV hK hi h hp hs0 hx
  have h2 := hT s ((le_max_left _ _).trans hs)
  rw [lt_div_iff₀ (by positivity)] at h2
  rw [Body.tv] at h1
  nlinarith

/-- From positive compact time intervals to all late times. -/
theorem kernelLimit_of_compact (S : ScalingLimit F) {C : S.V →L[ℝ] S.V}
    {q : ℝ → S.V → S.V → ℝ} (h : Body.IsHeatKernel S.body C q)
    (hp : Contract.KernelProperties S.body q)
    (hc : ∀ a > 0, ∀ b, ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc a b, ∀ z w : F.State k,
      |F.density k (F.clock k t) z w - q t (S.pos k z) (S.pos k w)| < ε) :
    KernelLimit S q := by
  intro b hb ε hε
  obtain ⟨T, hT, htail⟩ := body_kernel_tail S h hp (show 0 < ε / 4 by positivity)
  filter_upwards [hc b hb T ε hε, hc T hT T (ε / 4) (by positivity)] with k h1 h2 t ht z w
  rcases le_total t T with htT | htT
  · exact h1 t ⟨ht, htT⟩ z w
  · have hlate : |F.density k (F.clock k t) z w - 1| ≤ ε / 2 := by
      refine density_sub_one_le (Profile.clock_mono F k htT) (fun z w => ?_) z w
      have e1 := h2 T ⟨le_rfl, le_rfl⟩ z w
      have e2 := htail T le_rfl _ (S.pos_mem_body k z) _ (S.pos_mem_body k w)
      exact (abs_sub_le _ (q T (S.pos k z) (S.pos k w)) _).trans (by linarith)
    have e := htail t htT _ (S.pos_mem_body k z) _ (S.pos_mem_body k w)
    rw [abs_sub_comm] at e
    exact (abs_sub_le _ 1 _).trans_lt (by linarith)

end ReflectedFiber.Kernel
