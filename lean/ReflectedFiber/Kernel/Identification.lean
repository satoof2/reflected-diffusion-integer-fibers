module

public import ReflectedFiber.Contracts
import ReflectedFiber.Columns
import ReflectedFiber.Compact
import ReflectedFiber.Profile
import Mathlib.Topology.TietzeExtension

/-!
# Identification of the extracted kernel

"Identification everywhere" in `paper/kernels.tex`. A kernel that is a uniform limit of the
discrete densities at one time and whose integral operator is the strong limit of the walk agrees
with the kernel of the limiting problem at every pair of points of the body, not only almost
everywhere.
-/

public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Kernel

open Body Contract

/-- Two functions continuous on the body with the same integrals against continuous functions
agree everywhere on the body. -/
theorem eqOn_of_integral_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {f g : V → ℝ} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K)
    (h : ∀ φ : V → ℝ, Continuous φ → ∫ x, f x * φ x ∂vol K = ∫ x, g x * φ x ∂vol K) :
    EqOn f g K := by
  have hd := hf.sub hg
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨fun x : K => f x - g x, continuousOn_iff_continuous_domRestrict.1 hd⟩
  have e : ∀ x ∈ K, G x = f x - g x := fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩
  have hGc : ContinuousOn G K := G.continuous.continuousOn
  have hz : ∫ x, (f x - g x) ^ 2 ∂vol K = 0 := by
    rw [← sub_eq_zero.2 (h G G.continuous)]
    refine Eq.trans ?_ (integral_sub (Profile.integrable_of_continuousOn hK hi (hf.mul hGc))
      (Profile.integrable_of_continuousOn hK hi (hg.mul hGc)))
    refine integral_congr_ae ((ae_mem_vol hK).mono fun x hx => ?_)
    simp only [e x hx]
    ring
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (memLp_of_continuousOn hK hi hd 2).integrable_sq).1 hz
  refine eqOn_of_ae_eq_vol hK hc hi hf hg ?_
  filter_upwards [h1] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- The walk acts through its density. -/
theorem mulVec_eq_average (k r : ℕ) (f : F.State k → ℝ) (z : F.State k) :
    (F.P k ^ r).mulVec f z = (F.card k : ℝ)⁻¹ * ∑ w, F.density k r z w * f w := by
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [FiberFamily.density, mul_assoc, inv_mul_cancel_left₀ hM]

/-- **Identification of a uniform limit of the densities at one positive time.** The number of
steps `r k` is arbitrary, and the strong limit is required for continuous data only. -/
theorem kernel_identification (S : ScalingLimit F) {C : S.V →L[ℝ] S.V}
    {q : ℝ → S.V → S.V → ℝ} (h : IsHeatKernel S.body C q) {t : ℝ} (ht : 0 < t) (r : ℕ → ℕ)
    (hs : ∀ f : S.V → ℝ, Continuous f →
      S.Strong (fun k => (F.P k ^ r k).mulVec fun z => f (S.pos k z)) (heatOp S.body q t f))
    {p : S.V × S.V → ℝ} (hp : ContinuousOn p (S.body ×ˢ S.body))
    (hlim : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
      |F.density k (r k) z w - p (S.pos k z, S.pos k w)| < ε) :
    ∀ x ∈ S.body, ∀ y ∈ S.body, p (x, y) = q t x y := by
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  have hcv := Profile.convex_body S
  have hμ := Compact.measureLimit S
  have := isProbabilityMeasure_vol hK hi
  have hsec (x : S.V) (hx : x ∈ S.body) : ContinuousOn (fun y => p (x, y)) S.body :=
    hp.comp (f := fun y => (x, y)) (by fun_prop) fun y hy => ⟨hx, hy⟩
  -- the two integral operators agree on continuous functions, at every point
  have key (f : S.V → ℝ) (hf : Continuous f) (x : S.V) (hx : x ∈ S.body) :
      ∫ y, p (x, y) * f y ∂vol S.body = ∫ y, q t x y * f y ∂vol S.body := by
    let u (x : S.V) : ℝ := ∫ y, p (x, y) * f y ∂vol S.body
    have hΦ : ContinuousOn (fun a : S.V × S.V => p a * f a.2) (S.body ×ˢ S.body) :=
      hp.mul (by fun_prop)
    have hu : ContinuousOn u S.body := by
      have h1 := Profile.continuousOn_integral hK hi
        (Φ := fun a : ℝ × S.V × S.V => p a.2 * f a.2.2)
        (hΦ.comp (f := fun a : ℝ × S.V × S.V => a.2) (by fun_prop) fun a ha => ha.2)
      exact h1.comp (f := fun x => ((1 : ℝ), x)) (by fun_prop) fun x hx => ⟨one_pos, hx⟩
    have hq : ContinuousOn (heatOp S.body q t f) S.body :=
      (h.continuousOn_heatOp hK hi hf.continuousOn).comp (f := fun x => (t, x)) (by fun_prop)
        fun x hx => ⟨ht, hx⟩
    obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    let A := |Bf| + 1
    have hA : 0 < A := by positivity
    have hfA (y : S.V) (hy : y ∈ S.body) : |f y| ≤ A :=
      (hBf y hy).trans ((le_abs_self Bf).trans (lt_add_one _).le)
    -- the walk is uniformly close to the operator with kernel `p`
    have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ z : F.State k,
        |(F.P k ^ r k).mulVec (fun z => f (S.pos k z)) z - u (S.pos k z)| ≤ ε := by
      filter_upwards [hlim (ε / (2 * A)) (by positivity),
        Profile.average_uniform hμ hi hΦ (ε / 2) (by positivity)] with k h1 h2 z
      have e1 := Profile.abs_average_sub_le (k := k)
        (a := fun w => F.density k (r k) z w * f (S.pos k w))
        (b := fun w => p (S.pos k z, S.pos k w) * f (S.pos k w)) (η := ε / 2) fun w => by
          rw [← sub_mul, abs_mul]
          calc _ ≤ ε / (2 * A) * A := mul_le_mul (h1 z w).le (hfA _ (S.pos_mem_body k w))
                (abs_nonneg _) (by positivity)
            _ = ε / 2 := by field_simp
      have e2 := h2 _ (S.pos_mem_body k z)
      rw [mulVec_eq_average]
      exact (abs_sub_le _ _ _).trans ((add_le_add e1 e2.le).trans_eq (add_halves ε))
    have hw := Compact.Strong.weak hμ (hs f hf)
    have hw' : S.Weak (fun k => (F.P k ^ r k).mulVec fun z => f (S.pos k z)) u := by
      refine ⟨memLp_of_continuousOn hK hi hu 2, hw.2.1, fun g hg => ?_⟩
      obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
      let A' := |Bg| + 1
      have hA' : 0 < A' := by positivity
      have hlim' := Profile.tendsto_average hμ (hu.mul hg.continuousOn)
      rw [Metric.tendsto_nhds] at hlim' ⊢
      intro ε hε
      filter_upwards [hlim' (ε / 2) (by positivity), hclose (ε / (2 * A')) (by positivity)]
        with k h1 h2
      have e1 := Profile.abs_average_sub_le (k := k)
        (a := fun z => (F.P k ^ r k).mulVec (fun z => f (S.pos k z)) z * g (S.pos k z))
        (b := fun z => u (S.pos k z) * g (S.pos k z)) (η := ε / 2) fun z => by
          rw [← sub_mul, abs_mul]
          calc _ ≤ ε / (2 * A') * A' := mul_le_mul (h2 z)
                ((hBg _ (S.pos_mem_body k z)).trans ((le_abs_self Bg).trans (lt_add_one _).le))
                (abs_nonneg _) (by positivity)
            _ = ε / 2 := by field_simp
      rw [Real.dist_eq] at h1 ⊢
      exact (abs_sub_le _ _ _).trans_lt
        ((add_lt_add_of_le_of_lt e1 h1).trans_eq (add_halves ε))
    exact eqOn_of_ae_eq_vol hK hcv hi hu hq (Compact.Weak.ae_eq hμ hw' hw) hx
  exact fun x hx => eqOn_of_integral_eq hK hcv hi (hsec x hx) (h.continuousOn_section ht hx)
    fun f hf => key f hf x hx

end ReflectedFiber.Kernel
