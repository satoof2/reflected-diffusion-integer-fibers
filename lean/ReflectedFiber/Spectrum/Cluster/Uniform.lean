module

public import ReflectedFiber.CompactContract
import ReflectedFiber.Columns
import ReflectedFiber.Precision.Scalar
import ReflectedFiber.Profile
import ReflectedFiber.Spectrum
import Mathlib.Topology.TietzeExtension

/-!
# Uniform convergence of discrete eigenfunctions

A strong limit `u` of discrete eigenfunctions has a continuous representative `W`, and the
eigenfunctions converge to `W ∘ X_L` uniformly over all states. The kernel limit of Kernel is an
explicit argument.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Spectrum

open Body

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)

theorem average_abs_le {k : ℕ} (f : F.State k → ℝ) :
    (F.card k : ℝ)⁻¹ * ∑ w, |f w| ≤ 1 + F.inner k f f := by
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  have h1 : (1 : ℝ) = (F.card k : ℝ)⁻¹ * ∑ _w : F.State k, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    exact (inv_mul_cancel₀ hM).symm
  refine le_of_le_of_eq ?_ (congrArg (· + F.inner k f f) h1.symm)
  rw [FiberFamily.inner, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  nlinarith [sq_nonneg (|f w| - 1), abs_mul_abs_self (f w), abs_nonneg (f w)]

/-- A uniform bound on a test function bounds the pairing. -/
theorem abs_inner_le {k : ℕ} {f g : F.State k → ℝ} {η B : ℝ} (hη : 0 ≤ η) (hg : ∀ w, |g w| ≤ η)
    (hB : F.inner k f f ≤ B) : |F.inner k f g| ≤ η * (1 + B) := by
  have hM : (0 : ℝ) ≤ (F.card k : ℝ)⁻¹ := by positivity
  calc _ = (F.card k : ℝ)⁻¹ * |∑ w, f w * g w| := by
        rw [FiberFamily.inner, abs_mul, abs_of_nonneg hM]
    _ ≤ (F.card k : ℝ)⁻¹ * ∑ w, η * |f w| := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun w _ => ?_)) hM
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hg w) (abs_nonneg _)
    _ = η * ((F.card k : ℝ)⁻¹ * ∑ w, |f w|) := by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((average_abs_le f).trans (by linarith)) hη

/-- A continuous function on the body extends to the whole space. -/
theorem exists_extension {g : S.V → ℝ} (hg : ContinuousOn g S.body) :
    ∃ G : S.V → ℝ, Continuous G ∧ ∀ x ∈ S.body, G x = g x := by
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq S.isCompact_body.isClosed
    ⟨fun x : S.body => g x, continuousOn_iff_continuous_domRestrict.1 hg⟩
  exact ⟨G, G.continuous, fun x hx => DFunLike.congr_fun hG ⟨x, hx⟩⟩

variable {S}

/-- **Weak convergence is uniform over the compact family of tests `Q (x, ·)`.** The limit is
continuous in `x`. The proof uses a finite net in the body. -/
theorem exists_uniform_pairing {Q : S.V × S.V → ℝ} (hQ : Continuous Q)
    {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ} (hf : S.Weak f u) :
    ∃ Φ : S.V → ℝ, Continuous Φ ∧ (∀ x ∈ S.body, Φ x = ∫ y, Q (x, y) * u y ∂vol S.body) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S.body,
        |F.inner k (f k) (fun w => Q (x, S.pos k w)) - Φ x| < ε := by
  obtain ⟨-, ⟨B, hB⟩, hw⟩ := hf
  let A : ℝ := 1 + |B|
  have hA : 0 < A := by positivity
  let Ψ : S.V → ℝ := fun x => ∫ y, u y * Q (x, y) ∂vol S.body
  have hpt (x : S.V) : Tendsto (fun k => F.inner k (f k) fun w => Q (x, S.pos k w)) atTop
      (𝓝 (Ψ x)) := hw (fun y => Q (x, y)) (by fun_prop)
  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S.body, ∀ x' ∈ S.body, dist x x' < δ →
      (∀ k, |F.inner k (f k) (fun w => Q (x, S.pos k w)) -
        F.inner k (f k) (fun w => Q (x', S.pos k w))| ≤ ε) ∧ |Ψ x - Ψ x'| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      ((S.isCompact_body.prod S.isCompact_body).uniformContinuousOn_of_continuous
        hQ.continuousOn) (ε / A) (div_pos hε hA)
    refine ⟨δ, hδ, fun x hx x' hx' hd => ?_⟩
    have h1 (k : ℕ) : |F.inner k (f k) (fun w => Q (x, S.pos k w)) -
        F.inner k (f k) (fun w => Q (x', S.pos k w))| ≤ ε := by
      rw [← Compact.inner_sub_right]
      refine (abs_inner_le (div_pos hε hA).le (fun w => ?_)
        ((hB k).trans (le_abs_self B))).trans_eq (div_mul_cancel₀ ε hA.ne')
      have := h (x, S.pos k w) ⟨hx, S.pos_mem_body k w⟩ (x', S.pos k w) ⟨hx', S.pos_mem_body k w⟩
        (by simpa [Prod.dist_eq] using hd)
      exact (Real.dist_eq _ _ ▸ this).le
    exact ⟨h1, le_of_tendsto ((hpt x).sub (hpt x')).abs (.of_forall h1)⟩
  have hΨ : ContinuousOn Ψ S.body := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, h⟩ := hmod (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, fun y hy hd => (Real.dist_eq _ _).trans_lt
      ((h y hy x hx hd).2.trans_lt (half_lt_self hε))⟩
  obtain ⟨Φ, hΦ, he⟩ := exists_extension S hΨ
  refine ⟨Φ, hΦ, fun x hx => (he x hx).trans (by simp only [Ψ, mul_comm]), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hmod (ε / 4) (by positivity)
  obtain ⟨t, ht, hfin, hcov⟩ := S.isCompact_body.finite_cover_balls hδ
  have hnet : ∀ᶠ k in atTop, ∀ a ∈ t,
      |F.inner k (f k) (fun w => Q (a, S.pos k w)) - Ψ a| < ε / 4 :=
    (hfin.eventually_all).2 fun a _ => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 (hpt a) (ε / 4) (by positivity)
  filter_upwards [hnet] with k hk x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hcov hx)
  obtain ⟨h1, h2⟩ := h x hx a (ht ha) hxa
  have h1 := abs_le.1 (h1 k)
  have h2 := abs_le.1 h2
  have h3 := abs_lt.1 (hk a ha)
  rw [he x hx, abs_lt]
  constructor <;> linarith

/-- Functions uniformly close to the restriction of a continuous `W` can only converge to `W`. -/
theorem ae_eq_of_uniform {f : ∀ k, F.State k → ℝ} {u W : S.V → ℝ} (hf : S.Weak f u)
    (hW : Continuous W) (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |f k z - W (S.pos k z)| < ε) :
    u =ᵐ[vol S.body] W := by
  have hμ := Compact.measureLimit S
  refine Compact.Weak.ae_eq hμ hf (Compact.Strong.weak hμ
    ⟨Compact.memLp_of_continuous hμ hW, fun δ hδ => ⟨W, hW, by simpa using hδ, ?_⟩⟩)
  filter_upwards [h (√(δ / 2)) (Real.sqrt_pos.2 (half_pos hδ))] with k hk
  refine lt_of_le_of_lt (Compact.nsq_le_of_abs_le F fun z => ?_)
    ((Real.sq_sqrt (half_pos hδ).le).trans_lt (half_lt_self hδ))
  rw [abs_sub_comm]
  exact (hk z).le

theorem pow_mulVec_of_eigen {k : ℕ} {f : F.State k → ℝ} {θ : ℝ} (h : (F.P k).mulVec f = θ • f)
    (N : ℕ) : (F.P k ^ N).mulVec f = θ ^ N • f := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem clock_one (F : FiberFamily D) (k : ℕ) : F.clock k 1 = F.scale k ^ 2 := by
  rw [FiberFamily.clock, one_mul, ← Nat.cast_pow, Nat.floor_natCast]

/-- The eigenvalue of the walk after `L²` steps. -/
theorem tendsto_eigen_pow {lam : ℕ → ℝ} {b : ℝ} (h : Tendsto lam atTop (𝓝 b)) :
    Tendsto (fun k => (1 - lam k / (F.scale k : ℝ) ^ 2) ^ F.clock k 1) atTop
      (𝓝 (Real.exp (-b))) := by
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  have h1 := Precision.tendsto_rate_of F.scale_cast_pos hL h
  have h2 := (Real.continuous_exp.tendsto _).comp h1.neg
  have h3 : Tendsto (fun k => lam k / (F.scale k : ℝ) ^ 2) atTop (𝓝 0) :=
    h.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hL)
  refine h2.congr' ?_
  filter_upwards [h3.eventually_lt_const one_pos] with k hk
  rw [clock_one, ← Real.exp_log (pow_pos (sub_pos.2 hk) _), Real.log_pow]
  simp

/-- **Uniform convergence of eigenfunctions.** Let `f k` be discrete eigenfunctions with
eigenvalues `lam k → b` that converge to `u`. Then `u` has a continuous representative `W`, the
convergence to `W ∘ X_L` is uniform over the states, and `S₁ W = exp (-b) W` on the body. -/
theorem eigenfunction_uniform {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}
    (hq : IsHeatKernel S.body C q) (hk : KernelLimit S q) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Weak f u) {lam : ℕ → ℝ} {b : ℝ} (hlam : Tendsto lam atTop (𝓝 b))
    (heig : ∀ᶠ k in atTop,
      (F.P k).mulVec (f k) = (1 - lam k / (F.scale k : ℝ) ^ 2) • f k) :
    ∃ W : S.V → ℝ, Continuous W ∧ u =ᵐ[vol S.body] W ∧
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |f k z - W (S.pos k z)| < ε) ∧
      ∀ x ∈ S.body, heatOp S.body q 1 W x = Real.exp (-b) * W x := by
  -- a continuous extension of the kernel at time one
  obtain ⟨Q, hQ⟩ := ContinuousMap.exists_restrict_eq
    (S.isCompact_body.prod S.isCompact_body).isClosed
    ⟨fun a : ↥(S.body ×ˢ S.body) => q 1 a.1.1 a.1.2,
      continuousOn_iff_continuous_domRestrict.1 (Profile.continuousOn_kernel hq one_pos)⟩
  have hQe {x y : S.V} (hx : x ∈ S.body) (hy : y ∈ S.body) : Q (x, y) = q 1 x y :=
    DFunLike.congr_fun hQ ⟨(x, y), hx, hy⟩
  obtain ⟨Φ, hΦ, hΦe, hΦu⟩ := exists_uniform_pairing Q.continuous hf
  obtain ⟨B, hB⟩ := hf.2.1
  let A : ℝ := 1 + |B|
  have hA : 0 < A := by positivity
  -- after `L²` steps the eigenfunction is uniformly close to `Φ`
  have hstep : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z,
      |(1 - lam k / (F.scale k : ℝ) ^ 2) ^ F.clock k 1 * f k z - Φ (S.pos k z)| < ε := by
    intro ε hε
    filter_upwards [heig, eventually_heat_test_error S hk (div_pos (half_pos hε) hA),
      hΦu (ε / 2) (half_pos hε)] with k h1 h2 h3 z
    have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
    have e1 : (1 - lam k / (F.scale k : ℝ) ^ 2) ^ F.clock k 1 * f k z =
        (F.card k : ℝ)⁻¹ * ∑ w, F.density k (F.clock k 1) z w * f k w := by
      have := congrFun (pow_mulVec_of_eigen h1 (F.clock k 1)) z
      rw [Pi.smul_apply, smul_eq_mul] at this
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [FiberFamily.density, mul_assoc, inv_mul_cancel_left₀ hM]
    have e2 : F.inner k (f k) (fun w => Q (S.pos k z, S.pos k w)) =
        (F.card k : ℝ)⁻¹ * ∑ w, q 1 (S.pos k z) (S.pos k w) * f k w := by
      rw [FiberFamily.inner]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hQe (S.pos_mem_body k z) (S.pos_mem_body k w), mul_comm]
    have h2 := h2 z (f k)
    have h4 : ε / 2 / A * ((F.card k : ℝ)⁻¹ * ∑ w, |f k w|) ≤ ε / 2 := by
      calc _ ≤ ε / 2 / A * A := by
            refine mul_le_mul_of_nonneg_left ((average_abs_le (f k)).trans ?_)
              (div_pos (half_pos hε) hA).le
            exact add_le_add_right ((hB k).trans (le_abs_self B)) 1
        _ = ε / 2 := div_mul_cancel₀ _ hA.ne'
    have h3 := h3 _ (S.pos_mem_body k z)
    rw [e2] at h3
    rw [e1]
    calc _ ≤ _ := abs_sub_le _ ((F.card k : ℝ)⁻¹ * ∑ w, q 1 (S.pos k z) (S.pos k w) * f k w) _
      _ < ε := by linarith
  -- remove the factor
  let W : S.V → ℝ := fun x => Real.exp b * Φ x
  have hW : Continuous W := continuous_const.mul hΦ
  have hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z, |f k z - W (S.pos k z)| < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := S.isCompact_body.exists_bound_of_continuousOn hW.continuousOn
    let R' : ℝ := |R| + 1
    have hR' : 0 < R' := by positivity
    have he0 : 0 < Real.exp (-b) := Real.exp_pos _
    -- multiply the error by `θ^m`, which is at least `exp (-b) / 2`
    filter_upwards [hstep (Real.exp (-b) / 2 * (ε / 2)) (by positivity),
      (tendsto_eigen_pow (F := F) hlam).eventually_const_lt (half_lt_self he0),
      Metric.tendsto_nhds.1 (tendsto_eigen_pow (F := F) hlam)
        (Real.exp (-b) / 2 * (ε / 2) / R') (by positivity)] with k h1 h2 h3 z
    set θ := (1 - lam k / (F.scale k : ℝ) ^ 2) ^ F.clock k 1
    have hWz : |W (S.pos k z)| ≤ R' :=
      (hR _ (S.pos_mem_body k z)).trans ((le_abs_self R).trans (by simp [R']))
    have eΦ : Φ (S.pos k z) = Real.exp (-b) * W (S.pos k z) := by
      simp only [W]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h4 : |(θ - Real.exp (-b)) * W (S.pos k z)| ≤ Real.exp (-b) / 2 * (ε / 2) := by
      rw [abs_mul]
      calc _ ≤ Real.exp (-b) / 2 * (ε / 2) / R' * R' :=
            mul_le_mul (Real.dist_eq _ _ ▸ h3).le hWz (abs_nonneg _) (by positivity)
        _ = _ := div_mul_cancel₀ _ hR'.ne'
    have h5 : θ * |f k z - W (S.pos k z)| < Real.exp (-b) / 2 * ε := by
      have e : θ * (f k z - W (S.pos k z)) = (θ * f k z - Φ (S.pos k z)) -
          (θ - Real.exp (-b)) * W (S.pos k z) := by rw [eΦ]; ring
      have e' : θ * |f k z - W (S.pos k z)| = |θ * (f k z - W (S.pos k z))| := by
        rw [abs_mul, abs_of_pos ((half_pos he0).trans h2)]
      rw [e', e]
      calc _ ≤ _ := abs_sub _ _
        _ < _ := add_lt_add_of_lt_of_le (h1 z) h4
        _ = _ := by ring
    by_contra! hcon
    exact absurd h5 (not_lt.2 (mul_le_mul h2.le hcon hε.le ((half_pos he0).trans h2).le))
  have hae := ae_eq_of_uniform hf hW hunif
  refine ⟨W, hW, hae, hunif, fun x hx => ?_⟩
  have e : heatOp S.body q 1 W x = Φ x := by
    rw [hΦe x hx]
    refine integral_congr_ae ?_
    filter_upwards [hae, ae_mem_vol S.isCompact_body] with y h1 hy
    rw [hQe hx hy, h1]
  rw [e]
  simp only [W]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end ReflectedFiber.Spectrum
