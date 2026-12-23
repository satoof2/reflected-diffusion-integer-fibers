/- Lemma `lem:ito` and the radial estimate for the reflected motion, with no assumption beyond
the realization itself. -/
module
public import ReflectedFiber.Applications.SquareReflection.EnergyMartingale
public import ReflectedFiber.Applications.SquareReflection.Early

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ}

theorem center_mem (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) : center k a ∈ Body k a := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun _ => div_nonneg ha (Nat.cast_nonneg _), fun i => ?_, fun j => ?_⟩
  · change ∑ _j : Fin k, a / (k : ℝ) = a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · change ∑ _i : Fin k, a / (k : ℝ) = a
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

private theorem center_apply (hk : 0 < k) (p : Cell k) : center k (k : ℝ) p = 1 :=
  div_self (by exact_mod_cast hk.ne')

/-- Around the centre the squared distance is the energy minus the constant `k²`. -/
theorem norm_sub_center (hk : 0 < k) {y : E k} (hy : y ∈ Body k k) :
    ‖y - center k (k : ℝ)‖ ^ 2 = ‖y‖ ^ 2 - (k : ℝ) ^ 2 := by
  have h1 : ⟪y, center k (k : ℝ)⟫ = (k : ℝ) ^ 2 := by
    rw [PiLp.inner_apply]
    simp only [center_apply hk, RCLike.inner_apply, conj_trivial, one_mul]
    rw [Fintype.sum_prod_type]
    simp only [show ∀ i, ∑ j, y (i, j) = k from hy.2.1]
    simp [sq]
  have h2 : ‖center k (k : ℝ)‖ ^ 2 = (k : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [center_apply hk, Fintype.card_prod, sq]
  rw [norm_sub_sq_real, h1, h2]
  ring

/-- The martingale of Lemma `lem:ito`. -/
def energyNoise (Z L : Driver k → ℝ → E k) (t : ℝ≥0) (w : Driver k) : ℝ :=
  ((k : ℝ) ^ 2)⁻¹ * radialNoise Z L (center k k) t w

namespace ReflectedRealization

section Energy
variable {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization k P μ z Z L)
include h

private theorem dist_center (hk : 0 < k) (w : Driver k) (t : ℝ) :
    ‖Z w t - center k (k : ℝ)‖ ≤ Real.sqrt ((k : ℝ) ^ 3) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sub_center hk (h.inside w t)]
  have := body_norm_sq_le (h.inside w t)
  nlinarith [sq_nonneg (k : ℝ)]

theorem energyNoise_continuous (w : Driver k) : Continuous (energyNoise Z L · w) :=
  continuous_const.mul (h.radialNoise_continuous _ w)

theorem energyNoise_zero (w : Driver k) : energyNoise Z L 0 w = 0 := by
  rw [energyNoise, h.radialNoise_zero, mul_zero]

/-- The energy identity holds on the whole path space: the exceptional set only enters
through the martingale property. -/
theorem energy_identity (hk : 0 < k) (w : Driver k) :
    EnergyIdentity (fun t w => Z w t) (fun t w => L w t) (energyNoise Z L) w := by
  intro u v _
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [energyNoise, radialNoise, energyQ, energyGamma, meanPush, center_apply hk, one_mul,
    norm_sub_center hk (h.inside w _)]
  field_simp
  ring

theorem energyNoise_martingale (hk : 0 < k) :
    Martingale (energyNoise Z L) (driverFiltration k) μ :=
  (h.radialNoise_martingale hk (center_mem hk (Nat.cast_nonneg k)) (h.dist_center hk)).smul
    ((k : ℝ) ^ 2)⁻¹

theorem energyNoise_sup (hk : 0 < k) (T : ℝ≥0) :
    Integrable (fun w => energySup (energyNoise Z L) T w ^ 2) μ ∧
      ∫ w, energySup (energyNoise Z L) T w ^ 2 ∂μ ≤ 32 * T / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hL, hb⟩ := h.radialNoise_sup hk (center_mem hk (Nat.cast_nonneg k)) (h.dist_center hk) T
  have he : (fun w => energySup (energyNoise Z L) T w ^ 2) = fun w =>
      (((k : ℝ) ^ 2)⁻¹) ^ 2 * energySup (radialNoise Z L (center k k)) T w ^ 2 := by
    funext w
    rw [← mul_pow]
    congr 1
    obtain ⟨u1, t1, ht1, e1⟩ := energySup_isLUB (h.energyNoise_continuous w) T
    obtain ⟨u2, t2, ht2, e2⟩ := energySup_isLUB (h.radialNoise_continuous (center k k) w) T
    have ha (t : ℝ≥0) : |energyNoise Z L t w| =
        ((k : ℝ) ^ 2)⁻¹ * |radialNoise Z L (center k k) t w| := by
      rw [energyNoise, abs_mul, abs_of_nonneg (by positivity)]
    apply le_antisymm
    · rw [← e1, ha]
      exact mul_le_mul_of_nonneg_left (u2 t1 ht1) (by positivity)
    · rw [← e2, ← ha]
      exact u1 t2 ht2
  rw [he]
  refine ⟨hL.integrable_sq.const_mul _, ?_⟩
  rw [integral_const_mul]
  rw [Real.sq_sqrt (by positivity)] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  field_simp

end Energy

section Radial
variable {P : HeatKernel k} {μ : Measure (Driver k)} {σ : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization 1 P μ σ Z L)
include h

/-- The radial estimate of Chapter `ch:lower` on the unscaled body:
`|X(t) - σ|² ≤ 2 d t + M_t` with `M` a martingale and `E M_t² ≤ 16 k t`. -/
theorem radial_estimate (hk : 0 < k) :
    (∀ (t : ℝ≥0) w, dist (Z w t) σ ^ 2 ≤ 2 * d k * t + radialNoise Z L σ t w) ∧
      Martingale (radialNoise Z L σ) (driverFiltration k) μ ∧
      ∀ t : ℝ≥0, Integrable (fun w => radialNoise Z L σ t w ^ 2) μ ∧
        ∫ w, radialNoise Z L σ t w ^ 2 ∂μ ≤ 16 * k * t := by
  let w₀ : Driver k := 0
  have hσ : σ ∈ Body k 1 := h.initial w₀ ▸ h.inside w₀ 0
  have hR (w : Driver k) (t : ℝ) : ‖Z w t - σ‖ ≤ Real.sqrt (2 * k) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := body_dist_sq_le (h.inside w t) hσ
    rw [dist_eq_norm] at this
    simpa using this
  refine ⟨fun t w => ?_, h.radialNoise_martingale hk hσ hR, fun t => ?_⟩
  · have hp : 0 ≤ ∑ p, σ p * L w t p :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hσ.1 p) (h.push_nonneg w t p)
    rw [radialNoise, h.initial, dist_eq_norm]
    simp only [sub_self, norm_zero]
    nlinarith
  · obtain ⟨hL, hb⟩ := h.radialNoise_sq hk hσ hR t
    refine ⟨hL.integrable_sq, hb.trans_eq ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    ring

end Radial

end ReflectedRealization

/-- Lemma `lem:ito`, uniformly over an arbitrary family of starting points and realizations. -/
theorem ito_uniform {Start : ℕ → Type*}
    {P : (k : ℕ) → Start k → HeatKernel k}
    {μ : (k : ℕ) → Start k → Measure (Driver k)}
    {z : (k : ℕ) → Start k → E k}
    {Z L : (k : ℕ) → Start k → Driver k → ℝ → E k}
    (h : ∀ (k : ℕ) (x : Start k),
      ReflectedRealization k (P k x) (μ k x) (z k x) (Z k x) (L k x)) :
    ∃ N : (k : ℕ) → Start k → ℝ≥0 → Driver k → ℝ,
      (∀ k, 0 < k → ∀ x, Martingale (N k x) (driverFiltration k) (μ k x) ∧
        ∀ w, Continuous (N k x · w) ∧ N k x 0 w = 0 ∧
          EnergyIdentity (fun t w => Z k x w t) (fun t w => L k x w t) (N k x) w) ∧
      UniformOp μ (fun k x => energySup (N k x) (3 * k)) (fun _ => 1) ∧
      HighProb μ (fun k x => {w | meanPush (L k x w ((3 * k : ℝ≥0) : ℝ)) ≤ 5 * (k : ℝ)}) := by
  refine ⟨fun k x => energyNoise (Z k x) (L k x), fun k hk x =>
    ⟨(h k x).energyNoise_martingale hk, fun w => ⟨(h k x).energyNoise_continuous w,
      (h k x).energyNoise_zero w, (h k x).energy_identity hk w⟩⟩, ?_⟩
  refine ito_uniform_of_energy_martingale h _ fun k hk x => ⟨ae_of_all _ fun w =>
    ⟨(h k x).energyNoise_continuous w, (h k x).energyNoise_zero w,
      (h k x).energy_identity hk w⟩, ((h k x).energyNoise_sup hk (3 * k)).1, ?_⟩
  refine ((h k x).energyNoise_sup hk (3 * k)).2.trans_eq ?_
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  norm_num

namespace Early

variable {K : (k : ℕ) → HeatKernel k}

private theorem moment_input
    (hR : ∀ k, 2 ≤ k → ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k),
      ReflectedRealization 1 (K k) μ (identityTable k) Z L) (k : ℕ) (hk : 2 ≤ k) (t : ℝ)
    (ht : 0 ≤ t) :
    ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k) (M : Driver k → ℝ),
      ReflectedRealization 1 (K k) μ (identityTable k) Z L ∧
      (∀ᵐ w ∂μ, dist (Z w t) (identityTable k) ^ 2 ≤ 2 * d k * t + M w) ∧
      Integrable (fun w => M w ^ 2) μ ∧ ∫ w, M w ^ 2 ∂μ ≤ 16 * k * t := by
  obtain ⟨μ, Z, L, h⟩ := hR k hk
  obtain ⟨h1, -, h2⟩ := h.radial_estimate (by omega)
  exact ⟨μ, Z, L, radialNoise Z L (identityTable k) ⟨t, ht⟩, h, ae_of_all _ (h1 ⟨t, ht⟩),
    h2 ⟨t, ht⟩⟩

/-- Lemma `lem:early`, first part: `F_k(I, c / k) → 1` for `0 < c < 1/2`, from the existence
of a reflected realization at the identity. -/
theorem earlyTV_of_realization (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    (hR : ∀ k, 2 ≤ k → ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k),
      ReflectedRealization 1 (K k) μ (identityTable k) Z L) :
    EarlyTV fun k => identityTV (K k) :=
  earlyTV_of_radial_moment hP (moment_input hR)

/-- Lemma `lem:early`, second part, given that the level is reached at all. -/
theorem earlyTimeLower_of_realization (hP : ∀ k, 2 ≤ k → NeumannSpec k 1 (K k))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hreach : ∀ᶠ k in atTop, (hitSet (identityTV (K k)) α).Nonempty)
    (hR : ∀ k, 2 ≤ k → ∃ (μ : Measure (Driver k)) (Z L : Driver k → ℝ → E k),
      ReflectedRealization 1 (K k) μ (identityTable k) Z L) :
    EarlyTimeLower (fun k => identityTV (K k)) α :=
  earlyTimeLower_of_radial_moment hP hα hreach (moment_input hR)

end Early

end ReflectedFiber.SquareReflection
