/- The squared distance of the reflected motion to a fixed table, compensated by the trace and
the boundary push, is a continuous square integrable martingale. This is Itô's formula in the
two cases used by the paper: `lem:ito` (the centre) and the radial estimate (a vertex). -/
module
public import ReflectedFiber.Applications.SquareReflection.Quadratic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ}

theorem mesh_tendsto (T : ℝ≥0) : Tendsto (mesh T) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  have h1 : Tendsto (fun m : ℕ => (T : ℝ) * (1 / 2) ^ m) atTop (𝓝 (T * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h1
  refine h1.congr fun m => ?_
  simp [mesh, div_eq_mul_inv]

theorem proj_of_mem {x : E k} (hx : x ∈ V k) : «Π» k x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem body_sub_mem {a : ℝ} {x y : E k} (hx : x ∈ Body k a) (hy : y ∈ Body k a) :
    x - y ∈ V k := by
  constructor
  · intro i
    change ∑ j, (x (i, j) - y (i, j)) = 0
    rw [Finset.sum_sub_distrib, show ∑ j, x (i, j) = a from hx.2.1 i,
      show ∑ j, y (i, j) = a from hy.2.1 i, sub_self]
  · intro j
    change ∑ i, (x (i, j) - y (i, j)) = 0
    rw [Finset.sum_sub_distrib, show ∑ i, x (i, j) = a from hx.2.2 j,
      show ∑ i, y (i, j) = a from hy.2.2 j, sub_self]

/-- The compensated squared distance to `c`. -/
@[expose] def radialNoise (Z L : Driver k → ℝ → E k) (c : E k) (t : ℝ≥0) (w : Driver k) : ℝ :=
  ‖Z w t - c‖ ^ 2 - ‖Z w 0 - c‖ ^ 2 - 2 * d k * t + 2 * ∑ p, c p * L w t p

private theorem norm_le_sum {l : E k} (hl : ∀ p, 0 ≤ l p) : ‖l‖ ≤ ∑ p, l p := by
  have h0 : 0 ≤ ∑ p, l p := Finset.sum_nonneg fun p _ => hl p
  refine le_of_sq_le_sq ?_ h0
  rw [EuclideanSpace.norm_sq_eq, sq (∑ p, l p), Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun q _ => hl q) (Finset.mem_univ p)) (hl p)

/-- One grid step of the pathwise expansion. -/
private theorem step_bound {x y b l c : E k} {ε : ℝ} (hxc : x - c ∈ V k)
    (hy : y = x + «Π» k b + «Π» k l) (hl : ∀ p, 0 ≤ l p)
    (hx : ∀ p, 0 ≤ x p * l p ∧ x p * l p ≤ ε * l p) (h1 : ‖y - x‖ ≤ ε) (h2 : ‖b‖ ≤ ε) :
    |‖y - c‖ ^ 2 - ‖x - c‖ ^ 2 + 2 * ⟪c, l⟫ - 2 * ⟪x - c, b⟫ - ‖«Π» k b‖ ^ 2| ≤
      4 * ε * ∑ p, l p := by
  have hs : 0 ≤ ∑ p, l p := Finset.sum_nonneg fun p _ => hl p
  have hε : 0 ≤ ε := (norm_nonneg _).trans h2
  have hyx : y - x = «Π» k b + «Π» k l := by rw [hy]; abel
  have e1 : ‖y - c‖ ^ 2 - ‖x - c‖ ^ 2 = 2 * ⟪x - c, y - x⟫ + ‖y - x‖ ^ 2 := by
    rw [show y - c = (x - c) + (y - x) by abel, norm_add_sq_real]
    ring
  have e2 (v : E k) : ⟪x - c, «Π» k v⟫ = ⟪x - c, v⟫ := by
    rw [← proj_symmetric, proj_of_mem hxc]
  have e3 : ‖y - x‖ ^ 2 - ‖«Π» k b‖ ^ 2 = ⟪«Π» k l, (y - x) + «Π» k b⟫ := by
    have : «Π» k l = (y - x) - «Π» k b := by rw [hyx]; abel
    rw [this, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm («Π» k b)]
    ring
  have e4 : ‖y - c‖ ^ 2 - ‖x - c‖ ^ 2 + 2 * ⟪c, l⟫ - 2 * ⟪x - c, b⟫ - ‖«Π» k b‖ ^ 2 =
      2 * ⟪x, l⟫ + ⟪«Π» k l, (y - x) + «Π» k b⟫ := by
    rw [← e3, e1, hyx, inner_add_right, e2, e2, inner_sub_left, inner_sub_left]
    ring
  have hin : ⟪x, l⟫ = ∑ p, x p * l p := by
    simp [PiLp.inner_apply, mul_comm]
  have b1 : 0 ≤ ⟪x, l⟫ := hin ▸ Finset.sum_nonneg fun p _ => (hx p).1
  have b2 : ⟪x, l⟫ ≤ ε * ∑ p, l p := by
    rw [hin, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => (hx p).2
  have b3 : |⟪«Π» k l, (y - x) + «Π» k b⟫| ≤ (∑ p, l p) * (ε + ε) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((proj_norm_le l).trans (norm_le_sum hl))
      ((norm_add_le _ _).trans (add_le_add h1 ((proj_norm_le b).trans h2))) (norm_nonneg _) hs)
  rw [e4, abs_le]
  have := abs_le.mp b3
  constructor <;> nlinarith

namespace ReflectedRealization

variable {a : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization a P μ z Z L)
include h

/-- Both the position and the push are adapted to the driver, at every scale `a`. -/
theorem adapted_pair (t : ℝ≥0) :
    StronglyMeasurable[driverFiltration k t] (fun w => Z w (t : ℝ)) ∧
      StronglyMeasurable[driverFiltration k t] (fun w => L w (t : ℝ)) := by
  have hc (w : Driver k) := h.causal w (freezeDriver t w) t fun s hs => by
    change w s = w (min s t)
    rw [min_eq_left hs.2]
  constructor
  · have he : (fun w => Z w (t : ℝ)) = (fun w => Z w (t : ℝ)) ∘ freezeDriver t :=
      funext fun w => (hc w).1
    rw [he]
    exact ((h.measurable t).fst.comp (freezeDriver_measurable k t)).stronglyMeasurable
  · have he : (fun w => L w (t : ℝ)) = (fun w => L w (t : ℝ)) ∘ freezeDriver t :=
      funext fun w => (hc w).2
    rw [he]
    exact ((h.measurable t).snd.comp (freezeDriver_measurable k t)).stronglyMeasurable

theorem push_nonneg (w : Driver k) (t : ℝ≥0) (p : Cell k) : 0 ≤ L w t p := by
  have := (h.pushes w).mono p (mem_Ici.mpr le_rfl) t.coe_nonneg t.coe_nonneg
  simpa [(h.pushes w).zero] using this

theorem push_cont (w : Driver k) : Continuous (fun t : ℝ≥0 => L w t) :=
  (h.pushes w).continuous.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

theorem radialNoise_continuous (c : E k) (w : Driver k) :
    Continuous fun t : ℝ≥0 => radialNoise Z L c t w := by
  have h1 : Continuous fun t : ℝ≥0 => Z w t := (h.continuous w).comp NNReal.continuous_coe
  have h2 (p : Cell k) : Continuous fun t : ℝ≥0 => L w t p :=
    (PiLp.continuous_apply 2 _ p).comp (h.push_cont w)
  exact ((((h1.sub continuous_const).norm.pow 2).sub continuous_const).sub
    (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.mul (h2 p)))

theorem radialNoise_adapted (c : E k) (t : ℝ≥0) :
    StronglyMeasurable[driverFiltration k t] (radialNoise Z L c t) := by
  have h1 := (h.adapted_pair t).1
  have h2 := (h.adapted_pair t).2
  have a1 : StronglyMeasurable[driverFiltration k t] fun w => ‖Z w t - c‖ ^ 2 :=
    ((continuous_id.sub continuous_const).norm.pow 2).comp_stronglyMeasurable h1
  have a2 : StronglyMeasurable[driverFiltration k t] fun w => ∑ p, c p * L w t p :=
    (continuous_finsetSum Finset.univ fun p _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ p)).comp_stronglyMeasurable h2
  have e : radialNoise Z L c t = fun w =>
      (‖Z w t - c‖ ^ 2 - (‖z - c‖ ^ 2 + 2 * d k * t)) + 2 * ∑ p, c p * L w t p := by
    funext w
    rw [radialNoise, h.initial]
    ring
  rw [e]
  exact (a1.sub stronglyMeasurable_const).add (stronglyMeasurable_const.mul a2)

theorem radialNoise_zero (c : E k) (w : Driver k) : radialNoise Z L c 0 w = 0 := by
  simp [radialNoise, (h.pushes w).zero]

/-- The pathwise error between the compensated square and its approximating sums. -/
theorem approx_error {c : E k} (hc : c ∈ Body k a) {w : Driver k}
    (he : ∀ t : ℝ≥0, Z w t = z + «Π» k (w t) + «Π» k (L w t)) {δ : ℝ≥0} {ε : ℝ} (n : ℕ)
    (hZ : ∀ i < n, ∀ u : ℝ≥0, i * δ ≤ u → u ≤ (i + 1 : ℕ) * δ →
      ‖Z w u - Z w ((i * δ : ℝ≥0) : ℝ)‖ ≤ ε)
    (hA : ∀ i < n, ‖gridInc δ i w‖ ≤ ε) :
    |radialNoise Z L c (n * δ) w -
        2 * noiseSum δ (fun i w => Z w ((i * δ : ℝ≥0) : ℝ) - c) n w - quadSum δ n w| ≤
      4 * ε * ∑ p, L w ((n * δ : ℝ≥0) : ℝ) p := by
  induction n with
  | zero =>
    have := h.radialNoise_zero c w
    simp [noiseSum, quadSum, this, (h.pushes w).zero]
  | succ n ih =>
    have ih := ih (fun i hi => hZ i (hi.trans n.lt_succ_self))
      (fun i hi => hA i (hi.trans n.lt_succ_self))
    set s : ℝ≥0 := n * δ with hs
    set t : ℝ≥0 := (n + 1 : ℕ) * δ with ht
    have hst : s ≤ t := by rw [hs, ht]; gcongr; exact Nat.le_succ n
    have hts : (t : ℝ) = s + δ := by rw [hs, ht]; push_cast; ring
    let l : E k := L w t - L w s
    have hl (p : Cell k) : 0 ≤ l p :=
      sub_nonneg.mpr ((h.pushes w).mono p s.coe_nonneg t.coe_nonneg hst)
    have hy : Z w t = Z w s + «Π» k (gridInc δ n w) + «Π» k l := by
      rw [he t, he s]
      simp only [l, gridInc, map_sub, ← hs, ← ht]
      abel
    have hx (p : Cell k) : 0 ≤ Z w s p * l p ∧ Z w s p * l p ≤ ε * l p := by
      refine ⟨mul_nonneg ((h.inside w s).1 p) (hl p), ?_⟩
      by_cases hz : l p = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_right ?_ (hl p)
      have hex : ∃ u ∈ Ioc (s : ℝ) t, Z w u p = 0 := by
        by_contra hcon
        push Not at hcon
        exact hz (sub_eq_zero.mpr ((h.pushes w).flat p s t s.coe_nonneg hst hcon))
      obtain ⟨u, hu, hu0⟩ := hex
      have hu' := hZ n n.lt_succ_self ⟨u, s.coe_nonneg.trans hu.1.le⟩ hu.1.le hu.2
      have h3 := (PiLp.norm_apply_le (Z w u - Z w s) p).trans hu'
      rw [PiLp.sub_apply, hu0, zero_sub, norm_neg] at h3
      exact (le_abs_self _).trans h3
    have hb := step_bound (c := c) (body_sub_mem (h.inside w s) hc) hy hl hx
      (hZ n n.lt_succ_self t hst le_rfl) (hA n n.lt_succ_self)
    have hin : ⟪c, l⟫ = ∑ p, c p * L w t p - ∑ p, c p * L w s p := by
      rw [← Finset.sum_sub_distrib, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun p _ => by simp [l]; ring
    have hsum : ∑ p, l p = ∑ p, L w t p - ∑ p, L w s p := by
      rw [← Finset.sum_sub_distrib]
      rfl
    rw [hin, hsum] at hb
    have e1 : noiseSum δ (fun i w => Z w ((i * δ : ℝ≥0) : ℝ) - c) (n + 1) w =
        noiseSum δ (fun i w => Z w ((i * δ : ℝ≥0) : ℝ) - c) n w +
          ⟪Z w s - c, gridInc δ n w⟫ := by
      simp only [noiseSum, Finset.sum_range_succ]
      rfl
    have e2 : quadSum δ (n + 1) w =
        quadSum δ n w + (‖«Π» k (gridInc δ n w)‖ ^ 2 - 2 * d k * δ) := by
      simp only [quadSum, Finset.sum_range_succ]
    rw [e1, e2]
    unfold radialNoise at ih ⊢
    have hd : 2 * d k * (t : ℝ) = 2 * d k * s + 2 * d k * δ := by rw [hts]; ring
    rw [abs_le] at ih hb ⊢
    constructor <;> linarith [ih.1, ih.2, hb.1, hb.2]

/-- The approximating sums converge at every dyadic time. -/
theorem noiseSum_tendsto (hk : 0 < k) {c : E k} (hc : c ∈ Body k a) (T : ℝ≥0) (m₀ j : ℕ) :
    ∀ᵐ w ∂μ, Tendsto (fun m => 2 * noiseSum (mesh T (m₀ + m))
      (fun i w => Z w ((i * mesh T (m₀ + m) : ℝ≥0) : ℝ) - c) (j * 2 ^ m) w) atTop
      (𝓝 (radialNoise Z L c (j * mesh T m₀) w)) := by
  filter_upwards [h.equation, h.noise.quadSum_tendsto hk T m₀ j] with w he hq
  set t : ℝ≥0 := j * mesh T m₀ with ht
  have hgrid (m : ℕ) : ((j * 2 ^ m : ℕ) : ℝ≥0) * mesh T (m₀ + m) = t := by
    rw [ht]
    unfold mesh
    rw [pow_add]
    push_cast
    field_simp
  have hmesh : Tendsto (fun m => mesh T (m₀ + m)) atTop (𝓝 0) := by
    exact (mesh_tendsto T).comp (tendsto_add_atTop_nat m₀ |>.congr fun m => add_comm _ _)
  -- the error tends to zero
  have herr : Tendsto (fun m => radialNoise Z L c t w - 2 * noiseSum (mesh T (m₀ + m))
      (fun i w => Z w ((i * mesh T (m₀ + m) : ℝ≥0) : ℝ) - c) (j * 2 ^ m) w -
        quadSum (mesh T (m₀ + m)) (j * 2 ^ m) w) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let S := ∑ p, L w t p
    have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => h.push_nonneg w t p
    let ε := η / (8 * (S + 1))
    have hε : 0 < ε := by positivity
    have h1 : Continuous fun u : ℝ≥0 => Z w u := (h.continuous w).comp NNReal.continuous_coe
    have u1 := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous h1.continuousOn)
      ε hε
    have u2 := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
        w.continuous.continuousOn) ε hε
    obtain ⟨δ₁, hδ₁, H1⟩ := u1
    obtain ⟨δ₂, hδ₂, H2⟩ := u2
    have hsmall : ∀ᶠ m in atTop, ((mesh T (m₀ + m) : ℝ≥0) : ℝ) < min δ₁ δ₂ :=
      (NNReal.tendsto_coe.mpr hmesh).eventually (gt_mem_nhds (lt_min hδ₁ hδ₂))
    obtain ⟨M, hM⟩ := hsmall.exists_forall_of_atTop
    refine ⟨M, fun m hm => ?_⟩
    have hδ := hM m hm
    set δ := mesh T (m₀ + m)
    have hin {i : ℕ} (hi : i < j * 2 ^ m) : ((i + 1 : ℕ) : ℝ≥0) * δ ≤ t := by
      rw [← hgrid m]
      gcongr
      exact Nat.succ_le_of_lt hi
    have hdist {i : ℕ} {u : ℝ≥0} (hu : i * δ ≤ u) (hu' : u ≤ (i + 1 : ℕ) * δ) :
        dist u (i * δ) < min δ₁ δ₂ := by
      refine lt_of_le_of_lt ?_ hδ
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]
      have : (u : ℝ) ≤ ((i + 1 : ℕ) * δ : ℝ≥0) := hu'
      push_cast at this ⊢
      linarith
    have hstep (i : ℕ) : (i : ℝ≥0) * δ ≤ (i + 1 : ℕ) * δ := by gcongr; exact Nat.le_succ i
    have hb := h.approx_error hc he (δ := δ) (ε := ε) (j * 2 ^ m)
      (fun i hi u hu hu' => by
        have := H1 u ⟨bot_le, hu'.trans (hin hi)⟩ (i * δ) ⟨bot_le, (hu.trans hu').trans (hin hi)⟩
          ((hdist hu hu').trans_le (min_le_left _ _))
        rw [dist_eq_norm] at this
        exact this.le)
      (fun i hi => by
        have := H2 ((i + 1 : ℕ) * δ) ⟨bot_le, hin hi⟩ (i * δ) ⟨bot_le, (hstep i).trans (hin hi)⟩
          ((hdist (hstep i) le_rfl).trans_le (min_le_right _ _))
        rw [dist_eq_norm] at this
        exact this.le)
    rw [hgrid] at hb
    rw [Real.dist_eq, sub_zero]
    refine hb.trans_lt ?_
    have : 4 * ε * (S + 1) = η / 2 := by simp only [ε]; field_simp; norm_num
    change 4 * ε * S < η
    nlinarith
  have hfin := (tendsto_const_nhds (x := radialNoise Z L c t w)).sub (herr.add hq)
  simp only [add_zero, sub_zero] at hfin
  exact hfin.congr fun m => by ring

end ReflectedRealization

end ReflectedFiber.SquareReflection
