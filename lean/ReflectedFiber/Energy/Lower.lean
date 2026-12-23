module

public import ReflectedFiber.Energy.Residual
public import ReflectedFiber.Energy.Weak
import ReflectedFiber.ColumnsContract

/-!
# The lower bound for the energies

The first half of "The two energy inequalities" of `paper/forms.tex`.

* `CellLimit.tendsto_flux`: for a strongly convergent sequence and a smooth field `η` with compact
  support in the interior, the average of `L (f w - f z) q_e(η)` tends to `-∫ u div (C η) dν`. The
  sum is transformed by parts before `f` is replaced by a continuous function.
* `CellLimit.lower`: energies at most `J` infinitely often give `u ∈ H¹(K)` with energy at most `J`.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Cell
open scoped ContDiff RealInnerProductSpace

namespace ReflectedFiber.Energy

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F} {c : Chart S}
  {C : S.V →L[ℝ] S.V}

/-- The scaled difference of a field along an edge, inserted in the corrected increment. -/
noncomputable def fluxTerm (c : Chart S) (η : S.V → S.V) (k : ℕ)
    (e : (Fin n → ℤ) × F.State k × F.State k) : ℝ :=
  residL c k e.1 (c.lab k e.2.1) ((F.scale k : ℝ) • (η (xi S k e.2.1) - η (xi S k e.2.2)))

open Classical in
/-- The divergence of the flux at a state. -/
noncomputable def fluxDiv (c : Chart S) (η : S.V → S.V) (k : ℕ) (w : F.State k) : ℝ :=
  D.prob * ∑ e ∈ edges F k with e.2.2 = w, fluxTerm c η k e

theorem inner_fluxDiv (η : S.V → S.V) (k : ℕ) (h : F.State k → ℝ) :
    F.inner k h (fluxDiv c η k) = D.prob * edgeAvg F k fun e => h e.2.2 * fluxTerm c η k e := by
  classical
  have e1 : ∑ e ∈ edges F k, h e.2.2 * fluxTerm c η k e =
      ∑ w, h w * ∑ e ∈ edges F k with e.2.2 = w, fluxTerm c η k e := by
    refine (sum_fiberwise (edges F k) (fun e : (Fin n → ℤ) × F.State k × F.State k => e.2.2)
      fun e => h e.2.2 * fluxTerm c η k e).symm.trans ?_
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  rw [FiberFamily.inner, edgeAvg, e1, mul_left_comm D.prob]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [fluxDiv]
  ring

/-- The displacement along an edge, multiplied by the scale. -/
theorem norm_xi_sub_le {k : ℕ} {e : (Fin n → ℤ) × F.State k × F.State k} (he : e ∈ edges F k) :
    ‖xi S k e.2.2 - xi S k e.2.1‖ ≤ (F.scale k : ℝ)⁻¹ * moveNorm S := by
  rw [xi_step S (mem_edges.1 he).2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (inv_pos.2 (F.scale_cast_pos k)).le]
  exact mul_le_mul_of_nonneg_left (norm_dir_le S (mem_edges.1 he).1)
    (inv_pos.2 (F.scale_cast_pos k)).le

theorem tendsto_inv_scale (F : FiberFamily D) : Tendsto (fun k => (F.scale k : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_scale_real (F := F)).inv_tendsto_atTop

/-- The divergences of the fluxes have bounded norms. -/
theorem CellLimit.fluxDiv_bound (h : CellLimit c C) {η : S.V → S.V} (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) :
    ∃ B, ∀ k, F.inner k (fluxDiv c η k) (fluxDiv c η k) ≤ B := by
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz hη hc
  obtain ⟨B, hB0, hB⟩ := h.exists_avg_le
  have hp := D.prob_pos
  have hG := moveNorm_nonneg S
  refine Compact.exists_bound_of_eventually
    (B := D.prob ^ 2 * (D.s * ((K * moveNorm S) ^ 2 * B))) ?_
  filter_upwards [hB] with k hk
  set Ψ := fluxDiv c η k
  have hL := F.scale_cast_pos k
  have h1 : edgeAvg F k (fun e => fluxTerm c η k e ^ 2) ≤ (K * moveNorm S) ^ 2 * B := by
    have : edgeAvg F k (fun e => fluxTerm c η k e ^ 2) ≤ edgeAvg F k fun e =>
        (K * moveNorm S) ^ 2 * (1 + size c k e.1 (c.lab k e.2.1)) := by
      refine edgeAvg_mono fun e he => (residL_sq_le c k _ _ _).trans ?_
      have h2 : ‖(F.scale k : ℝ) • (η (xi S k e.2.1) - η (xi S k e.2.2))‖ ≤ K * moveNorm S := by
        rw [norm_smul, Real.norm_of_nonneg hL.le, norm_sub_rev]
        calc _ ≤ (F.scale k : ℝ) * (K * ((F.scale k : ℝ)⁻¹ * moveNorm S)) := by
              gcongr
              exact (hK _ _).trans (mul_le_mul_of_nonneg_left (norm_xi_sub_le he) hK0)
          _ = _ := by field_simp
      have h3 := size_nonneg c k e.1 (c.lab k e.2.1)
      gcongr
      linarith
    rw [edgeAvg_mul_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
  have h2 : F.inner k Ψ Ψ ^ 2 ≤ D.prob ^ 2 * ((D.s * F.inner k Ψ Ψ) *
      ((K * moveNorm S) ^ 2 * B)) := by
    rw [show F.inner k Ψ Ψ = _ from inner_fluxDiv η k Ψ, mul_pow]
    refine mul_le_mul_of_nonneg_left ((edgeAvg_mul_sq_le _ _).trans ?_) (sq_nonneg _)
    refine mul_le_mul ?_ h1 (edgeAvg_nonneg fun _ _ => sq_nonneg _) ?_
    · refine (edgeAvg_end_le (ψ := fun w => Ψ w ^ 2) fun _ => sq_nonneg _).trans_eq ?_
      rw [← inner_fluxDiv η k Ψ]
      simp only [FiberFamily.inner, sq]; rfl
    · rw [← inner_fluxDiv η k Ψ]
      exact mul_nonneg (Nat.cast_nonneg _) (Compact.nsq_nonneg F _)
  rcases (Compact.nsq_nonneg F Ψ).eq_or_lt with h0 | h0
  · refine h0.symm.le.trans ?_
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = F.inner k Ψ Ψ ^ 2 := (sq _).symm
      _ ≤ _ := h2
      _ = _ := by ring

/-- A continuous function takes nearly the same values at the two ends of an edge. -/
theorem eventually_edge_close (S : ScalingLimit F) {φ : S.V → ℝ} (hφ : Continuous φ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ e ∈ edges F k,
      |φ (xi S k e.2.1) - φ (S.pos k e.2.2)| < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_delta S hφ hε
  have h1 : Tendsto (fun k => (F.scale k : ℝ)⁻¹ * moveNorm S) atTop (𝓝 0) := by
    simpa using (tendsto_inv_scale F).mul_const (moveNorm S)
  filter_upwards [eventually_dist_xi_pos S (half_pos hδ),
    h1.eventually_lt_const (half_pos hδ)] with k h2 h3 e he
  refine h k e.2.2 _ ?_
  have h4 := norm_xi_sub_le (S := S) he
  rw [← dist_eq_norm, dist_comm] at h4
  linarith [dist_triangle (xi S k e.2.1) (xi S k e.2.2) (S.pos k e.2.2), h2 e.2.2]

/-- Pairings of the flux divergence with continuous functions. -/
theorem CellLimit.fluxDiv_weak (h : CellLimit c C) {η : S.V → S.V} (hη : ContDiff ℝ 2 η)
    (hc : HasCompactSupport η) : S.Weak (fluxDiv c η) fun x => -divC C η x := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hd : Continuous fun x => -divC C η x := (continuous_divC C hη1).neg
  refine ⟨Body.memLp_of_continuousOn S.isCompact_body (interior_nonempty S) hd.continuousOn 2,
    h.fluxDiv_bound hη1 hc, fun g hg => ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz hη1 hc
  obtain ⟨K', hK0', hK'⟩ := exists_taylor hη hc
  obtain ⟨B, hB0, hB⟩ := h.exists_avg_le
  have hp := D.prob_pos
  have hG := moveNorm_nonneg S
  -- the limit of the main term
  have h1 := (h.tendsto_mixed hg (hη1.continuous_fderiv one_ne_zero)).neg
  have h2 : -∫ x, g x * traceC C (fderiv ℝ η x) ∂Body.vol S.body =
      ∫ x, -divC C η x * g x ∂Body.vol S.body := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by
      change -(g x * divC C η x) = _; ring)
  rw [h2] at h1
  refine h1.congr_dist ?_
  -- the error
  obtain ⟨M, hM⟩ := S.isCompact_body.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := interior_nonempty S
    exact (norm_nonneg _).trans (hM x (interior_subset hx))
  rw [Metric.tendsto_atTop']
  suffices ∀ ε > 0, ∀ᶠ k in atTop, dist (-(D.prob * edgeAvg F k fun e => g (xi S k e.2.1) *
      residL c k e.1 (c.lab k e.2.1) (fderiv ℝ η (xi S k e.2.1) (dir S e.1))))
      (F.inner k (fluxDiv c η k) fun z => g (S.pos k z)) < ε by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (this ε hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hN k hk.le
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, D.prob * (((2 * δ) * (K * moveNorm S) + (M + δ) * δ) * B) < ε := by
    have : Tendsto (fun δ : ℝ => D.prob * (((2 * δ) * (K * moveNorm S) + (M + δ) * δ) * B)) (𝓝[>] 0)
        (𝓝 (D.prob * (((2 * 0) * (K * moveNorm S) + (M + 0) * 0) * B))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    simp only [mul_zero, zero_mul, add_zero] at this
    obtain ⟨δ, h1, h2⟩ := ((this.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  have hsmall : Tendsto (fun k => (F.scale k : ℝ)⁻¹ * (K' * moveNorm S ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_scale F).mul_const (K' * moveNorm S ^ 2)
  filter_upwards [hB, eventually_abs_sub_pos S hg (fun δ hδ => eventually_dist_xi_pos S hδ) hδ,
    hsmall.eventually_lt_const hδ, eventually_edge_close S hg hδ] with k hk h3 h4 h5
  have hL := F.scale_cast_pos k
  rw [Compact.inner_comm, inner_fluxDiv, Real.dist_eq, ← mul_neg, ← mul_sub, abs_mul,
    abs_of_pos hp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hp.le) hδε
  rw [show -(edgeAvg F k fun e => g (xi S k e.2.1) * residL c k e.1 (c.lab k e.2.1)
      (fderiv ℝ η (xi S k e.2.1) (dir S e.1))) = (-1) * edgeAvg F k _ from (neg_one_mul _).symm,
    ← edgeAvg_mul_left, ← edgeAvg_sub]
  refine (abs_edgeAvg_le _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity))
  rw [← edgeAvg_mul_left]
  refine edgeAvg_mono fun e he => ?_
  set q := residL c k e.1 (c.lab k e.2.1)
  set v := (F.scale k : ℝ) • (η (xi S k e.2.1) - η (xi S k e.2.2))
  set d := fderiv ℝ η (xi S k e.2.1) (dir S e.1)
  have hv : ‖v‖ ≤ K * moveNorm S := by
    simp only [v]
    rw [norm_smul, Real.norm_of_nonneg hL.le, norm_sub_rev]
    calc _ ≤ (F.scale k : ℝ) * (K * ((F.scale k : ℝ)⁻¹ * moveNorm S)) := by
          gcongr
          exact (hK _ _).trans (mul_le_mul_of_nonneg_left (norm_xi_sub_le he) hK0)
      _ = _ := by field_simp
  have hvd : ‖v + d‖ ≤ δ := by
    have h6 := hK' (xi S k e.2.1) ((F.scale k : ℝ)⁻¹ • dir S e.1)
    rw [← xi_step S (mem_edges.1 he).2, map_smul] at h6
    have h7 : v + d = -((F.scale k : ℝ) • (η (xi S k e.2.2) - η (xi S k e.2.1) -
        (F.scale k : ℝ)⁻¹ • d)) := by
      rw [smul_sub, smul_inv_smul₀ hL.ne']
      simp only [v, smul_sub]
      abel
    rw [h7, norm_neg, norm_smul, Real.norm_of_nonneg hL.le]
    refine le_trans ?_ h4.le
    calc _ ≤ (F.scale k : ℝ) * (K' * ‖(F.scale k : ℝ)⁻¹ • dir S e.1‖ ^ 2) := by gcongr
      _ ≤ (F.scale k : ℝ) * (K' * ((F.scale k : ℝ)⁻¹ * moveNorm S) ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hL).le]
          gcongr
          exact norm_dir_le S (mem_edges.1 he).1
      _ = _ := by field_simp
  have hg1 : |g (xi S k e.2.1)| ≤ M + δ := by
    have h6 := hM _ (S.pos_mem_body k e.2.1)
    rw [Real.norm_eq_abs] at h6
    have h7 := abs_sub_abs_le_abs_sub (g (xi S k e.2.1)) (g (S.pos k e.2.1))
    linarith [(h3 e.2.1).le]
  have hg2 : |g (xi S k e.2.1) - g (S.pos k e.2.2)| ≤ 2 * δ := by linarith [(h5 e he).le]
  have e1 : -1 * (g (xi S k e.2.1) * q d) - g (S.pos k e.2.2) * fluxTerm c η k e =
      (g (xi S k e.2.1) - g (S.pos k e.2.2)) * q v - g (xi S k e.2.1) * q (v + d) := by
    rw [map_add]; change _ - _ * q v = _; ring
  rw [e1]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  have h0 : 0 ≤ 1 + size c k e.1 (c.lab k e.2.1) :=
    add_nonneg zero_le_one (size_nonneg c k _ _)
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul hg2 (abs_residL_le c k _ _ hv) (abs_nonneg _) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul hg1 (abs_residL_le c k _ _ hvd) (abs_nonneg _) (by positivity)

/-- **The mixed term.** -/
theorem CellLimit.tendsto_flux (h : CellLimit c C) {η : S.V → S.V}
    (hη : η ∈ testFields (interior S.body)) {f : ∀ k, F.State k → ℝ} {u : S.V → ℝ}
    (hf : S.Strong f u) :
    Tendsto (fun k => D.prob * edgeAvg F k fun e => (F.scale k * (f k e.2.2 - f k e.2.1)) *
      residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.1))) atTop
      (𝓝 (-∫ x, u x * divC C η x ∂Body.vol S.body)) := by
  have h1 := Compact.weak_strong_pairing (measureLimit S)
    (h.fluxDiv_weak (hη.1.of_le (by simp)) hη.2.1) hf
  have h2 : ∫ x, -divC C η x * u x ∂Body.vol S.body = -∫ x, u x * divC C η x ∂Body.vol S.body := by
    rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => by ring)
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_shift c hη.2.1 hη.2.2] with k hk
  rw [Compact.inner_comm, inner_fluxDiv]
  congr 1
  have h3 : edgeAvg F k (fun e => f k e.2.2 * fluxTerm c η k e) = F.scale k *
      (edgeAvg F k (fun e => f k e.2.2 * residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.1))) -
        edgeAvg F k fun e => f k e.2.2 * residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.2))) := by
    rw [← edgeAvg_sub, ← edgeAvg_mul_left]
    refine edgeAvg_congr fun e _ => ?_
    rw [fluxTerm, map_smul, map_sub, smul_eq_mul]
    ring
  rw [h3, hk (f k), ← edgeAvg_sub, ← edgeAvg_mul_left]
  exact edgeAvg_congr fun e _ => by ring

/-- **The lower bound along a strongly convergent sequence.** -/
theorem CellLimit.lower (h : CellLimit c C) (hC : Body.IsPosDef C) {f : ∀ k, F.State k → ℝ}
    {u : S.V → ℝ} (hf : S.Strong f u) {J : ℝ} (hJ : ∃ᶠ k in atTop, F.energy k (f k) ≤ J) :
    ∃ G, Body.HasWeakGrad S.body u G ∧ Body.form S.body C G G ≤ J := by
  refine exists_weakGrad S.isCompact_body (interior_nonempty S) hC hf.1 fun η hη => ?_
  have h1 := ((h.tendsto_flux hη hf).const_mul 2).sub
    (h.tendsto_quad hη.1.continuous hη.1.continuous)
  refine le_of_tendsto_of_frequently h1 (hJ.mono fun k hk => le_trans ?_ hk)
  rw [energy_eq_edgeAvg, mul_left_comm, ← mul_sub, ← edgeAvg_mul_left, ← edgeAvg_sub]
  refine mul_le_mul_of_nonneg_left (edgeAvg_mono fun e _ => ?_) D.prob_pos.le
  nlinarith [sq_nonneg (F.scale k * (f k e.2.2 - f k e.2.1) -
    residL c k e.1 (c.lab k e.2.1) (η (xi S k e.2.1)))]

end ReflectedFiber.Energy
