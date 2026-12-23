import ReflectedFiber.Consequences.Collapse.Width
import ReflectedFiber.Consequences.Collapse.Interval

/-!
# Collapse to a point

This file proves the paragraph "Collapse to a point" of Chapter 6 (`paper/consequences.tex`). Here
`(F_L - z_L⁰) / L` tends to `K = {0}`, so there is no `ScalingLimit` and Theorems A, B and C do not
apply. No statement below assumes one, except `pathLaw_eq`, which only compares two definitions.

* `exists_mixTime_le`: `T_L(ε) ≤ C D² (1 + log (1 / ε))` for `0 < ε ≤ 1`, where `D = width F k` is the
  largest coordinate range and `C` depends on the matrix and the moves only.
* `pointCollapse`: `Contract.PointCollapse`, that is `T_L(ε) = o(L²)` at every fixed `ε > 0`.
  `tendsto_hausdorffEDist_iff` identifies its hypothesis with Hausdorff convergence to `{0}`, and
  `Collapses.tendsto_width`, `collapses_of_width` with `D = o(L)`.
* `mixTime_eq_zero_of_subsingleton`, `exists_mixTime_le_of_width_le`: one-point fibers, and fibers of
  bounded width.
* `projected_path_eq`, `projLaw_eq_dirac`: every projected path is constant.
* `not_tendsto_ratio`: there is no relative formula `T_L(ε) ~ L² τ`.
* `mixTime_sqrtFamily`, `varying_accuracy`: on the interval of width `⌊√L⌋` the mixing time at the
  accuracy `exp (-L)` is of order `L²`, although `T_L(ε) / L²` tends to zero at every fixed `ε`.

## Differences from the paper

The paper quotes the uniform order estimate `th:main` and iterates the quarter-time bound. Here a
minorization at the time `R²`, with `R` a bound for the diameter, gives the contraction in blocks for
all widths and accuracies at once, see `Collapse.Width`. The lower bound on the interval is in
`Collapse.Interval`.
-/

open Filter Finset Matrix Topology

namespace ReflectedFiber.Collapse

variable {m n : ℕ} {D : MoveData m n}

/-! ### Collapse at the scale `L` -/

/-- The fibers collapse to a point at the scale `L`: `(F_L - z_L⁰) / L` tends to `{0}`. This is the
hypothesis of `Contract.PointCollapse`; see `tendsto_hausdorffEDist_iff` for the Hausdorff form. -/
def Collapses (F : FiberFamily D) (base : ∀ k, F.State k) : Prop :=
  ∀ δ > 0, ∀ᶠ k in atTop, ∀ z : F.State k, ‖toE z.1 - toE (base k).1‖ ≤ δ * F.scale k

section Collapse

variable {F : FiberFamily D} {base : ∀ k, F.State k}

/-- The scaled fiber `(F_L - z_L⁰) / L`. -/
noncomputable def scaledFiber (F : FiberFamily D) (base : ∀ k, F.State k) (k : ℕ) : Set (E n) :=
  Set.range fun z : F.State k => (F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)

theorem norm_scaled (k : ℕ) (z : F.State k) :
    ‖(F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)‖ = ‖toE z.1 - toE (base k).1‖ / F.scale k := by
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]

/-- Collapse is Hausdorff convergence to `K = {0}`, the case excluded in `ScalingLimit`. -/
theorem tendsto_hausdorffEDist_iff :
    Tendsto (fun k => Metric.hausdorffEDist (scaledFiber F base k) {0}) atTop (𝓝 0) ↔
      Collapses F base := by
  constructor
  · intro h δ hδ
    filter_upwards [h.eventually_le_const (ENNReal.ofReal_pos.2 hδ)] with k hk z
    have h1 := (Metric.infEDist_le_hausdorffEDist_of_mem (t := {(0 : E n)})
      (Set.mem_range_self z : _ ∈ scaledFiber F base k)).trans hk
    rw [Metric.infEDist_singleton, edist_dist, dist_zero_right,
      ENNReal.ofReal_le_ofReal_iff hδ.le, norm_scaled, div_le_iff₀ (F.scale_cast_pos k)] at h1
    exact h1
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact .of_forall fun _ => le_top
    have hδ := ENNReal.toReal_pos hε.ne' htop
    filter_upwards [h _ hδ] with k hk
    have h1 (z : F.State k) :
        edist ((F.scale k : ℝ)⁻¹ • (toE z.1 - toE (base k).1)) (0 : E n) ≤ ε := by
      rw [edist_dist, dist_zero_right, norm_scaled]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      rw [div_le_iff₀ (F.scale_cast_pos k)]
      exact hk z
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨0, rfl, h1 z⟩
    · rintro _ rfl
      exact ⟨_, ⟨base k, rfl⟩, by rw [edist_comm]; exact h1 _⟩

/-- A closed limit body with at most one point is `{0}`, because the base points are states. Hence
the compact limits are those of `ScalingLimit` and `{0}`. -/
theorem eq_singleton_of_subsingleton {K : Set (E n)} (hK : IsClosed K) (hs : K.Subsingleton)
    (h : Tendsto (fun k => Metric.hausdorffEDist (scaledFiber F base k) K) atTop (𝓝 0)) :
    K = {0} := by
  refine hs.eq_singleton_of_mem ?_
  rw [← hK.closure_eq, Metric.mem_closure_iff_infEDist_zero]
  refine le_antisymm (ge_of_tendsto' h fun k => ?_) bot_le
  exact Metric.infEDist_le_hausdorffEDist_of_mem ⟨base k, by simp⟩

/-- **The largest coordinate range is `o(L)`.** -/
theorem Collapses.tendsto_width (h : Collapses F base) :
    Tendsto (fun k => (width F k : ℝ) / F.scale k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 4) (by positivity)] with k hk
  have hL := F.scale_cast_pos k
  have h1 : width F k ≤ ⌊ε / 2 * F.scale k⌋₊ := width_le_iff.2 fun z w i => by
    have h2 : |((z.1 i - w.1 i : ℤ) : ℝ)| ≤ ε / 2 * F.scale k := by
      have h3 := PiLp.norm_apply_le (toE z.1 - toE w.1) i
      have h4 := norm_sub_le_norm_sub_add_norm_sub (toE z.1) (toE (base k).1) (toE w.1)
      rw [norm_sub_rev (toE (base k).1)] at h4
      have h5 : ‖(toE z.1 - toE w.1) i‖ = |((z.1 i - w.1 i : ℤ) : ℝ)| := by
        simp [Real.norm_eq_abs]
      linarith [hk z, hk w]
    have h6 : (((z.1 i - w.1 i).natAbs : ℕ) : ℝ) ≤ ε / 2 * F.scale k := by
      rwa [Nat.cast_natAbs, Int.cast_abs]
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.le_floor h6
  have h2 : (width F k : ℝ) ≤ ε / 2 * F.scale k :=
    (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hL]
  nlinarith

/-- Conversely, if the largest coordinate range is `o(L)`, then the fibers collapse for every choice
of the base points. -/
theorem collapses_of_width (h : Tendsto (fun k => (width F k : ℝ) / F.scale k) atTop (𝓝 0))
    (base : ∀ k, F.State k) : Collapses F base := by
  intro δ hδ
  have hc : 0 < δ / (√n + 1) := by positivity
  filter_upwards [h.eventually_lt_const hc] with k hk z
  have hL := F.scale_cast_pos k
  rw [div_lt_iff₀ hL] at hk
  have h1 : ‖toE z.1 - toE (base k).1‖ ≤ √n * width F k := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, ‖(toE z.1 - toE (base k).1) i‖ ^ 2 ≤ ∑ _i : Fin n, (width F k : ℝ) ^ 2 := by
          refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h2 := width_le_iff.1 (le_refl (width F k)) z (base k) i
          have h3 : |((z.1 i - (base k).1 i : ℤ) : ℝ)| ≤ width F k := by exact_mod_cast h2
          simpa [Real.norm_eq_abs] using h3
      _ = (√n * width F k) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
  calc _ ≤ √n * width F k := h1
    _ ≤ (√n + 1) * (δ / (√n + 1) * F.scale k) := by
        have : (0 : ℝ) ≤ width F k := Nat.cast_nonneg _
        have := Real.sqrt_nonneg (n : ℝ)
        gcongr
        linarith
    _ = δ * F.scale k := by field_simp

/-- **`T_L(ε) = o(L²)` at every fixed accuracy** when the largest coordinate range is `o(L)`. -/
theorem tendsto_mixTime_of_width
    (h : Tendsto (fun k => (width F k : ℝ) / F.scale k) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop (𝓝 0) := by
  rcases le_total ε 1 with h1 | h1
  · obtain ⟨C, hC, hb⟩ := exists_mixTime_le D
    have h2 := (h.pow 2).const_mul (C * (1 + Real.log (1 / ε)))
    rw [zero_pow two_ne_zero, mul_zero] at h2
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
    rw [div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((hb F k ε hε h1).trans_eq (by ring)) (by positivity)
  · refine tendsto_const_nhds.congr fun k => ?_
    have h2 : F.mixTime k ε = 0 := Nat.le_zero.1
      (Profile.mixTime_le F ((Profile.worstTV_mem_Icc F k 0).2.trans h1))
    simp [h2]

/-- **Collapse to a point** (`Contract.PointCollapse`), without further hypotheses. -/
theorem pointCollapse (F : FiberFamily D) : Contract.PointCollapse F :=
  fun ⟨_, hb⟩ _ hε => tendsto_mixTime_of_width (Collapses.tendsto_width hb) hε

/-- The case of `K = {0}` in the form of the hypothesis of Chapter 4. -/
theorem tendsto_mixTime_of_hausdorff
    (h : Tendsto (fun k => Metric.hausdorffEDist (scaledFiber F base k) {0}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop (𝓝 0) :=
  pointCollapse F ⟨base, tendsto_hausdorffEDist_iff.1 h⟩ ε hε

/-- Fibers of bounded width: at a fixed accuracy the mixing times themselves are bounded. -/
theorem exists_mixTime_le_of_width_le {B : ℕ} (h : ∀ k, width F k ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ k, F.mixTime k ε ≤ T := by
  rcases le_total ε 1 with h1 | h1
  · obtain ⟨C, hC, hb⟩ := exists_mixTime_le D
    refine ⟨⌈C * (B : ℝ) ^ 2 * (1 + Real.log (1 / ε))⌉₊, fun k => ?_⟩
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε h1)
    refine Nat.cast_le.1 (((hb F k ε hε h1).trans ?_).trans (Nat.le_ceil _))
    have := h k
    gcongr
  · exact ⟨0, fun k => Profile.mixTime_le F ((Profile.worstTV_mem_Icc F k 0).2.trans h1)⟩

/-- Fibers of bounded width collapse. -/
theorem tendsto_width_of_width_le {B : ℕ} (h : ∀ k, width F k ≤ B) :
    Tendsto (fun k => (width F k : ℝ) / F.scale k) atTop (𝓝 0) := by
  have hL : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) (hL.const_div_atTop (B : ℝ))
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (h k)) (Nat.cast_nonneg _)

/-- There is no relative formula: no number `τ` satisfies `T_L(ε) ~ L² τ`. For `τ = 0` this uses the
convention `x / 0 = 0`. -/
theorem not_tendsto_ratio (h : Collapses F base) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    ¬ Tendsto (fun k => (F.mixTime k ε : ℝ) / ((F.scale k : ℝ) ^ 2 * τ)) atTop (𝓝 1) := by
  intro h1
  have h2 := (tendsto_mixTime_of_width h.tendsto_width hε).div_const τ
  simp only [div_div, zero_div] at h2
  exact zero_ne_one (tendsto_nhds_unique h2 h1)

end Collapse

/-! ### The projected path -/

section Path

open MeasureTheory

theorem nearestPoint_singleton {α : Type*} [MetricSpace α] (a x : α) :
    nearestPoint {a} x = a :=
  nearestPoint_mem isCompact_singleton (Set.singleton_nonempty a) x

/-- The law on `C([0, T], V)` of the walk from `z`, projected by `X` and interpolated linearly at the
multiples of `L⁻²`. `ScalingLimit.pathLaw` is the case `X = S.pos k`, see `pathLaw_eq`. -/
noncomputable def projLaw {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [BorelSpace V] (F : FiberFamily D) (k : ℕ) (T : ℝ) (X : F.State k → V) (z : F.State k) :
    Measure C(Set.Icc 0 T, V) :=
  ∑ a : Fin (⌈T * (F.scale k : ℝ) ^ 2⌉₊ + 1) → F.State k,
    ENNReal.ofReal (F.pathWeight k z a) •
      Measure.dirac (interp ((F.scale k : ℝ) ^ 2) T fun i => X (a i))

theorem pathLaw_eq {F : FiberFamily D} (S : ScalingLimit F) (k : ℕ) (T : ℝ) (z : F.State k) :
    S.pathLaw k T z = projLaw F k T (S.pos k) z := rfl

theorem interp_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (r T : ℝ) (N : ℕ)
    (v : V) : interp r T (fun _ : Fin (N + 1) => v) = ContinuousMap.const _ v := by
  ext t
  simp [interp]

/-- **Every projected path is constant.** With `K = {0}` the nearest-point map is `0`, and so is the
interpolated path along every sequence of states. -/
theorem projected_path_eq (F : FiberFamily D) (base : ∀ k, F.State k) (k : ℕ) (r T : ℝ) {N : ℕ}
    (a : Fin (N + 1) → F.State k) :
    interp r T (fun i => nearestPoint {(0 : E n)}
      ((F.scale k : ℝ)⁻¹ • (toE (a i).1 - toE (base k).1))) = ContinuousMap.const _ 0 := by
  simp only [nearestPoint_singleton]
  exact interp_const r T N 0

/-- The law of the projected path is the point mass at the constant path, for every `L`, every start
and every time interval. -/
theorem projLaw_eq_dirac (F : FiberFamily D) (base : ∀ k, F.State k) (k : ℕ) (T : ℝ)
    (z : F.State k) :
    projLaw F k T (fun w => nearestPoint {(0 : E n)}
      ((F.scale k : ℝ)⁻¹ • (toE w.1 - toE (base k).1))) z =
      Measure.dirac (ContinuousMap.const _ 0) := by
  simp only [projLaw, projected_path_eq]
  rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun a _ => F.pathWeight_nonneg k z a,
    F.sum_pathWeight, ENNReal.ofReal_one, one_smul]

end Path

/-! ### Accuracies depending on `L` -/

section Interval

open Test

/-- The width is `⌊√L⌋`. -/
theorem width_sqrtFamily (k : ℕ) : width sqrtFamily k = ⌊√(sqrtFamily.scale k : ℝ)⌋₊ := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, scale_sqrtFamily]
  refine le_antisymm (width_le_iff.2 fun z w i => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := exists_segState (L := Nat.sqrt (k + 1)) z
    obtain ⟨b, hb, rfl⟩ := exists_segState (L := Nat.sqrt (k + 1)) w
    rw [abs_le]
    fin_cases i <;> simp [segState] <;> omega
  · have h := width_le_iff.1 (le_refl (width sqrtFamily k))
      (segState (Nat.sqrt (k + 1)) (Nat.sqrt (k + 1)) le_rfl)
      (segState (Nat.sqrt (k + 1)) 0 (Nat.zero_le _)) 0
    simp only [segState, Matrix.cons_val_zero, Nat.cast_zero, sub_zero, Nat.abs_cast] at h
    exact_mod_cast h

/-- The interval family collapses. -/
theorem tendsto_width_sqrtFamily :
    Tendsto (fun k => (width sqrtFamily k : ℝ) / sqrtFamily.scale k) atTop (𝓝 0) := by
  have hL : Tendsto (fun k => √(sqrtFamily.scale k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp sqrtFamily.tendsto_scale)
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hL.inv_tendsto_atTop
  have h0 := sqrtFamily.scale_cast_pos k
  rw [width_sqrtFamily, Pi.inv_apply, div_le_iff₀ h0]
  refine (Nat.floor_le (Real.sqrt_nonneg _)).trans_eq ?_
  rw [inv_mul_eq_div, Real.div_sqrt]

/-- **At the accuracy `exp (-L)` the mixing time is of order `L²`.** -/
theorem mixTime_sqrtFamily : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ k in atTop,
    c * (sqrtFamily.scale k : ℝ) ^ 2 ≤ sqrtFamily.mixTime k (Real.exp (-(sqrtFamily.scale k : ℝ))) ∧
      sqrtFamily.mixTime k (Real.exp (-(sqrtFamily.scale k : ℝ))) ≤
        C * (sqrtFamily.scale k : ℝ) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_mixTime_le segData
  refine ⟨1 / 20, 2 * C, by norm_num, by positivity, ?_⟩
  filter_upwards [sqrtFamily.tendsto_scale.eventually_ge_atTop 4] with k hk
  set L : ℝ := (sqrtFamily.scale k : ℝ) with hL
  have hL4 : (4 : ℝ) ≤ L := by rw [hL]; exact_mod_cast hk
  have hε1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor
  · set T := sqrtFamily.mixTime k (Real.exp (-L))
    have h1 := (exp_le_worstTV k T).trans
      (worstTV_mixTime_le sqrtFamily k (Real.exp_pos (-L)) hε1)
    have h2 : Real.exp (-(10 * T / L)) ≤ Real.exp (2 - L) := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [show 2 - L = 2 + -L by ring, Real.exp_add]
      nlinarith [Real.exp_pos (-L)]
    have h3 : L - 2 ≤ 10 * T / L := by linarith [Real.exp_le_exp.1 h2]
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith
  · refine (hb sqrtFamily k _ (Real.exp_pos _) hε1).trans ?_
    have hw : (width sqrtFamily k : ℝ) ^ 2 ≤ L := by
      rw [width_sqrtFamily]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
        (Real.sq_sqrt (by linarith))
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    calc C * (width sqrtFamily k : ℝ) ^ 2 * (1 + L) ≤ C * L * (1 + L) := by gcongr
      _ ≤ 2 * C * L ^ 2 := by nlinarith [mul_pos hC (show 0 < L by linarith)]

/-- The same statement as `T_L(exp (-L)) = Θ(L²)`. -/
theorem mixTime_sqrtFamily_isTheta :
    (fun k => (sqrtFamily.mixTime k (Real.exp (-(sqrtFamily.scale k : ℝ))) : ℝ)) =Θ[atTop]
      fun k => (sqrtFamily.scale k : ℝ) ^ 2 := by
  obtain ⟨c, C, hc, -, h⟩ := mixTime_sqrtFamily
  refine ⟨.of_bound C (h.mono fun k hk => ?_), .of_bound c⁻¹ (h.mono fun k hk => ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hk.2
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hk.1

/-- **Convergence of the scaled times at every fixed accuracy does not extend to varying
accuracies.** Along the intervals of width `⌊√L⌋` the scaled mixing time tends to zero at every
fixed accuracy, but not at the accuracies `exp (-L)`. -/
theorem varying_accuracy :
    (∀ ε > 0, Tendsto (fun k => (sqrtFamily.mixTime k ε : ℝ) / (sqrtFamily.scale k : ℝ) ^ 2)
      atTop (𝓝 0)) ∧
    ¬ Tendsto (fun k => (sqrtFamily.mixTime k (Real.exp (-(sqrtFamily.scale k : ℝ))) : ℝ) /
      (sqrtFamily.scale k : ℝ) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun ε hε => tendsto_mixTime_of_width tendsto_width_sqrtFamily hε, fun h => ?_⟩
  obtain ⟨c, C, hc, -, h1⟩ := mixTime_sqrtFamily
  obtain ⟨k, h2, h3⟩ := ((h.eventually_lt_const hc).and h1).exists
  rw [div_lt_iff₀ (pow_pos (sqrtFamily.scale_cast_pos k) 2)] at h2
  exact absurd h3.1 (not_le.2 h2)

end Interval

end ReflectedFiber.Collapse
