import ReflectedFiber.Consequences.Prescribed
import ReflectedFiber.Consequences.Prescribed.Interval
import ReflectedFiber.NeumannSpectral.Existence
import ReflectedFiber.Spectrum.Eigenvalues
import ReflectedFiber.Test.Cell

/-!
# Small accuracies from the midpoint of an interval

`paper/consequences.tex`, line 25, second to fourth sentence: relative convergence over arbitrarily
small tolerances can fail for a prescribed start, even on an interval.

* `PrescribedPrecision`: the statement that fails. It is `PrecisionLimit` for a prescribed start.
* `eventually_lt_ratio`: on the interval, for states at most one site off center and the accuracy
  `ε_L = L ^ (-p)`, the ratio of the two mixing times is eventually above every `r < 4 (p - 1) / p`.
* `not_tendsto_ratio`: hence the ratio does not tend to one if `p > 4 / 3`.
* `not_prescribedPrecision`, `exists_counterexample`: `PrescribedPrecision` is false.

The limit started at the midpoint does not see the first Neumann mode. By folding, its distance at
time `t` is that of a start at an endpoint at time `4 t`, so it decays at least at the rate
`4 (π² / 4)`. The states of the walk have a component of order `1 / L` in the first mode, which decays
at the rate `π² / 4`.

The exact asymptotics `max {(p - 1) / β, p / (4 β)}` of `paper/spectra.tex`, line 99, for the walk
are not proved here, only the lower bound `(p - 1) / β` which the counterexample needs.
-/

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Prescribed

open Body Contract Test

/-- Relative convergence for a prescribed start, uniformly over all `0 < ε ≤ ε₀`. This is the
analogue of `PrecisionLimit`. **It is false in general**, see `exists_counterexample`. -/
def PrescribedPrecision {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    (q : ℝ → S.V → S.V → ℝ) : Prop :=
  ∀ (z : ∀ k, F.State k) (x : S.V), Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x) →
    ∀ ε₀, 0 < ε₀ → ε₀ < 1 → ∀ δ > 0, ∀ᶠ k in atTop, ∀ ε, 0 < ε → ε ≤ ε₀ →
      |(F.mixTimeFrom k (z k) ε : ℝ) /
        ((F.scale k : ℝ) ^ 2 * Body.mixTimeFrom S.body q x ε) - 1| < δ

/-! ### Positions -/

/-- The midpoint of the limiting interval. -/
noncomputable def mid : segLimit.V :=
  ⟨segPoint (1 / 2), segLimit.K_subset_V ⟨1 / 2, by norm_num, rfl⟩⟩

theorem scaled_st (k i : ℕ) (h : i ≤ k + 1) :
    segLimit.scaled k (st k i h) = segPoint ((i : ℝ) / (k + 1 : ℕ)) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  ext j
  rw [ScalingLimit.scaled_apply]
  have hs : (segFamily.scale k : ℝ) = (k + 1 : ℕ) := rfl
  have hb : segLimit.base k = st k 0 (Nat.zero_le _) := rfl
  rw [hs, hb]
  fin_cases j <;> simp [st, segState, segPoint]
  field_simp

/-- States whose relative position tends to `1 / 2` converge to the midpoint. -/
theorem tendsto_pos_mid {i : ℕ → ℕ} (hi : ∀ k, i k ≤ k + 1)
    (hlim : Tendsto (fun k => (i k : ℝ) / (k + 1 : ℕ)) atTop (𝓝 (1 / 2))) :
    Tendsto (fun k => segLimit.pos k (st k (i k) (hi k))) atTop (𝓝 mid) := by
  rw [tendsto_subtype_rng]
  have h1 : ∀ k, (segLimit.pos k (st k (i k) (hi k)) : E 2) =
      segPoint ((i k : ℝ) / (k + 1 : ℕ)) := fun k => by
    have hmem : segPoint ((i k : ℝ) / (k + 1 : ℕ)) ∈ segLimit.K := by
      refine ⟨_, ⟨by positivity, ?_⟩, rfl⟩
      rw [div_le_one (by positivity)]
      exact_mod_cast hi k
    have h2 := dist_nearestPoint_le segLimit.isCompact (segLimit.scaled k (st k (i k) (hi k))) hmem
    rw [scaled_st, dist_self] at h2
    have h3 := dist_le_zero.1 h2
    change nearestPoint segLimit.K (segLimit.scaled k _) = _
    rw [scaled_st]
    exact h3.symm
  simp only [h1]
  exact (continuous_segPoint.tendsto _).comp hlim

theorem tendsto_half_div (c : ℕ) :
    Tendsto (fun k : ℕ => (((k + 1) / 2 + c : ℕ) : ℝ) / (k + 1 : ℕ)) atTop (𝓝 (1 / 2)) := by
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / 2 - 1 * (1 / ((k : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (h1.const_mul 1)
  have h3 : Tendsto (fun k : ℕ => (1 : ℝ) / 2 + c * (1 / ((k : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (h1.const_mul (c : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h3 (fun k => ?_) fun k => ?_
  · have h4 : ((k : ℝ) + 1) ≤ 2 * (((k + 1) / 2 + c : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show k + 1 ≤ 2 * ((k + 1) / 2 + c) + 2 by omega)
    push_cast at h4 ⊢
    field_simp
    linarith
  · have h4 : 2 * (((k + 1) / 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show 2 * ((k + 1) / 2) ≤ k + 1 by omega)
    push_cast at h4 ⊢
    field_simp
    linarith

/-- The state next to the center: `n / 2 + 1` on `0, …, n`. For even `n` it is one site off the
midpoint, for odd `n` half a site. -/
def start (k : ℕ) : segFamily.State k := st k ((k + 1) / 2 + 1) (by omega)

theorem tendsto_start : Tendsto (fun k => segLimit.pos k (start k)) atTop (𝓝 mid) :=
  tendsto_pos_mid (fun k => by omega) (tendsto_half_div 1)

/-! ### The limit from the midpoint -/

section Limit

variable {C : segLimit.V →L[ℝ] segLimit.V} {q : ℝ → segLimit.V → segLimit.V → ℝ}

/-- **Folding in the limit.** The first Neumann mode is absent at the midpoint. -/
theorem tv_mid_le (hC : IsEffective segLimit segLabels C) (h : IsHeatKernel segLimit.body C q)
    {t : ℝ} (ht : 0 < t) :
    Body.tv segLimit.body q t mid ≤ Body.worstTV segLimit.body q (4 * t) := by
  have hk := Kernel.kernelLimit segLimit segLabels hC h
  have hz0 := tendsto_pos_mid (i := fun k => (k + 1) / 2 + 0) (fun k => by omega)
    (tendsto_half_div 0)
  have h1 := density_close h hk hz0 ht
  have h2 := density_close h hk tendsto_start ht
  have h3 := tendsto_average_density h ht (mem_body_of_tendsto tendsto_start)
    (a := fun k w => 1 / 2 * (segFamily.density k (segFamily.clock k t)
      (st k ((k + 1) / 2 + 0) (by omega)) w + segFamily.density k (segFamily.clock k t) (start k) w))
    fun ε hε => by
      filter_upwards [h1 ε hε, h2 ε hε] with k h4 h5 w
      have h6 := abs_lt.1 (h4 w)
      have h7 := abs_lt.1 (h5 w)
      rw [abs_lt]
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have hsub : Tendsto (fun r : ℕ => 2 * r + 2) atTop atTop :=
    tendsto_atTop_mono (fun r => show r ≤ 2 * r + 2 by omega) tendsto_id
  have h4 := h3.comp hsub
  have h5 := Profile.tendsto_worstTV (Compact.measureLimit segLimit)
    (Columns.interior_nonempty segLimit) h (kernelProperties segLimit segLabels hC h) hk
    (show 0 < 4 * t by positivity)
  refine le_of_tendsto_of_tendsto' h4 h5 fun r => ?_
  have e1 : ∀ (c : ℕ) (hc : (2 * r + 2 + 1) / 2 + c ≤ 2 * r + 2 + 1),
      st (2 * r + 2) ((2 * r + 2 + 1) / 2 + c) hc = st (2 * r + 2) (r + 1 + c) (by omega) := by
    intro c hc
    congr 1
    omega
  have e2 := center_tv r (segFamily.clock (2 * r + 2) t)
  simp only [Function.comp_def, start, e1]
  refine e2.trans_le ((Profile.tv_le_worstTV' _ _ _ _).trans (Profile.worstTV_antitone segFamily r ?_))
  refine Nat.floor_mono ?_
  have e3 : (segFamily.scale r : ℝ) = r + 1 := by
    change ((r + 1 : ℕ) : ℝ) = _; push_cast; rfl
  have e4 : (segFamily.scale (2 * r + 2) : ℝ) = 2 * r + 3 := by
    change ((2 * r + 2 + 1 : ℕ) : ℝ) = _; push_cast; ring
  rw [e3, e4]
  have h6 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg ht.le h6]

/-- `L² (1 - lam)` tends to `π² / 4`. -/
theorem tendsto_lam : Tendsto (fun k => (segFamily.scale k : ℝ) ^ 2 * (1 - lam k)) atTop
    (𝓝 (Real.pi ^ 2 / 4)) := by
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    simp only [one_div]
    exact this.inv_tendsto_atTop
  have h2 : Tendsto (fun k : ℕ => Real.pi / 2 * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using h1.const_mul (Real.pi / 2)
  have h3 : Tendsto (fun k : ℕ => Real.sinc (Real.pi / 2 * (1 / ((k : ℝ) + 2)))) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).comp h2
    rw [Real.sinc_zero] at this
    exact this
  have h4 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 2)) * (Real.pi / 2) *
      Real.sinc (Real.pi / 2 * (1 / ((k : ℝ) + 2)))) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 4)) := by
    have h5 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const (Real.pi / 2)).mul h3).pow 2
    convert h5 using 2
    ring
  refine h4.congr fun k => ?_
  have hN : (k : ℝ) + 2 ≠ 0 := by positivity
  have hx : Real.pi / 2 * (1 / ((k : ℝ) + 2)) ≠ 0 := by positivity
  have hs : (segFamily.scale k : ℝ) = k + 1 := by
    change ((k + 1 : ℕ) : ℝ) = _; push_cast; rfl
  have hc : Real.cos (Real.pi / (k + 2)) =
      1 - 2 * Real.sin (Real.pi / 2 * (1 / ((k : ℝ) + 2))) ^ 2 := by
    rw [show Real.pi / ((k : ℝ) + 2) = 2 * (Real.pi / 2 * (1 / ((k : ℝ) + 2))) by ring,
      Real.cos_two_mul, Real.cos_sq']
    ring
  rw [Real.sinc_of_ne_zero hx, lam, hc, hs]
  field_simp
  ring

/-- The first positive eigenvalue of the limit is at least `π² / 4` (it is equal to it). -/
theorem le_beta (hC : IsEffective segLimit segLabels C) {β : ℕ → ℝ} {u : ℕ → segLimit.V → ℝ}
    (hs : IsSpectrum segLimit.body C β u) : Real.pi ^ 2 / 4 ≤ β 1 := by
  refine le_of_tendsto_of_tendsto' tendsto_lam (Spectrum.first_eigenvalue segLimit segLabels hC hs).2
    fun k => ?_
  have hL : (0 : ℝ) < (segFamily.scale k : ℝ) ^ 2 := pow_pos (segFamily.scale_cast_pos k) 2
  have h1 := theta_le_lam k
  rw [Precision.theta, sub_le_comm, le_div_iff₀ hL] at h1
  linarith

/-- The distance from the midpoint decays at least at the rate `π²`, four times the rate of the
worst start. -/
theorem exists_tv_mid_le (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) : ∃ A, 1 ≤ A ∧ ∀ t > 0,
      Body.tv segLimit.body q t mid ≤ A * Real.exp (-(Real.pi ^ 2 * t)) := by
  have := Profile.nontrivial_V segLimit
  have hK := segLimit.isCompact_body
  have hc := Profile.convex_body segLimit
  have hi := Columns.interior_nonempty segLimit
  obtain ⟨β, u, hs⟩ := Neumann.exists_isSpectrum hC.toIsPosDef hK hc hi
  obtain ⟨A, hA, hb⟩ := Precision.worst_bounds_body hK hc hi hC.toIsPosDef h
    (kernelProperties segLimit segLabels hC h) hs
  refine ⟨A, hA, fun t ht => (tv_mid_le hC h ht).trans ((hb (4 * t) (by positivity)).2.trans ?_)⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (one_pos.trans_le hA).le
  have := mul_le_mul_of_nonneg_right (le_beta hC hs) ht.le
  linarith

/-- An upper bound for the mixing time of the limit from the midpoint. -/
theorem exists_mixTimeFrom_mid_le (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) : ∃ A, 0 ≤ A ∧ ∀ ε, 0 < ε → ε < 1 →
      Real.pi ^ 2 * Body.mixTimeFrom segLimit.body q mid ε ≤ Real.log (1 / ε) + A := by
  obtain ⟨A, hA, hb⟩ := exists_tv_mid_le hC h
  refine ⟨Real.log A, Real.log_nonneg hA, fun ε h0 h1 => ?_⟩
  have hA0 : 0 < A := one_pos.trans_le hA
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have h2 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div h0).2 h1)
  have h3 := Real.log_nonneg hA
  have ht : 0 < (Real.log (1 / ε) + Real.log A) / Real.pi ^ 2 := by positivity
  have h4 : Body.mixTimeFrom segLimit.body q mid ε ≤
      (Real.log (1 / ε) + Real.log A) / Real.pi ^ 2 := by
    refine csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨ht, (hb _ ht).trans_eq ?_⟩
    rw [mul_div_cancel₀ _ hpi.ne', neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log (by positivity), Real.exp_log hA0]
    field_simp
  rwa [le_div_iff₀' hpi] at h4

end Limit

/-! ### The walk next to the midpoint -/

/-- The walk on a fiber reaches every accuracy. -/
theorem exists_tv_le {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {k : ℕ} (h : 1 < F.card k)
    (z : F.State k) {ε : ℝ} (hε : 0 < ε) : ∃ i, F.tv k i z ≤ ε := by
  obtain ⟨h0, h1, -, -⟩ := Precision.gap h
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have hB : ∀ z w, F.density k 0 z w ≤ F.card k := fun z w => by
    rw [FiberFamily.density, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (((F.card k : ℝ) + 1) / 2)
  rw [mul_zero] at h2
  obtain ⟨i, hi⟩ := (h2.eventually_lt_const hε).exists
  exact ⟨0 + i, (Profile.tv_le_worstTV' F k _ z).trans ((Precision.worst_upper h hB i).trans hi.le)⟩

/-- The component of the start in the first mode is at least `1 / (L + 1)`. -/
theorem le_mode_start (k : ℕ) : 1 / ((k : ℝ) + 2) ≤ |mode k (idx (start k))| := by
  have hN : (0 : ℝ) < k + 2 := by positivity
  set i := (k + 1) / 2 + 1 with hi
  have h1 : (k : ℝ) + 3 ≤ 2 * i + 1 := by
    exact_mod_cast (show k + 3 ≤ 2 * i + 1 by omega)
  have h2 : 2 * (i : ℝ) + 1 ≤ k + 4 := by
    exact_mod_cast (show 2 * i + 1 ≤ k + 4 by omega)
  set y := (2 * (i : ℝ) + 1 - (k + 2)) / (k + 2) with hy
  have hy1 : 1 / ((k : ℝ) + 2) ≤ y := div_le_div_of_nonneg_right (by linarith) hN.le
  have hy2 : y ≤ 1 := (div_le_one hN).2 (by linarith [k.cast_nonneg (α := ℝ)])
  have hy0 : 0 < y := (by positivity : (0 : ℝ) < 1 / (k + 2)).trans_le hy1
  have hpi := Real.pi_pos
  have e : mode k (idx (start k)) = -Real.sin (Real.pi / 2 * y) := by
    have e0 : idx (start k) = (i : ℤ) := idx_st _ _ _
    rw [e0, mode, ← Real.cos_add_pi_div_two, Int.cast_natCast, hy]
    congr 1
    field_simp
    ring
  have h3 := Real.mul_le_sin (x := Real.pi / 2 * y) (by positivity)
    (mul_le_of_le_one_right (by positivity) hy2)
  rw [show 2 / Real.pi * (Real.pi / 2 * y) = y by field_simp] at h3
  rw [e, abs_neg]
  exact hy1.trans (h3.trans (le_abs_self _))

/-- The rate of the first mode. -/
noncomputable def rho (k : ℕ) : ℝ := -(segFamily.scale k : ℝ) ^ 2 * Real.log (lam k)

theorem rho_pos (k : ℕ) : 0 < rho k := by
  rw [rho, neg_mul, ← mul_neg]
  exact mul_pos (pow_pos (segFamily.scale_cast_pos k) 2)
    (neg_pos.2 (Real.log_neg (by linarith [half_le_lam k]) (lam_lt_one k)))

theorem tendsto_rho : Tendsto rho atTop (𝓝 (Real.pi ^ 2 / 4)) := by
  refine (Precision.tendsto_rate_of segFamily.scale_cast_pos
    (tendsto_natCast_atTop_atTop.comp segFamily.tendsto_scale) tendsto_lam).congr fun k => ?_
  have hL : (segFamily.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (segFamily.scale_cast_pos k) 2).ne'
  rw [mul_div_cancel_left₀ _ hL, sub_sub_cancel, rho]

/-- A lower bound for the mixing time of the walk next to the midpoint. The small component in the
first mode costs only `log (L + 1)`. -/
theorem le_mixTimeFrom_start (k : ℕ) {ε : ℝ} (h0 : 0 < ε) :
    Real.log (1 / ε) - Real.log (2 * (k + 2)) ≤
      rho k * ((segFamily.mixTimeFrom k (start k) ε : ℝ) / (segFamily.scale k : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < k + 2 := by positivity
  have hL : (segFamily.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (segFamily.scale_cast_pos k) 2).ne'
  have hl : 0 < lam k := by linarith [half_le_lam k]
  set T := segFamily.mixTimeFrom k (start k) ε
  have h1 : segFamily.tv k T (start k) ≤ ε :=
    Nat.sInf_mem (s := {i | segFamily.tv k i (start k) ≤ ε})
      (exists_tv_le (by rw [card_seg]; omega) (start k) h0)
  have h2 := abs_eigen_le_tv (P_mulVec_mode k) (lam_lt_one k).ne
    (fun z => Real.abs_cos_le_one _) T (start k)
  rw [abs_of_pos hl] at h2
  have h3 : lam k ^ T * (1 / ((k : ℝ) + 2)) ≤ 2 * ε :=
    (mul_le_mul_of_nonneg_left (le_mode_start k) (pow_nonneg hl.le T)).trans
      (h2.trans (by linarith))
  have h4 : lam k ^ T ≤ ε * (2 * (k + 2)) := by
    rw [mul_one_div, div_le_iff₀ hN] at h3
    linarith
  have h5 := Real.log_le_log (pow_pos hl T) h4
  rw [Real.log_pow, Real.log_mul h0.ne' (by positivity)] at h5
  have e : rho k * ((T : ℝ) / (segFamily.scale k : ℝ) ^ 2) = -(T * Real.log (lam k)) := by
    rw [rho, neg_mul, neg_mul, mul_comm (_ ^ 2), mul_assoc, mul_div_cancel₀ _ hL, mul_comm]
  rw [e, one_div, Real.log_inv]
  linarith

/-! ### The counterexample -/

section Counterexample

variable {C : segLimit.V →L[ℝ] segLimit.V} {q : ℝ → segLimit.V → segLimit.V → ℝ}

/-- The accuracy `L ^ (-p)`. -/
noncomputable def level (p : ℝ) (k : ℕ) : ℝ := (segFamily.scale k : ℝ) ^ (-p)

theorem level_pos (p : ℝ) (k : ℕ) : 0 < level p k := Real.rpow_pos_of_pos (segFamily.scale_cast_pos k) _

theorem tendsto_level {p : ℝ} (hp : 0 < p) : Tendsto (level p) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.comp segFamily.tendsto_scale)

theorem log_level (p : ℝ) (k : ℕ) :
    Real.log (1 / level p k) = p * Real.log (segFamily.scale k) := by
  rw [level, one_div, Real.log_inv, Real.log_rpow (segFamily.scale_cast_pos k)]
  ring

/-- **The ratio at the accuracy `L ^ (-p)`.** For the walk next to the center of `0, …, L` and the
diffusion from the midpoint it is eventually above every number below `4 (p - 1) / p`. -/
theorem eventually_lt_ratio (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : r < 4 * (p - 1) / p) :
    ∀ᶠ k in atTop, r < (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body q mid (level p k)) := by
  have hp0 : 0 < p := one_pos.trans hp
  obtain ⟨A, hA, hb⟩ := exists_mixTimeFrom_mid_le hC h
  have hu : Tendsto (fun k => Real.log (segFamily.scale k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp segFamily.tendsto_scale)
  have hpi : (0 : ℝ) < Real.pi ^ 2 / 4 := by positivity
  -- the lower bound for the ratio and its limit
  have hlim : Tendsto (fun k => Real.pi ^ 2 / rho k *
      ((p - 1 - Real.log 4 / Real.log (segFamily.scale k)) /
        (p + A / Real.log (segFamily.scale k)))) atTop (𝓝 (4 * (p - 1) / p)) := by
    have h1 := (tendsto_const_nhds (x := Real.pi ^ 2)).div tendsto_rho hpi.ne'
    have h2 := ((tendsto_const_nhds (x := p - 1)).sub (hu.const_div_atTop (Real.log 4))).div
      ((tendsto_const_nhds (x := p)).add (hu.const_div_atTop A)) (by simpa using hp0.ne')
    convert h1.mul h2 using 2
    have := Real.pi_pos.ne'
    simp only [sub_zero, add_zero]
    field_simp
  filter_upwards [hlim.eventually_const_lt hr,
    hu.eventually_gt_atTop 0, hu.eventually_gt_atTop (Real.log 4 / (p - 1)),
    (tendsto_level hp0).eventually_lt_const one_pos] with k h1 h3 h4 h5
  refine h1.trans_le ?_
  have h2' := rho_pos k
  set v := Real.log (segFamily.scale k) with hv
  have h6 := le_mixTimeFrom_start k (level_pos p k)
  have h7 := hb _ (level_pos p k) h5
  rw [log_level] at h6 h7
  have h8 := (mixTimeFrom_spec segLabels hC h tendsto_start ⟨level_pos p k, h5⟩).1
  set τ := Body.mixTimeFrom segLimit.body q mid (level p k)
  set T : ℝ := (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) / (segFamily.scale k : ℝ) ^ 2
  -- `2 (L + 1) ≤ 4 L`
  have h9 : Real.log (2 * ((k : ℝ) + 2)) ≤ Real.log 4 + v := by
    have hs : (segFamily.scale k : ℝ) = k + 1 := by
      change ((k + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hv, ← Real.log_mul four_ne_zero (segFamily.scale_cast_pos k).ne', hs]
    exact Real.log_le_log (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])
  have h10 : 0 < (p - 1) * v - Real.log 4 := by
    rw [div_lt_iff₀ (sub_pos.2 hp)] at h4
    linarith
  have h11 : (p - 1) * v - Real.log 4 ≤ rho k * T := by linarith
  have h12 : 0 < p * v + A := by positivity
  have hT : ((p - 1) * v - Real.log 4) / rho k ≤ T := by
    rwa [div_le_iff₀' h2']
  have hτ : τ ≤ (p * v + A) / Real.pi ^ 2 := by
    rwa [le_div_iff₀' (by positivity)]
  rw [← div_div]
  change _ ≤ T / τ
  calc _ = ((p - 1) * v - Real.log 4) / rho k / ((p * v + A) / Real.pi ^ 2) := by
        field_simp
    _ ≤ T / τ := div_le_div₀ ((div_nonneg h10.le h2'.le).trans hT) hT h8 hτ

/-- **The ratio does not tend to one** at the accuracy `L ^ (-p)`, for every `p > 4 / 3`. -/
theorem not_tendsto_ratio (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) {p : ℝ} (hp : 4 / 3 < p) :
    ¬ Tendsto (fun k => (segFamily.mixTimeFrom k (start k) (level p k) : ℝ) /
      ((segFamily.scale k : ℝ) ^ 2 * Body.mixTimeFrom segLimit.body q mid (level p k)))
      atTop (𝓝 1) := by
  intro hlim
  have hp0 : 0 < p := by linarith
  have h1 : 1 < 4 * (p - 1) / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  obtain ⟨r, h2, h3⟩ := exists_between h1
  obtain ⟨k, h4, h5⟩ := ((eventually_lt_ratio hC h (by linarith) h3).and
    (hlim.eventually_lt_const h2)).exists
  exact lt_asymm h4 h5

/-- **Relative convergence over all small accuracies fails** for a start at the midpoint. -/
theorem not_prescribedPrecision (hC : IsEffective segLimit segLabels C)
    (h : IsHeatKernel segLimit.body C q) : ¬ PrescribedPrecision segLimit q := by
  intro hP
  refine not_tendsto_ratio hC h (p := 2) (by norm_num) (Metric.tendsto_nhds.2 fun δ hδ => ?_)
  filter_upwards [hP start mid tendsto_start (1 / 2) (by norm_num) (by norm_num) δ hδ,
    (tendsto_level two_pos).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with k h1 h2
  exact h1 _ (level_pos 2 k) h2.le

end Counterexample

/-- **The counterexample**, with all data. Prescribed starts converge at every fixed accuracy, but
not relatively and uniformly over all small accuracies. -/
theorem exists_counterexample : ∃ (D : MoveData 1 2) (F : FiberFamily D) (S : ScalingLimit F)
    (Λ : BoundedLabels F) (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ),
    IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧ PrescribedStart S q ∧
      ¬ PrescribedPrecision S q := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA segLimit segLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel segLimit.isCompact_body
    (Profile.convex_body segLimit) (Columns.interior_nonempty segLimit) hC.toIsPosDef
  exact ⟨_, _, segLimit, segLabels, C, q, hC, hq, prescribedStart segLimit segLabels hC hq,
    not_prescribedPrecision hC hq⟩

end ReflectedFiber.Prescribed
