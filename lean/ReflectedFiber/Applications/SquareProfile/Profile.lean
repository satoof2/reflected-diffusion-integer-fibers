import ReflectedFiber.Applications.SquareProfile.Kernel

/-! `th:profile` (`paper/square.tex`, lines 241–254; proof in `paper/evolution.tex`, lines 109–146):
all starting tables, all `t ≥ 0`, and the first passage times. -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open Filter Set MeasureTheory Topology ThinMargins SquareMesh
open SquareBridge (relativeBody translate center bodyUniform)

variable (k : ℕ) [Nontrivial (Fin k)]

/-! ### The distances -/

/-- `D_n(a,m)`: total variation distance to the uniform law after `m` attempted steps from `a`. -/
def D {n : ℕ} (hn : 0 < n) (a : Point k n) (m : ℕ) : ℝ :=
  1/2 * ∑ w, |((mesh k n hn).P ^ m) a w - (Fintype.card (Point k n) : ℝ)⁻¹|

/-- `T_n(a,α)`: the first step with distance at most `α`. -/
def T {n : ℕ} (hn : 0 < n) (a : Point k n) (α : ℝ) : ℕ := sInf {m | D k hn a m ≤ α}

/-- `F_k(x,t)`: distance to equilibrium of reflected Brownian motion with generator `Δ`, equal to
one at time zero. -/
def F (x : SquareBridge.E k) (t : ℝ) : ℝ :=
  UniformTV.limitTV (relativeBody k 1) (heat k) t (rel k x)

/-- `τ_k(x,α)`. -/
def tau (x : SquareBridge.E k) (α : ℝ) : ℝ := sInf {t | 0 ≤ t ∧ F k x t ≤ α}

theorem F_zero (x : SquareBridge.E k) : F k x 0 = 1 := UniformTV.limitTV_zero _

theorem F_of_pos (x : SquareBridge.E k) {t : ℝ} (ht : 0 < t) :
    F k x t = Body.tv (relativeBody k 1) (heat k) t (rel k x) := UniformTV.limitTV_of_pos ht _

/-- For `t > 0` the distance is half the integral over the polytope. -/
theorem F_eq (x : SquareBridge.E k) {t : ℝ} (ht : 0 < t) :
    F k x t = 1/2 * ∫ y, |heatE k t x y - 1| ∂bodyUniform k 1 := by
  have e1 : MeasurableEmbedding (translate (k := k) 1) := by
    refine Topology.IsClosedEmbedding.measurableEmbedding ?_
    refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun u v => ?_)
    rw [coe_translate, coe_translate, dist_add_left]; rfl
  rw [F_of_pos k x ht, Body.tv, bodyUniform, e1.integral_map]
  simp only [heatE, rel_translate]
  rfl

theorem tau_eq (x : SquareBridge.E k) {α : ℝ} (hα : α < 1) :
    tau k x α = Body.mixTimeFrom (relativeBody k 1) (heat k) (rel k x) α := by
  rw [tau, Body.mixTimeFrom]
  congr 1
  ext t
  constructor
  · rintro ⟨h0,h1⟩
    rcases h0.lt_or_eq with h | rfl
    · exact ⟨h, by rwa [F_of_pos k x h] at h1⟩
    · rw [F_zero] at h1; linarith
  · rintro ⟨h0,h1⟩
    exact ⟨h0.le, by rwa [F_of_pos k x h0]⟩

/-! ### Comparison with the family of fibers -/

section Family
variable {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)

theorem tv_family (m i : ℕ) (z : (family k N N hN hlim).State m) :
    (family k N N hN hlim).tv m i z = D k (hN m) (toPoint k m z) i := by
  refine congrArg (1/2 * ·) ((Finset.sum_congr rfl fun w _ => ?_).trans
    ((toPoint k m).sum_comp fun w => |((mesh k (N m) (hN m)).P ^ i) (toPoint k m z) w -
      (Fintype.card (Point k (N m)) : ℝ)⁻¹|))
  rw [toPoint_pow k m (hN m), toPoint_card]

theorem mixTime_family (m : ℕ) (z : (family k N N hN hlim).State m) (α : ℝ) :
    (family k N N hN hlim).mixTimeFrom m z α = T k (hN m) (toPoint k m z) α := by
  simp only [FiberFamily.mixTimeFrom, T, tv_family]

theorem limitTV_limit {t : ℝ} {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    UniformTV.limitTV (limit k hN hlim).body (limitHeat k hN hlim) t (fwd k hN hlim x) =
      F k x (t / SquareBridge.d k) := by
  simp only [F, UniformTV.limitTV, div_pos_iff_of_pos_right (d_pos k), tv_limitHeat,
    unshift_fwd k hN hlim hx]

open scoped Pointwise in
theorem mixTimeFrom_limit {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) {α : ℝ}
    (hα : α < 1) : Body.mixTimeFrom (limit k hN hlim).body (limitHeat k hN hlim)
      (fwd k hN hlim x) α = SquareBridge.d k * tau k x α := by
  have hd := d_pos k
  have h : {t | 0 < t ∧ Body.tv (limit k hN hlim).body (limitHeat k hN hlim) t
      (fwd k hN hlim x) ≤ α} = (SquareBridge.d k : ℝ) •
        {t | 0 < t ∧ Body.tv (relativeBody k 1) (heat k) t (rel k x) ≤ α} := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ hd.ne']
    simp only [mem_ofPred_eq, smul_eq_mul, inv_mul_eq_div, div_pos_iff_of_pos_right hd,
      tv_limitHeat, unshift_fwd k hN hlim hx]
  rw [tau_eq k x hα, Body.mixTimeFrom, h, Real.sInf_smul_of_nonneg hd.le, smul_eq_mul]
  rfl

end Family

private theorem hN₁ (m : ℕ) : 0 < m+1 := m.succ_pos
private theorem hlim₁ : Tendsto (fun m : ℕ => m+1) atTop atTop := tendsto_add_atTop_nat 1

/-- For `0 < α < 1` the level is reached at exactly one time, which is `τ_k(x,α) > 0`. -/
theorem tau_spec {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) {α : ℝ} (h0 : 0 < α)
    (h1 : α < 1) : 0 < tau k x α ∧ F k x (tau k x α) = α ∧ StrictAntiOn (F k x) (Ioi 0) := by
  have hd := d_pos k
  have hC := effective k hN₁ hlim₁
  have hh := limitHeat_spec k hN₁ hlim₁
  obtain ⟨z,hz⟩ := UniformTV.exists_states_tendsto (limit k hN₁ hlim₁) (fwd_mem k hN₁ hlim₁ hx)
  obtain ⟨a,b⟩ := Prescribed.mixTimeFrom_spec (labels k hN₁ hlim₁) hC hh hz ⟨h0,h1⟩
  rw [mixTimeFrom_limit k hN₁ hlim₁ hx h1] at a b
  have a' : 0 < tau k x α := (mul_pos_iff_of_pos_left hd).1 a
  refine ⟨a', ?_, fun s hs t ht hst => ?_⟩
  · rw [tv_limitHeat, unshift_fwd k hN₁ hlim₁ hx, mul_div_cancel_left₀ _ hd.ne',
      ← F_of_pos k x a'] at b
    exact b
  · have h : Body.tv (limit k hN₁ hlim₁).body (limitHeat k hN₁ hlim₁) (SquareBridge.d k * t)
        (fwd k hN₁ hlim₁ x) < Body.tv (limit k hN₁ hlim₁).body (limitHeat k hN₁ hlim₁)
          (SquareBridge.d k * s) (fwd k hN₁ hlim₁ x) := (Prescribed.tv_profile (labels k hN₁ hlim₁) hC hh hz).1
      (mem_Ioi.2 (mul_pos hd hs)) (mem_Ioi.2 (mul_pos hd ht)) (mul_lt_mul_of_pos_left hst hd)
    simp only [tv_limitHeat, unshift_fwd k hN₁ hlim₁ hx, mul_div_cancel_left₀ _ hd.ne'] at h
    rwa [F_of_pos k x hs, F_of_pos k x ht]

/-! ### Theorem `th:profile` -/

/-- **`th:profile`, distances**: uniform over all starting tables and all `t ≥ 0`, with the clock
`t/d`, `d = (k-1)^2`. The index depends on `k` and `ε` only. -/
theorem profile (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (a : Point k n),
    ∀ t ≥ 0, |D k hn a ⌊(n:ℝ)^2*t⌋₊ - F k (scaled k a) (t / SquareBridge.d k)| < ε := by
  obtain ⟨m₀,h⟩ := eventually_atTop.1 (UniformTV.uniformTV (limit k hN₁ hlim₁)
    (labels k hN₁ hlim₁) (effective k hN₁ hlim₁) (limitHeat_spec k hN₁ hlim₁) ε hε)
  filter_upwards [eventually_ge_atTop (m₀+1)] with n hn' hn a t ht
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  let e : (family k _ _ hN₁ hlim₁).State m ≃ Point k (m+1) := toPoint k m
  have H := h m (by omega) t ht (e.symm a)
  rw [tv_family, pos_eq] at H
  change |D k _ (e (e.symm a)) _ - UniformTV.limitTV _ _ t
    (fwd k hN₁ hlim₁ (scaled k (e (e.symm a))))| < ε at H
  rw [Equiv.apply_symm_apply, limitTV_limit k hN₁ hlim₁ (scaled_mem k hn a)] at H
  rw [mul_comm]
  exact H

instance (n : ℕ) : Nonempty (Point k n) := ⟨permTable k n 1⟩

/-- `th:profile` for the supremum as printed, along the margins `n + 1`. -/
theorem profile_iSup : Tendsto (fun n : ℕ => ⨆ p : Point k (n+1) × Ici (0:ℝ),
    |D k n.succ_pos p.1 ⌊((n+1:ℕ):ℝ)^2*p.2⌋₊ -
      F k (scaled k p.1) (p.2 / SquareBridge.d k)|) atTop (𝓝 0) := by
  have (n : ℕ) : Nonempty (Point k (n+1) × Ici (0:ℝ)) :=
    ⟨(Classical.arbitrary _, ⟨0, mem_Ici.2 le_rfl⟩)⟩
  refine UniformTV.tendsto_iSup_zero (fun _ _ => abs_nonneg _) fun ε hε => ?_
  filter_upwards [hlim₁.eventually (profile k ε hε)] with n hn p
  exact hn n.succ_pos p.1 p.2 (mem_Ici.1 p.2.2)

/-- First passage times, uniform over all starting tables and over `α` in a compact subinterval
of `(0,1)`. -/
theorem threshold_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (x : Point k n), ∀ α ∈ Icc a b,
      |(T k hn x α : ℝ) / (n:ℝ)^2 - SquareBridge.d k * tau k (scaled k x) α| < ε := by
  obtain ⟨m₀,h⟩ := eventually_atTop.1 (UniformThreshold.uniformAbsolute
    (effective k hN₁ hlim₁) (limitHeat_spec k hN₁ hlim₁) ha hb ε hε)
  filter_upwards [eventually_ge_atTop (m₀+1)] with n hn' hn x α hα
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  let e : (family k _ _ hN₁ hlim₁).State m ≃ Point k (m+1) := toPoint k m
  have H := h m (by omega) (e.symm x) α hα
  rw [mixTime_family, pos_eq] at H
  change |(T k _ (e (e.symm x)) α : ℝ) / ((m+1:ℕ):ℝ)^2 - Body.mixTimeFrom _ _
    (fwd k hN₁ hlim₁ (scaled k (e (e.symm x)))) α| < ε at H
  rwa [Equiv.apply_symm_apply, mixTimeFrom_limit k hN₁ hlim₁ (scaled_mem k hn x)
    (hα.2.trans_lt hb)] at H

/-- **`th:profile`, thresholds**: fixed `0 < α < 1`. -/
theorem threshold {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n) (x : Point k n),
      |(T k hn x α : ℝ) / (n:ℝ)^2 - SquareBridge.d k * tau k (scaled k x) α| < ε := by
  filter_upwards [threshold_uniform k h0 h1 ε hε] with n h hn x
  exact h hn x α ⟨le_rfl,le_rfl⟩

/-- `th:profile`, thresholds, for the maximum as printed, along the margins `n + 1`. -/
theorem threshold_iSup {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun n : ℕ => ⨆ x : Point k (n+1), |(T k n.succ_pos x α : ℝ) / ((n+1:ℕ):ℝ)^2 -
      SquareBridge.d k * tau k (scaled k x) α|) atTop (𝓝 0) := by
  refine UniformTV.tendsto_iSup_zero (fun _ _ => abs_nonneg _) fun ε hε => ?_
  filter_upwards [hlim₁.eventually (threshold k h0 h1 ε hε)] with n hn x
  exact hn n.succ_pos x

end ReflectedFiber.SquareProfile
