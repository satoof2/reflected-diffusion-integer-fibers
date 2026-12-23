import ReflectedFiber.Applications.BoxHeat.Limit

/-!
# The product formula for the heat kernel of a box

See `Limit` for the convergence of the multipliers. The main results are

* `tendsto_density`: the discrete densities converge to `boxKernel`;
* `kernelLimit`: Theorem B along the whole family, without passing to a subsequence;
* `heat_eq`: every heat kernel of the limiting problem is `boxKernel` on the body.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter MeasureTheory Set Topology
open scoped Real

variable {d : ℕ}

/-- The rescaled time `t / (4 d a_i²)` of the direction `i`. -/
noncomputable def boxTime (B : Boxes d) (t : ℝ) (i : Fin d) : ℝ := t / (4 * d * B.a i ^ 2)

variable [NeZero d]

theorem boxTime_pos (B : Boxes d) {t : ℝ} (ht : 0 < t) {i : Fin d} (hi : 0 < B.a i) :
    0 < boxTime B t i := by
  have := d_pos (d := d)
  unfold boxTime
  positivity

variable (B : Boxes d)

/-- `∏ i, K_{t_i}(x_i / a_i, y_i / a_i)` over the noncollapsed directions. -/
noncomputable def boxKernel (t : ℝ) (x y : B.limit.V) : ℝ :=
  ∏ i : Active B, K (boxTime B t i) (chart B x i) (chart B y i)

/-! ### One factor as a sum over all frequencies -/

/-- The mode `m` of the direction `i`. -/
noncomputable def factor (t : ℝ) (x y : B.limit.V) (i : Fin d) (m : ℕ) : ℝ :=
  open Classical in
  if 0 < B.a i then wt m * Real.exp (-(π ^ 2 * (m : ℝ) ^ 2 * boxTime B t i)) *
    (Real.cos (π * m * (x.1 (lo i) / B.a i)) * Real.cos (π * m * (y.1 (lo i) / B.a i)))
  else if m = 0 then 1 else 0

theorem hasSum_K {u : ℝ} (hu : 0 < u) (x y : ℝ) :
    HasSum (fun m : ℕ => wt m * Real.exp (-(π ^ 2 * (m : ℝ) ^ 2 * u)) *
      (Real.cos (π * m * x) * Real.cos (π * m * y))) (K u x y) := by
  have hs : Summable fun l : ℕ => Real.exp (-(π ^ 2 * ((l : ℝ) + 1) ^ 2 * u)) *
      Real.cos (π * ((l : ℝ) + 1) * x) * Real.cos (π * ((l : ℝ) + 1) * y) := by
    refine Summable.of_norm_bounded (g := fun l : ℕ => Real.exp (-(π ^ 2 * u)) ^ l)
      (summable_geometric hu) fun l => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
      (exp_le_geometric hu l)
  rw [← hasSum_nat_add_iff' 1, K]
  convert hs.hasSum.mul_left 2 using 1
  · funext l
    simp only [wt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    push_cast
    ring
  · simp [wt]

theorem hasSum_factor {t : ℝ} (ht : 0 < t) (x y : B.limit.V) (i : Fin d) :
    HasSum (factor B t x y i) (open Classical in if 0 < B.a i then
      K (boxTime B t i) (x.1 (lo i) / B.a i) (y.1 (lo i) / B.a i) else 1) := by
  classical
  by_cases hi : 0 < B.a i
  · rw [ite_eq_left hi]
    have e : factor B t x y i = _ := funext fun m => by rw [factor, ite_eq_left hi]
    rw [e]
    exact hasSum_K (boxTime_pos B ht hi) _ _
  · rw [ite_eq_right hi]
    have e : factor B t x y i = _ := funext fun m => by rw [factor, ite_eq_right hi]
    rw [e]
    exact hasSum_ite_eq (0 : ℕ) (1 : ℝ)

theorem tsum_factor {t : ℝ} (ht : 0 < t) (x y : B.limit.V) :
    ∑' m : Fin d → ℕ, ∏ i, factor B t x y i (m i) = boxKernel B t x y := by
  classical
  rw [tsum_prod_eq fun i => (hasSum_factor B ht x y i).summable]
  simp only [(hasSum_factor B ht x y _).tsum_eq]
  rw [← Finset.prod_filter, boxKernel]
  exact Finset.prod_subtype _ (by simp) _

/-! ### Convergence of the modes -/

theorem tendsto_coord {z : ∀ k, B.family.State k} {x : B.limit.V}
    (hz : Tendsto (fun k => B.limit.pos k (z k)) atTop (𝓝 x)) (i : Fin d) :
    Tendsto (fun k => ((z k).1 (lo i) : ℝ) / B.scale k) atTop (𝓝 (x.1 (lo i))) := by
  have hc : Continuous fun v : B.limit.V => v.1 (lo i) := by fun_prop
  have h1 := (hc.tendsto x).comp hz
  have h2 : Tendsto (fun k => B.limit.scaled k (z k) (lo i) - B.limit.X k (z k) (lo i))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [B.limit.eventually_dist_scaled_X_lt hε] with k hk
    rw [Real.dist_eq, sub_zero]
    exact (Columns.abs_apply_sub_le _ _ _).trans_lt (hk _)
  have h := h2.add h1
  rw [zero_add] at h
  refine h.congr fun k => ?_
  have h0 : (B.limit.base k).1 (lo i) = 0 := state_lo B k 0 i
  change _ - _ + B.limit.X k (z k) (lo i) = _
  rw [sub_add_cancel, B.limit.scaled_apply, h0, Int.cast_zero, sub_zero]
  rfl

theorem tendsto_mode {z : ∀ k, B.family.State k} {x : B.limit.V}
    (hz : Tendsto (fun k => B.limit.pos k (z k)) atTop (𝓝 x)) {m : Fin d → ℕ}
    (hm : ∀ i, B.a i = 0 → m i = 0) :
    Tendsto (fun k => mode B k m (z k)) atTop
      (𝓝 (∏ i, Real.cos (π * m i * (x.1 (lo i) / B.a i)))) := by
  refine tendsto_finsetProd _ fun i _ => ?_
  by_cases hi : 0 < B.a i
  · exact tendsto_wave (scale_pos' B) hi (tendsto_width_succ B i) (tendsto_scale' B)
      (tendsto_coord B hz i) (m i)
  · simp [hm i (eq_zero_of_not_pos B hi)]

theorem abs_mode_le (k : ℕ) (m : Fin d → ℕ) (z : B.family.State k) : |mode B k m z| ≤ 1 := by
  rw [mode, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
    abs_wave_le (B.width k i) (m i) (z.1 (lo i))

theorem prod_factor (t : ℝ) (x y : B.limit.V) {m : Fin d → ℕ} (hm : ∀ i, B.a i = 0 → m i = 0) :
    ∏ i, factor B t x y i (m i) = (∏ i, wt (m i)) *
      Real.exp (-(1 / d * ∑ i, (m i * π / (2 * B.a i)) ^ 2 * t)) *
        ((∏ i, Real.cos (π * m i * (x.1 (lo i) / B.a i))) *
          ∏ i, Real.cos (π * m i * (y.1 (lo i) / B.a i))) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : 0 < B.a i
  · have hd := d_pos (d := d)
    simp only [factor, hi, ite_true]
    congr 3
    unfold boxTime
    field_simp
    ring
  · simp [factor, hm i (eq_zero_of_not_pos B hi), wt]

/-! ### Convergence of the density -/

theorem wt_mem (m : ℕ) : 0 ≤ wt m ∧ wt m ≤ 2 := by unfold wt; split_ifs <;> norm_num

omit [NeZero d] in
theorem prod_wt_nonneg (m : Fin d → ℕ) : 0 ≤ ∏ i, wt (m i) :=
  Finset.prod_nonneg fun _ _ => (wt_mem _).1

/-- The summand of `density_eq`, extended by zero to all frequencies. -/
noncomputable def summand (t : ℝ) (k : ℕ) (z w : B.family.State k) (m : Fin d → ℕ) : ℝ :=
  (∏ i, wt (m i)) *
    (if m ∈ freqs (B.width k) then rate (B.width k) m ^ B.family.clock k t else 0) *
      (mode B k m z * mode B k m w)

theorem tsum_summand (t : ℝ) (k : ℕ) (z w : B.family.State k) :
    ∑' m, summand B t k z w m = B.family.density k (B.family.clock k t) z w := by
  rw [density_eq, tsum_eq_sum (s := freqs (B.width k)) fun m hm => by simp [summand, hm]]
  exact Finset.sum_congr rfl fun m hm => by rw [summand, ite_eq_left hm]

theorem norm_summand_le (t : ℝ) (k : ℕ) (z w : B.family.State k) (m : Fin d → ℕ) :
    ‖summand B t k z w m‖ ≤ (∏ i, wt (m i)) *
      (if m ∈ freqs (B.width k) then rate (B.width k) m ^ B.family.clock k t else 0) := by
  have h : 0 ≤ (∏ i, wt (m i)) *
      (if m ∈ freqs (B.width k) then rate (B.width k) m ^ B.family.clock k t else 0) := by
    refine mul_nonneg (prod_wt_nonneg m) ?_
    split_ifs
    · exact pow_nonneg (rate_mem _ _).1 _
    · exact le_rfl
  rw [summand, norm_mul, Real.norm_of_nonneg h, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right h ((mul_le_mul (abs_mode_le B k m z) (abs_mode_le B k m w)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem eventually_mem_freqs {m : Fin d → ℕ} (hm : ∀ i, B.a i = 0 → m i = 0) :
    ∀ᶠ k in atTop, m ∈ freqs (B.width k) := by
  simp only [mem_freqs]
  refine eventually_all.2 fun i => ?_
  by_cases hi : 0 < B.a i
  · have h1 := (B.tendsto_width i).pos_mul_atTop hi (tendsto_scale' B)
    filter_upwards [h1.eventually_ge_atTop (m i : ℝ)] with k hk
    rw [div_mul_cancel₀ _ (scale_pos' B k).ne'] at hk
    exact_mod_cast hk
  · simp [hm i (eq_zero_of_not_pos B hi)]

theorem tendsto_summand {t : ℝ} (ht : 0 < t) {z w : ∀ k, B.family.State k} {x y : B.limit.V}
    (hz : Tendsto (fun k => B.limit.pos k (z k)) atTop (𝓝 x))
    (hw : Tendsto (fun k => B.limit.pos k (w k)) atTop (𝓝 y)) (m : Fin d → ℕ) :
    Tendsto (fun k => summand B t k (z k) (w k) m) atTop
      (𝓝 (∏ i, factor B t x y i (m i))) := by
  by_cases hm : ∀ i, B.a i = 0 → m i = 0
  · rw [prod_factor B t x y hm]
    refine (((tendsto_multiplier B ht hm).const_mul (∏ i, wt (m i))).mul
      ((tendsto_mode B hz hm).mul (tendsto_mode B hw hm))).congr' ?_
    filter_upwards [eventually_mem_freqs B hm] with k hk
    rw [summand, ite_eq_left hk]
  · push Not at hm
    obtain ⟨i, hi, hmi⟩ := hm
    have h0 : ∏ i, factor B t x y i (m i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [factor, hi, hmi])
    rw [h0]
    have h := (tendsto_multiplier_collapsed B ht hi hmi).const_mul (∏ i, wt (m i))
    rw [mul_zero] at h
    exact squeeze_zero_norm (fun k => norm_summand_le B t k (z k) (w k) m) h

/-- **The discrete densities converge to the product kernel**, although only one coordinate is
attempted at each step. -/
theorem tendsto_density {t : ℝ} (ht : 0 < t) {z w : ∀ k, B.family.State k} {x y : B.limit.V}
    (hz : Tendsto (fun k => B.limit.pos k (z k)) atTop (𝓝 x))
    (hw : Tendsto (fun k => B.limit.pos k (w k)) atTop (𝓝 y)) :
    Tendsto (fun k => B.family.density k (B.family.clock k t) (z k) (w k)) atTop
      (𝓝 (boxKernel B t x y)) := by
  obtain ⟨c, hc, hb⟩ := multiplier_bound B ht
  have hsum : Summable fun m : Fin d → ℕ => ∏ i, 2 * Real.exp (-c) ^ m i :=
    summable_prod (f := fun _ n => 2 * Real.exp (-c) ^ n) fun _ =>
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left 2
  have key := tendsto_tsum_of_dominated_convergence (f := fun k => summand B t k (z k) (w k))
    hsum (tendsto_summand B ht hz hw) ?_
  · rw [tsum_factor B ht] at key
    exact key.congr fun k => tsum_summand B t k (z k) (w k)
  · filter_upwards [hb] with k hk m
    refine (norm_summand_le B t k (z k) (w k) m).trans ?_
    rw [Finset.prod_mul_distrib]
    have h2 : (0 : ℝ) ≤ ∏ i, Real.exp (-c) ^ m i := Finset.prod_nonneg fun _ _ => by positivity
    refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => (wt_mem _).1) fun i _ => (wt_mem _).2) ?_ ?_
      (Finset.prod_nonneg fun _ _ => by norm_num)
    · split_ifs with hm
      · exact hk m hm
      · exact h2
    · split_ifs
      · exact pow_nonneg (rate_mem _ _).1 _
      · exact le_rfl

/-! ### The heat kernel -/

/-- The limiting problem is solvable. -/
theorem exists_heat : ∃ q, Body.IsHeatKernel B.limit.body (coeff B) q := by
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel B.limit.isCompact_body
    (Profile.convex_body B.limit) (Columns.interior_nonempty B.limit) (coeff_pos B)
  exact ⟨q, hq⟩

variable {B} {q : ℝ → B.limit.V → B.limit.V → ℝ}

theorem kernelProperties (hq : Body.IsHeatKernel B.limit.body (coeff B) q) :
    Contract.KernelProperties B.limit.body q :=
  NeumannKernel.kernelProperties_heatKernel B.limit.isCompact_body (Profile.convex_body B.limit)
    (Columns.interior_nonempty B.limit) (coeff_pos B) hq

/-- A property that holds eventually along a subsequence of every labelled subsequence holds
eventually. The matrix of Theorem A is always `coeff B`. -/
theorem eventually_of_labels {p : ℕ → Prop}
    (h : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ), BoundedLabels (B.subseq φ hφ).family →
      ∀ᶠ k in atTop, p (φ k)) : ∀ᶠ k in atTop, p k := by
  by_contra hn
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨ψ, hψ, ⟨Λ⟩⟩ := Cell.subsequenceExists (B.subseq φ hφ).family
  obtain ⟨k, hk⟩ := (h (φ ∘ ψ) (hφ.comp hψ) Λ).exists
  exact hp _ hk

/-- **Theorem B along the whole family.** A collapsed width may oscillate, so the labels of
Theorem A need not converge; its matrix does not depend on them. -/
theorem kernelLimit (hq : Body.IsHeatKernel B.limit.body (coeff B) q) : KernelLimit B.limit q :=
  fun b hb ε hε => eventually_of_labels fun φ hφ Λ =>
    Kernel.kernelLimit (B.subseq φ hφ).limit Λ (effective (B.subseq φ hφ) Λ) hq b hb ε hε

/-- **The heat kernel of a box is the product of the interval kernels.** -/
theorem heat_eq (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t)
    {x y : B.limit.V} (hx : x ∈ B.limit.body) (hy : y ∈ B.limit.body) :
    q t x y = boxKernel B t x y := by
  obtain ⟨z, hz⟩ := UniformTV.exists_states_tendsto B.limit hx
  obtain ⟨w, hw⟩ := UniformTV.exists_states_tendsto B.limit hy
  have hc : Tendsto (fun k => q t (B.limit.pos k (z k)) (B.limit.pos k (w k))) atTop
      (𝓝 (q t x y)) :=
    (hq.continuousOn (t, x, y) ⟨ht, hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (hz.prodMk_nhds hw),
        .of_forall fun k => ⟨ht, B.limit.pos_mem_body k _, B.limit.pos_mem_body k _⟩⟩)
  refine tendsto_nhds_unique hc ((tendsto_density B ht hz hw).congr_dist ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [kernelLimit hq t ht ε hε] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  exact hk t le_rfl _ _

variable (B) in
/-- Uniform convergence of the discrete densities to the explicit product. -/
theorem explicit_kernelLimit : KernelLimit B.limit (boxKernel B) := by
  obtain ⟨q, hq⟩ := exists_heat B
  intro b hb ε hε
  filter_upwards [kernelLimit hq b hb ε hε] with k hk t ht z w
  rw [← heat_eq hq (hb.trans_le ht) (B.limit.pos_mem_body k z) (B.limit.pos_mem_body k w)]
  exact hk t ht z w

end ReflectedFiber.Applications.BoxHeat
