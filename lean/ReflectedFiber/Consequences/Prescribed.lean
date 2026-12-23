import ReflectedFiber.GaussianHeat
import ReflectedFiber.Kernel
import ReflectedFiber.NeumannKernel.Existence
import ReflectedFiber.Paths
import ReflectedFiber.Profile

/-!
# Mixing from a prescribed start at fixed accuracy

`paper/consequences.tex`, line 25, first sentence: for a prescribed start, fixed-accuracy
convergence still holds. The argument is the section "Strict crossing" of `paper/spectra.tex`,
applied to one start instead of the maximum.

* `tendsto_tv`: the distances from states `z_L` with `X_L z_L → x` converge to the distance from `x`.
* `tendsto_tv_zero`, `strictAntiOn_tv`: the distance from `x` decreases strictly from one.
* `prescribedStart`: `Contract.PrescribedStart`, for the matrix of Theorem A, every heat kernel and
  every accuracy in `(0, 1)`. The point `x` may lie on the boundary, vertices included.
* `mixTimeFrom_spec`, `prescribedStart_ratio`: the limit is positive, so the convergence is also
  relative at a fixed accuracy.

Relative convergence uniformly over small accuracies fails, see `Prescribed.Midpoint`.

At small times the paper uses the tail bound of the walk. Here the distance tends to one because
the paths of reflected diffusion from `x` are continuous (Theorem C).
-/

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Prescribed

open Body Contract

/-! ### The distance from one point of the body -/

section Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}

theorem continuousOn_tv_start (hK : IsCompact K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) {x : V} (hx : x ∈ K) :
    ContinuousOn (fun t => tv K q t x) (Ioi 0) :=
  (Profile.continuousOn_tv hK hi h).comp (f := fun t => (t, x)) (by fun_prop) fun _ ht => ⟨ht, hx⟩

/-- If the distance from `x` vanishes at time `t + t`, it vanishes at time `t`:
`∫ (q_t(x, ·) - 1)² = q_{2t}(x, x) - 1`. -/
theorem tv_eq_zero_of_add (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) {t : ℝ} (ht : 0 < t) {x : V}
    (hx : x ∈ K) (h0 : tv K q (t + t) x = 0) : tv K q t x = 0 := by
  have := isProbabilityMeasure_vol hK hi
  have ht2 : 0 < t + t := by positivity
  have hq2 := h.continuousOn_section ht2 hx
  have h2 : ∫ y, |q (t + t) x y - 1| ∂vol K = 0 := by
    rw [tv] at h0; linarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (Profile.integrable_of_continuousOn hK hi (hq2.sub continuousOn_const).abs)).1 h2
  have h4 : q (t + t) x x = 1 := eqOn_of_ae_eq_vol hK hc hi hq2 (continuousOn_const (c := (1 : ℝ)))
    (h3.mono fun y hy => sub_eq_zero.1 (abs_eq_zero.1 hy)) hx
  have hqc := h.continuousOn_section ht hx
  have hq := Profile.integrable_of_continuousOn hK hi hqc
  have hqq : Integrable (fun y => q t x y ^ 2) (vol K) :=
    Profile.integrable_of_continuousOn hK hi (hqc.pow 2)
  have h5 : ∫ y, q t x y ^ 2 ∂vol K = 1 := by
    rw [← h4, ← hp.comp t ht t ht x hx x hx]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_vol hK] with y hy
    rw [hp.symm t ht y hy x hx, sq]
  have h6 : ∫ y, (q t x y - 1) ^ 2 ∂vol K = 0 := by
    calc _ = ∫ y, (q t x y ^ 2 - (2 * q t x y - 1)) ∂vol K :=
          integral_congr_ae (.of_forall fun y => by ring)
      _ = 0 := by
          have j : Integrable (fun y => 2 * q t x y - 1) (vol K) :=
            (hq.const_mul 2).sub (integrable_const 1)
          rw [integral_sub hqq j,
            integral_sub (hq.const_mul 2) (integrable_const 1), integral_const_mul,
            hp.mass t ht x hx, h5, integral_const]
          simp; norm_num
  have h7 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (Profile.integrable_of_continuousOn hK hi ((hqc.sub continuousOn_const).pow 2))).1 h6
  have h8 : ∫ y, |q t x y - 1| ∂vol K = 0 := by
    rw [← integral_zero V ℝ (μ := vol K)]
    refine integral_congr_ae (h7.mono fun y hy => ?_)
    exact abs_eq_zero.2 (pow_eq_zero_iff two_ne_zero |>.1 hy)
  rw [tv, h8, mul_zero]

/-- The distance from `x` does not vanish at a finite time, once it tends to one at time zero. -/
theorem tv_pos (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) {x : V} (hx : x ∈ K)
    (h1 : Tendsto (fun t => tv K q t x) (𝓝[>] 0) (𝓝 1)) {t : ℝ} (ht : 0 < t) :
    0 < tv K q t x := by
  refine (Profile.tv_nonneg t x).lt_of_ne' fun h0 => ?_
  have h2 : ∀ n : ℕ, tv K q (t / 2 ^ n) x = 0 := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      refine tv_eq_zero_of_add hK hc hi h hp (by positivity) hx ?_
      rw [← ih]
      congr 1
      field_simp
      ring
  have h3 : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul t,
      .of_forall fun n => show 0 < t / 2 ^ n by positivity⟩
  have h4 := h1.comp h3
  simp only [Function.comp_def, h2] at h4
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h4)

/-- **Strict decrease for one start**, by the common stationary component. -/
theorem strictAntiOn_tv (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (h : IsHeatKernel K C q) (hp : KernelProperties K q) {x : V} (hx : x ∈ K)
    (h1 : Tendsto (fun t => tv K q t x) (𝓝[>] 0) (𝓝 1)) :
    StrictAntiOn (fun t => tv K q t x) (Ioi 0) := fun t ht s _ hts => by
  have ht : 0 < t := ht
  obtain ⟨c, hc0, -, hcq⟩ := Profile.exists_lower hK hi h hp (sub_pos.2 hts)
  have h2 := Profile.tv_add_le hK hi h hp ht (sub_pos.2 hts) hcq hx
  rw [add_sub_cancel] at h2
  have h3 := tv_pos hK hc hi h hp hx h1 ht
  change tv K q s x < tv K q t x
  nlinarith

theorem tendsto_tv_atTop [Nontrivial V] (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (h : IsHeatKernel K C q) (hp : KernelProperties K q) {x : V}
    (hx : x ∈ K) : Tendsto (fun t => tv K q t x) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Profile.strictProfile hK hc hi h hp).2.2 (.of_forall fun t => Profile.tv_nonneg t x)
    ((eventually_gt_atTop 0).mono fun _ ht => Profile.tv_le_worstTV hK hi h hp ht hx)

end Body

/-! ### The walk from prescribed states -/

section Walk

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem mem_body_of_tendsto {z : ∀ k, F.State k} {x : S.V}
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) : x ∈ S.body :=
  S.isCompact_body.isClosed.mem_of_tendsto hz (.of_forall fun k => S.pos_mem_body k (z k))

/-- At small times the semigroup is close to the identity at the point `x` itself. -/
theorem tendsto_heatOp_start (hL : PathLimit S q) {z : ∀ k, F.State k} {x : S.V}
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) {f : S.V → ℝ} (hf : Continuous f)
    (h01 : ∀ y, f y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t => heatOp S.body q t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨⟨Q, hQ⟩, -⟩ := hL z x hz 1 one_pos
  have := hQ.isProbabilityMeasure
  have e : ∀ t, 0 < t → t ≤ 1 →
      ∫ ω : C(Icc (0 : ℝ) 1, S.V), f (ω (projIcc 0 1 zero_le_one t)) ∂Q =
        heatOp S.body q t f x := fun t h0 h1 => by
    have h2 := hQ.fdd [(t, f)] (by simpa using ⟨h0, hf⟩) (by simpa using h1)
    simpa [pathObs, chainExp, heatOp] using h2
  have hlim : Tendsto (fun t => ∫ ω : C(Icc (0 : ℝ) 1, S.V), f (ω (projIcc 0 1 zero_le_one t)) ∂Q)
      (𝓝[>] 0) (𝓝 (∫ _ω, f x ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const 1) ?_
    · exact .of_forall fun t =>
        (by fun_prop : Continuous fun ω : C(Icc (0 : ℝ) 1, S.V) =>
          f (ω (projIcc 0 1 zero_le_one t))).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun ω => by
        rw [Real.norm_of_nonneg (h01 _).1]; exact (h01 _).2
    · filter_upwards [hQ.start] with ω hω
      have h1 : Continuous fun t : ℝ => f (ω (projIcc 0 1 zero_le_one t)) :=
        hf.comp (ω.continuous.comp continuous_projIcc)
      have h2 := h1.tendsto 0
      rw [projIcc_left, hω] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  rw [integral_const, probReal_univ, one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with t h0 h1 using e t h0 (le_of_lt h1)

/-- **At small times the distance from `x` is close to one**, also on the boundary. -/
theorem tendsto_tv_zero (h : IsHeatKernel S.body C q) (hp : KernelProperties S.body q)
    (hL : PathLimit S q) {z : ∀ k, F.State k} {x : S.V}
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) :
    Tendsto (fun t => Body.tv S.body q t x) (𝓝[>] 0) (𝓝 1) := by
  have := Profile.nontrivial_V S
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  have hx := mem_body_of_tendsto hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f, hf, h01, hf1, hfi⟩ := Profile.exists_bump hK hi x (half_pos hε)
  have h1 := (tendsto_heatOp_start hL hz hf h01).eventually_const_lt
    (show 1 - ε / 2 < f x by rw [hf1]; linarith)
  filter_upwards [h1, self_mem_nhdsWithin] with t h2 ht
  have h3 := Profile.heatOp_sub_le_tv hK hi h hp hf.continuousOn (fun x _ => h01 x) ht hx
  have h4 := Profile.tv_le_one hK hi h hp ht hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Densities that are uniformly close to `q_t(x, ·)` have distances converging to that of `x`. -/
theorem tendsto_average_density (h : IsHeatKernel S.body C q) {t : ℝ} (ht : 0 < t) {x : S.V}
    (hx : x ∈ S.body) {a : ∀ k, F.State k → ℝ}
    (ha : ∀ ε > 0, ∀ᶠ k in atTop, ∀ w, |a k w - q t x (S.pos k w)| < ε) :
    Tendsto (fun k => 1 / 2 * ((F.card k : ℝ)⁻¹ * ∑ w, |a k w - 1|)) atTop
      (𝓝 (Body.tv S.body q t x)) := by
  refine Tendsto.const_mul _ ?_
  have h1 := Profile.tendsto_average (Compact.measureLimit S)
    ((h.continuousOn_section ht hx).sub (continuousOn_const (c := (1 : ℝ)))).abs
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), ha (ε / 2) (half_pos hε)] with k h2 h3
  have h4 := Profile.abs_average_sub_le (a := fun w => |a k w - 1|)
    (b := fun w => |q t x (S.pos k w) - 1|) (η := ε / 2) fun w =>
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [sub_sub_sub_cancel_right]; exact (h3 w).le)
  rw [Real.dist_eq, abs_lt] at h2 ⊢
  rw [abs_le] at h4
  simp only [Pi.sub_apply] at h2
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

/-- The densities from `z_L` are uniformly close to the kernel from the limit point. -/
theorem density_close (h : IsHeatKernel S.body C q) (hk : KernelLimit S q)
    {z : ∀ k, F.State k} {x : S.V} (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) {t : ℝ}
    (ht : 0 < t) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ w,
      |F.density k (F.clock k t) (z k) w - q t x (S.pos k w)| < ε := by
  intro ε hε
  have hK := S.isCompact_body
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1 ((hK.prod hK).uniformContinuousOn_of_continuous
    (Profile.continuousOn_kernel h ht)) (ε / 2) (half_pos hε)
  filter_upwards [hk t ht (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 hz ρ hρ] with k h1 h2 w
  have h3 := hu (S.pos k (z k), S.pos k w) ⟨S.pos_mem_body k _, S.pos_mem_body k w⟩
    (x, S.pos k w) ⟨mem_body_of_tendsto hz, S.pos_mem_body k w⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact h2)
  rw [Real.dist_eq] at h3
  calc _ ≤ _ := abs_sub_le _ (q t (S.pos k (z k)) (S.pos k w)) _
    _ < ε / 2 + ε / 2 := add_lt_add (h1 t le_rfl _ w) h3
    _ = ε := add_halves ε

/-- **Convergence of the distances from prescribed states** at a fixed time. -/
theorem tendsto_tv (h : IsHeatKernel S.body C q) (hk : KernelLimit S q)
    {z : ∀ k, F.State k} {x : S.V} (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) {t : ℝ}
    (ht : 0 < t) : Tendsto (fun k => F.tv k (F.clock k t) (z k)) atTop
      (𝓝 (Body.tv S.body q t x)) :=
  (tendsto_average_density h ht (mem_body_of_tendsto hz) (density_close h hk hz ht)).congr
    fun k => (Profile.tv_eq F k _ (z k)).symm

theorem tv_antitone (k : ℕ) (z : F.State k) : Antitone fun i => F.tv k i z :=
  antitone_nat_of_succ_le fun i => Profile.tv_succ_le F k i z

theorem mixTimeFrom_le {k i : ℕ} {z : F.State k} {ε : ℝ} (h : F.tv k i z ≤ ε) :
    F.mixTimeFrom k z ε ≤ i := Nat.sInf_le h

theorem lt_mixTimeFrom {k i i' : ℕ} {z : F.State k} {ε : ℝ} (h : ε < F.tv k i z)
    (h' : F.tv k i' z ≤ ε) : i < F.mixTimeFrom k z ε := by
  by_contra! hle
  exact absurd ((tv_antitone k z hle).trans
    (Nat.sInf_mem (s := {i | F.tv k i z ≤ ε}) ⟨i', h'⟩)) (not_le.2 h)

/-- **Crossing and rounding.** Convergence at every fixed time and strict decrease of the limit at
the crossing give convergence of the first times below `ε`. The integer clock costs one step. -/
theorem tendsto_mixTimeFrom {d : ℝ → ℝ} (hd : StrictAntiOn d (Ioi 0)) {z : ∀ k, F.State k}
    (hlim : ∀ t > 0, Tendsto (fun k => F.tv k (F.clock k t) (z k)) atTop (𝓝 (d t))) {τ : ℝ}
    (hτ : 0 < τ) :
    Tendsto (fun k => (F.mixTimeFrom k (z k) (d τ) : ℝ) / (F.scale k : ℝ) ^ 2) atTop (𝓝 τ) := by
  have hL (k : ℕ) : (0 : ℝ) < (F.scale k : ℝ) ^ 2 := pow_pos (F.scale_cast_pos k) 2
  have upper {b : ℝ} (hb : τ < b) : ∀ᶠ k in atTop, F.tv k (F.clock k b) (z k) ≤ d τ :=
    ((hlim b (hτ.trans hb)).eventually_lt_const (hd hτ (hτ.trans hb) hb)).mono fun _ h => h.le
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', h1, h2⟩ := exists_between (max_lt ha hτ)
    have ha' : 0 < a' := (le_max_right _ _).trans_lt h1
    filter_upwards [(hlim a' ha').eventually_const_lt (hd ha' hτ h2), upper (lt_add_one τ)]
      with k h3 h4
    have h5 : F.clock k a' + 1 ≤ F.mixTimeFrom k (z k) (d τ) := lt_mixTimeFrom h3 h4
    have h6 : ((F.clock k a' : ℕ) : ℝ) + 1 ≤ F.mixTimeFrom k (z k) (d τ) := by exact_mod_cast h5
    rw [lt_div_iff₀ (hL k)]
    calc a * (F.scale k : ℝ) ^ 2 ≤ a' * (F.scale k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h1.le) (hL k).le
      _ < ((F.clock k a' : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ _ := h6
  · obtain ⟨b', h1, h2⟩ := exists_between hb
    filter_upwards [upper h1] with k h3
    rw [div_lt_iff₀ (hL k)]
    calc (F.mixTimeFrom k (z k) (d τ) : ℝ) ≤ (F.clock k b' : ℕ) := by
          exact_mod_cast mixTimeFrom_le h3
      _ ≤ b' * (F.scale k : ℝ) ^ 2 := Nat.floor_le (mul_nonneg (hτ.trans h1).le (hL k).le)
      _ < _ := mul_lt_mul_of_pos_right h2 (hL k)

end Walk

/-! ### Results for scaling limits of fibers -/

section Main

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem kernelProperties (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    KernelProperties S.body q :=
  NeumannKernel.kernelProperties_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef h

variable {S} {z : ∀ k, F.State k} {x : S.V}

/-- The limiting distance from `x` decreases strictly from one to zero. -/
theorem tv_profile (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) :
    StrictAntiOn (fun t => Body.tv S.body q t x) (Ioi 0) ∧
      Tendsto (fun t => Body.tv S.body q t x) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => Body.tv S.body q t x) atTop (𝓝 0) := by
  have := Profile.nontrivial_V S
  have hK := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  have hx := mem_body_of_tendsto hz
  have hp := kernelProperties S Λ hC h
  have h0 := tendsto_tv_zero h hp
    (Paths.pathLimit S (Gaussian.momentBounds_holds D) h (Kernel.kernelLimit S Λ hC h)) hz
  exact ⟨strictAntiOn_tv hK hc hi h hp hx h0, h0, tendsto_tv_atTop hK hc hi h hp hx⟩

/-- The mixing time of the limit from `x` is the positive solution of `tv t x = ε`. -/
theorem mixTimeFrom_spec (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    0 < Body.mixTimeFrom S.body q x ε ∧
      Body.tv S.body q (Body.mixTimeFrom S.body q x ε) x = ε := by
  obtain ⟨h1, h2, h3⟩ := tv_profile Λ hC h hz
  obtain ⟨t, ht, rfl⟩ := Profile.exists_eq (continuousOn_tv_start S.isCompact_body
    (Columns.interior_nonempty S) h (mem_body_of_tendsto hz)) h2 h3 hε
  have e : Body.mixTimeFrom S.body q x (Body.tv S.body q t x) = t :=
    Profile.sInf_eq (d := fun t => Body.tv S.body q t x) h1 ht
  rw [e]
  exact ⟨ht, rfl⟩

variable (S)

/-- **Mixing from a prescribed start** (`paper/consequences.tex`, line 25). For the matrix of
Theorem A, every heat kernel of the limiting problem, all states with `X_L z_L → x`, vertices of the
body included, and every `0 < ε < 1`, the scaled mixing times from `z_L` converge to that of `x`. -/
theorem prescribedStart (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    PrescribedStart S q := by
  intro z x hz ε h0 h1
  obtain ⟨h2, h3⟩ := mixTimeFrom_spec Λ hC h hz ⟨h0, h1⟩
  have h4 := tendsto_mixTimeFrom (tv_profile Λ hC h hz).1
    (fun t ht => tendsto_tv h (Kernel.kernelLimit S Λ hC h) hz ht) h2
  simpa only [h3] using h4

/-- The same in relative form. The accuracy is fixed; there is no uniformity as `ε → 0`. -/
theorem prescribedStart_ratio (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q)
    (hz : Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (F.mixTimeFrom k (z k) ε : ℝ) /
      ((F.scale k : ℝ) ^ 2 * Body.mixTimeFrom S.body q x ε)) atTop (𝓝 1) := by
  have h2 := (mixTimeFrom_spec Λ hC h hz ⟨h0, h1⟩).1
  have h3 := (prescribedStart S Λ hC h z x hz ε h0 h1).div_const (Body.mixTimeFrom S.body q x ε)
  rw [div_self h2.ne'] at h3
  exact h3.congr fun k => div_div _ _ _

end Main

end ReflectedFiber.Prescribed
