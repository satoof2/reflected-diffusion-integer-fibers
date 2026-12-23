import ReflectedFiber.Cell
import ReflectedFiber.Consequences.Prescribed

/-!
# Convergence of the distance from every start at every time

`paper/spectra.tex`, section "Compact intervals of time" (lines 46-54): the total variation
distances of the walk converge to those of reflected diffusion from the projected start, uniformly
over all starting states and all `t ≥ 0`. At time zero the walk has the distance `1 - 1 / M` and the
limiting distance is one.

* `average_uniform_of_compact`: the grid integrals of a compact family of integrands converge
  uniformly.
* `compact_times`: uniform convergence over all starts and `t ∈ [a, b]`, for `0 < a`.
* `small_times`, `large_times`: the limiting distance is close to one, respectively zero, uniformly
  over all starts.
* `uniformTV`: the result, with the error bounded by one and its supremum in `error_le_one` and
  `tendsto_iSup_error`.
* `uniformWorstTV`: the same for the worst start, on the whole time axis.
* `continuousOn_limitTV`: the limiting distance is jointly continuous, time zero included.
* `exists_uniformTV`: the matrix and the heat kernel exist, so the result is not vacuous.

## Difference from the paper

The paper bounds the mass outside and inside small balls at small times. Here the limiting distance
from each point tends to one by the continuity of the paths (`Prescribed.tendsto_tv_zero`), and
monotonicity in time and compactness of the body make this uniform. The distances of the walk at
times in `[0, δ]` are bounded below by the distance at time `δ`. No estimate at times `o(L²)` and no
bound for the mass of small balls is proved here.
-/

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.UniformTV

open Body Contract

/-- The limiting distance on the closed time axis. The heat kernel has no density at time zero,
where the law is a point mass and the distance is one. -/
noncomputable def limitTV {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : Set V) (q : ℝ → V → V → ℝ)
    (t : ℝ) (x : V) : ℝ :=
  if 0 < t then Body.tv K q t x else 1

/-- The worst limiting distance on the closed time axis. -/
noncomputable def limitWorstTV {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : Set V) (q : ℝ → V → V → ℝ)
    (t : ℝ) : ℝ :=
  if 0 < t then Body.worstTV K q t else 1

section Limit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}

theorem limitTV_of_pos {t : ℝ} (ht : 0 < t) (x : V) : limitTV K q t x = Body.tv K q t x :=
  ite_eq_left ht

@[simp] theorem limitTV_zero (x : V) : limitTV K q 0 x = 1 := ite_eq_right (lt_irrefl 0)

theorem limitTV_mem_Icc (hK : IsCompact K) (hi : (interior K).Nonempty) (h : IsHeatKernel K C q)
    (hp : KernelProperties K q) (t : ℝ) {x : V} (hx : x ∈ K) :
    limitTV K q t x ∈ Icc (0 : ℝ) 1 := by
  rw [limitTV]
  split_ifs with ht
  · exact ⟨Profile.tv_nonneg t x, Profile.tv_le_one hK hi h hp ht hx⟩
  · exact ⟨zero_le_one, le_rfl⟩

end Limit

/-! ### The walk -/

section Walk

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D)

theorem tv_mem_Icc (k i : ℕ) (z : F.State k) : F.tv k i z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    (Profile.tv_le_worstTV' F k i z).trans (Profile.worstTV_mem_Icc F k i).2⟩

/-- **At time zero the distance of the walk is `1 - 1 / M`** from every start. -/
theorem tv_zero (k : ℕ) (z : F.State k) : F.tv k 0 z = 1 - 1 / F.card k := by
  classical
  have hM : (1 : ℝ) ≤ F.card k := by exact_mod_cast F.card_pos k
  have hM0 : (F.card k : ℝ) ≠ 0 := by positivity
  have h1 : (F.card k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have h0 : (0 : ℝ) ≤ (F.card k : ℝ)⁻¹ := by positivity
  have e : ∀ w, |(F.P k ^ 0) z w - (F.card k : ℝ)⁻¹| =
      (if z = w then 1 - 2 * (F.card k : ℝ)⁻¹ else 0) + (F.card k : ℝ)⁻¹ := fun w => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [zero_sub, abs_neg, abs_of_nonneg h0, zero_add]
  have hc : (Fintype.card (F.State k) : ℝ) * (F.card k : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hM0
  rw [FiberFamily.tv, Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, one_div]
  simp only [Finset.mem_univ, ite_true]
  ring

theorem clock_zero (k : ℕ) : F.clock k 0 = 0 := by simp [FiberFamily.clock]

end Walk

/-! ### Compact intervals of positive times -/

section Convergence

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

/-- **Uniform convergence of the grid integrals** over a family of integrands with parameters in a
compact set, by a finite net of parameters. -/
theorem average_uniform_of_compact {A : Type*} [PseudoMetricSpace A] {s : Set A}
    (hs : IsCompact s) {Φ : A × S.V → ℝ} (hΦ : ContinuousOn Φ (s ×ˢ S.body)) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ a ∈ s,
      |(F.card k : ℝ)⁻¹ * ∑ z, Φ (a, S.pos k z) - ∫ y, Φ (a, y) ∂vol S.body| < ε := by
  intro ε hε
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  have := isProbabilityMeasure_vol hK hi
  have hsec : ∀ a ∈ s, ContinuousOn (fun y => Φ (a, y)) S.body := fun a ha =>
    hΦ.comp (f := fun y => (a, y)) (by fun_prop) fun y hy => ⟨ha, hy⟩
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((hs.prod hK).uniformContinuousOn_of_continuous hΦ) (ε / 3) (by positivity)
  obtain ⟨T, hTs, hT, hcov⟩ := hs.finite_cover_balls hρ
  have hev : ∀ᶠ k in atTop, ∀ a ∈ T,
      |(F.card k : ℝ)⁻¹ * ∑ z, Φ (a, S.pos k z) - ∫ y, Φ (a, y) ∂vol S.body| < ε / 3 :=
    (Filter.eventually_all_finite hT).2 fun a ha => by
      have := Metric.tendsto_nhds.1 (Profile.tendsto_average (Compact.measureLimit S)
        (hsec a (hTs ha))) (ε / 3) (by positivity)
      simpa only [Real.dist_eq] using this
  filter_upwards [hev] with k hk a ha
  obtain ⟨a', ha', hd⟩ := mem_iUnion₂.1 (hcov ha)
  have hclose : ∀ y ∈ S.body, |Φ (a, y) - Φ (a', y)| ≤ ε / 3 := fun y hy => by
    have := hu (a, y) ⟨ha, hy⟩ (a', y) ⟨hTs ha', hy⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd)
    rw [Real.dist_eq] at this
    exact this.le
  have h1 := Profile.abs_average_sub_le (a := fun z => Φ (a, S.pos k z))
    (b := fun z => Φ (a', S.pos k z)) fun z => hclose _ (S.pos_mem_body k z)
  have h2 : |∫ y, Φ (a, y) ∂vol S.body - ∫ y, Φ (a', y) ∂vol S.body| ≤ ε / 3 := by
    rw [← integral_sub (Profile.integrable_of_continuousOn hK hi (hsec a ha))
      (Profile.integrable_of_continuousOn hK hi (hsec a' (hTs ha')))]
    have := norm_integral_le_of_norm_le_const (μ := vol S.body)
      (f := fun y => Φ (a, y) - Φ (a', y)) (C := ε / 3)
      ((ae_mem_vol hK).mono fun y hy => hclose y hy)
    simpa using this
  have h3 := hk a' ha'
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith

/-- **All starts on a compact interval of positive times.** -/
theorem compact_times (h : IsHeatKernel S.body C q) (hk : KernelLimit S q) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Icc a b, ∀ z : F.State k,
      |F.tv k (F.clock k t) z - Body.tv S.body q t (S.pos k z)| < ε := by
  intro ε hε
  have hΦ : ContinuousOn (fun p : (ℝ × S.V) × S.V => |q p.1.1 p.1.2 p.2 - 1|)
      ((Icc a b ×ˢ S.body) ×ˢ S.body) :=
    ((h.continuousOn.comp (f := fun p : (ℝ × S.V) × S.V => (p.1.1, p.1.2, p.2)) (by fun_prop)
      fun p (hp : p ∈ (Icc a b ×ˢ S.body) ×ˢ S.body) =>
        ⟨ha.trans_le hp.1.1.1, hp.1.2, hp.2⟩).sub continuousOn_const).abs
  filter_upwards [hk a ha ε hε, average_uniform_of_compact
    (isCompact_Icc.prod S.isCompact_body) hΦ ε hε] with k h1 h2 t ht z
  have e1 := Profile.abs_average_sub_le (a := fun w => |F.density k (F.clock k t) z w - 1|)
    (b := fun w => |q t (S.pos k z) (S.pos k w) - 1|) (η := ε) fun w =>
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        rw [sub_sub_sub_cancel_right]; exact (h1 t ht.1 z w).le)
  have e2 := h2 (t, S.pos k z) ⟨ht, S.pos_mem_body k z⟩
  rw [Profile.tv_eq, Body.tv]
  rw [abs_le] at e1
  rw [abs_lt] at e2 ⊢
  constructor <;> linarith

/-- Every point of the body is a limit of states. -/
theorem exists_states_tendsto (S : ScalingLimit F) {x : S.V} (hx : x ∈ S.body) :
    ∃ z : ∀ k, F.State k, Tendsto (fun k => S.pos k (z k)) atTop (𝓝 x) := by
  choose z hz using fun k => Finite.exists_min fun w : F.State k => dist (S.pos k w) x
  refine ⟨z, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [Compact.eventually_exists_pos_near S hε] with k hk
  obtain ⟨w, hw⟩ := hk x hx
  exact (hz k w).trans_lt hw

end Convergence

/-! ### Results for scaling limits of fibers -/

/-- Nonnegative functions that tend to zero uniformly have suprema tending to zero. -/
theorem tendsto_iSup_zero {ι : ℕ → Type*} [∀ k, Nonempty (ι k)] {e : ∀ k, ι k → ℝ}
    (h0 : ∀ k i, 0 ≤ e k i) (h : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i, e k i < ε) :
    Tendsto (fun k => ⨆ i, e k i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg (h0 k))]
  exact (ciSup_le fun i => (hk i).le).trans_lt (half_lt_self hε)

section Main

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

/-- **Small times**: the limiting distance tends to one uniformly over all starts. -/
theorem small_times (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ x ∈ S.body, 1 - ε < Body.tv S.body q t x := by
  intro ε hε
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  suffices H : ∃ δ > 0, ∀ x ∈ S.body, x ∈ S.body →
      ∀ t, 0 < t → t ≤ δ → 1 - ε < Body.tv S.body q t x by
    obtain ⟨δ, hδ, H⟩ := H
    exact ⟨δ, hδ, fun t h0 h1 x hx => H x hx hx t h0 h1⟩
  refine hK.induction_on (p := fun s => ∃ δ > 0, ∀ x ∈ s, x ∈ S.body →
    ∀ t, 0 < t → t ≤ δ → 1 - ε < Body.tv S.body q t x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro s s' hs ⟨δ, hδ, H⟩
    exact ⟨δ, hδ, fun x hx => H x (hs hx)⟩
  · rintro s s' ⟨δ, hδ, H⟩ ⟨δ', hδ', H'⟩
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx hxK t h0 h1 => ?_⟩
    exact hx.elim (fun hx => H x hx hxK t h0 (h1.trans (min_le_left _ _)))
      fun hx => H' x hx hxK t h0 (h1.trans (min_le_right _ _))
  · intro x hx
    obtain ⟨z, hz⟩ := exists_states_tendsto S hx
    obtain ⟨-, h1, -⟩ := Prescribed.tv_profile Λ hC h hz
    obtain ⟨δ, h2, hδ⟩ := ((h1.eventually_const_lt (sub_lt_self 1 hε)).and
      self_mem_nhdsWithin).exists
    have hδ : 0 < δ := hδ
    have hc : ContinuousOn (fun y => Body.tv S.body q δ y) S.body :=
      (Profile.continuousOn_tv hK hi h).comp (f := fun y => (δ, y)) (by fun_prop)
        fun y hy => ⟨hδ, hy⟩
    refine ⟨_, (hc x hx).eventually_const_lt h2, δ, hδ, fun y hy hyK t h0 h3 => ?_⟩
    obtain ⟨z', hz'⟩ := exists_states_tendsto S hyK
    exact (show 1 - ε < Body.tv S.body q δ y from hy).trans_le
      ((Prescribed.tv_profile Λ hC h hz').1.antitoneOn h0 hδ h3)

/-- **Large times**: the limiting distance tends to zero uniformly over all starts. -/
theorem large_times (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ∀ ε > 0, ∃ T > 0, ∀ t ≥ T, ∀ x ∈ S.body, Body.tv S.body q t x < ε := by
  intro ε hε
  have hp := Prescribed.kernelProperties S Λ hC h
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((Profile.strictProfile_body h hp).2.2.eventually_lt_const hε)
  refine ⟨max T 1, by positivity, fun t ht x hx => ?_⟩
  exact (Profile.tv_le_worstTV S.isCompact_body (Columns.interior_nonempty S) h hp
    (one_pos.trans_le ((le_max_right _ _).trans ht)) hx).trans_lt
      (hT t ((le_max_left _ _).trans ht))

/-- **Uniform convergence over all starts and all times** (`paper/spectra.tex`, lines 52-54). For
the matrix of Theorem A and every heat kernel of the limiting problem, the distance of the walk after
`⌊t L²⌋` steps from `z` converges to the distance at time `t` from `X_L z`, uniformly over all states
`z` and all `t ≥ 0`. At `t = 0` the two values are `1 - 1 / M` (`tv_zero`) and one. -/
theorem uniformTV (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ z : F.State k,
      |F.tv k (F.clock k t) z - limitTV S.body q t (S.pos k z)| < ε := by
  intro ε hε
  have hη : 0 < ε / 3 := by positivity
  have hp := Prescribed.kernelProperties S Λ hC h
  obtain ⟨δ, hδ, h0⟩ := small_times S Λ hC h (ε / 3) hη
  obtain ⟨T, -, h1⟩ := large_times S Λ hC h (ε / 3) hη
  filter_upwards [compact_times h (Kernel.kernelLimit S Λ hC h) hδ (max δ T) (ε / 3) hη]
    with k hk t ht z
  have hz := S.pos_mem_body k z
  have hw := tv_mem_Icc F k (F.clock k t) z
  have hl := limitTV_mem_Icc S.isCompact_body (Columns.interior_nonempty S) h hp t hz
  have hanti := Prescribed.tv_antitone k z
  rcases le_total t δ with h2 | h2
  · -- both distances are close to one
    have h3 : F.tv k (F.clock k δ) z ≤ F.tv k (F.clock k t) z :=
      hanti (Profile.clock_mono F k h2)
    have h4 := (abs_lt.1 (hk δ ⟨le_rfl, le_max_left _ _⟩ z)).1
    have h5 := h0 δ hδ le_rfl _ hz
    have h6 : 1 - ε / 3 < limitTV S.body q t (S.pos k z) := by
      rw [limitTV]
      split_ifs with h7
      · exact h0 t h7 h2 _ hz
      · linarith
    rw [abs_lt]
    constructor <;> linarith [hw.2, hl.2]
  · rw [limitTV_of_pos (hδ.trans_le h2)] at hl ⊢
    rcases le_total t (max δ T) with h3 | h3
    · exact (hk t ⟨h2, h3⟩ z).trans (by linarith)
    · -- both distances are close to zero
      have h4 : F.tv k (F.clock k t) z ≤ F.tv k (F.clock k (max δ T)) z :=
        hanti (Profile.clock_mono F k h3)
      have h5 := (abs_lt.1 (hk (max δ T) ⟨le_max_left _ _, le_rfl⟩ z)).2
      have h6 := h1 (max δ T) (le_max_right _ _) _ hz
      have h7 := h1 t ((le_max_right _ _).trans h3) _ hz
      rw [abs_lt]
      constructor <;> linarith [hw.1, hl.1]

/-- The error is at most one, so its supremum below is not a default value. -/
theorem error_le_one (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) (k : ℕ) (t : ℝ)
    (z : F.State k) : |F.tv k (F.clock k t) z - limitTV S.body q t (S.pos k z)| ≤ 1 := by
  have hw := tv_mem_Icc F k (F.clock k t) z
  have hl := limitTV_mem_Icc S.isCompact_body (Columns.interior_nonempty S) h
    (Prescribed.kernelProperties S Λ hC h) t (S.pos_mem_body k z)
  exact abs_le.2 ⟨by linarith [hw.1, hl.2], by linarith [hw.2, hl.1]⟩

/-- `uniformTV` for the supremum over the starts and `t ≥ 0`. -/
theorem tendsto_iSup_error (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    Tendsto (fun k => ⨆ a : Ici (0 : ℝ) × F.State k,
      |F.tv k (F.clock k a.1) a.2 - limitTV S.body q a.1 (S.pos k a.2)|) atTop (𝓝 0) := by
  have (k : ℕ) : Nonempty (Ici (0 : ℝ) × F.State k) := ⟨(⟨0, mem_Ici.2 le_rfl⟩, S.base k)⟩
  refine tendsto_iSup_zero (fun k a => abs_nonneg _) fun ε hε => ?_
  filter_upwards [uniformTV S Λ hC h ε hε] with k hk a
  exact hk a.1 (mem_Ici.1 a.1.2) a.2

/-- **The worst distance on the whole time axis.** For `t > 0` this is `Contract.ProfileLimit`. -/
theorem uniformWorstTV (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ 0,
      |F.worstTV k (F.clock k t) - limitWorstTV S.body q t| < ε := by
  intro ε hε
  filter_upwards [uniformTV S Λ hC h ε hε, Profile.profileLimit h
    (Prescribed.kernelProperties S Λ hC h) (Kernel.kernelLimit S Λ hC h) ε hε] with k h1 h2 t ht
  rcases ht.lt_or_eq with h3 | rfl
  · rw [limitWorstTV, ite_eq_left h3]
    exact h2 t h3
  · have h4 := h1 0 le_rfl (S.base k)
    rw [limitTV_zero, abs_lt] at h4
    rw [limitWorstTV, ite_eq_right (lt_irrefl 0), abs_lt]
    constructor <;> linarith [Profile.tv_le_worstTV' F k (F.clock k 0) (S.base k),
      (Profile.worstTV_mem_Icc F k (F.clock k 0)).2]

/-- The limiting distance is jointly continuous in `t ≥ 0` and the start, time zero included. -/
theorem continuousOn_limitTV (hC : IsEffective S Λ C) (h : IsHeatKernel S.body C q) :
    ContinuousOn (fun a : ℝ × S.V => limitTV S.body q a.1 a.2) (Ici 0 ×ˢ S.body) := by
  have hK := S.isCompact_body
  have hi := Columns.interior_nonempty S
  have hp := Prescribed.kernelProperties S Λ hC h
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  rcases (show 0 ≤ t from ht).lt_or_eq with h1 | rfl
  · have hN : ∀ᶠ a : ℝ × S.V in 𝓝 (t, x), 0 < a.1 :=
      (continuous_fst.tendsto (t, x)).eventually (lt_mem_nhds h1)
    have h2 := (Profile.continuousOn_tv hK hi h) (t, x) ⟨h1, hx⟩
    have h3 : Tendsto (fun a : ℝ × S.V => Body.tv S.body q a.1 a.2)
        (𝓝[Ici 0 ×ˢ S.body] (t, x)) (𝓝 (Body.tv S.body q t x)) := by
      refine h2.mono_left (le_inf inf_le_left (le_principal_iff.2 ?_))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with a h4 h5
        using ⟨h5, h4.2⟩
    change Tendsto _ _ (𝓝 (limitTV S.body q t x))
    rw [limitTV_of_pos h1]
    refine h3.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with a h4 using (limitTV_of_pos h4 a.2).symm
  · change Tendsto _ _ (𝓝 (limitTV S.body q 0 x))
    rw [limitTV_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := small_times S Λ hC h ε hε
    have hN : ∀ᶠ a : ℝ × S.V in 𝓝 ((0 : ℝ), x), a.1 < δ :=
      (continuous_fst.tendsto ((0 : ℝ), x)).eventually (gt_mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with a h2 h3
    have h4 := (limitTV_mem_Icc hK hi h hp a.1 h2.2).2
    have h5 : 1 - ε < limitTV S.body q a.1 a.2 := by
      rw [limitTV]
      split_ifs with h6
      · exact h1 a.1 h6 h3.le _ h2.2
      · linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The matrix of Theorem A and a heat kernel exist for all data of Chapter 4, so the hypotheses of
`uniformTV` can always be met. -/
theorem exists_uniformTV : ∃ C q, IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ≥ 0, ∀ z : F.State k,
      |F.tv k (F.clock k t) z - limitTV S.body q t (S.pos k z)| < ε := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA S Λ
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel_of_smoothDense S.isCompact_body hc hi
    hC.toIsPosDef (Neumann.smoothDense S.isCompact_body hc hi)
  exact ⟨C, q, hC, hq, uniformTV S Λ hC hq⟩

end Main

end ReflectedFiber.UniformTV
