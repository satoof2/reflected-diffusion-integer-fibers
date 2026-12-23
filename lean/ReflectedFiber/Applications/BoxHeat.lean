import ReflectedFiber.Applications.BoxHeat.Spectrum
import ReflectedFiber.Consequences.NoCutoff

/-!
# Boxes: the product heat kernel, the worst corner and every fixed threshold

`paper/special.tex`, "Independent coordinate directions", and the row "Interval and box" of
`paper/comparisons.tex`. The box `∏ [0, n_i]` is encoded by pairs with sums `n_i`; one of the `d`
coordinate transfers is attempted at each step, with probability `1 / (4 d)` for each sign. The
discrete coordinates are never updated simultaneously. The factorization belongs to the limit only.

The hypotheses are those of `Boxes d`: `n_i / L → a_i` with some `a_i > 0`. The main case of the paper
is `0 < a_i` for all `i`. If `a_i = 0`, the direction `i` is collapsed, with bounded, diverging or
oscillating width, and still receives its share of the proposals.

* `profile`: `½ ∫_{[0,1]^d} |∏ i, K_{t_i}(0, y_i) - 1| dy` with `t_i = t / (4 d a_i²)`.
* `corner_worst`: every corner of the limit body attains the maximal distance, which is `profile`.
* `mixing_limit`: for `0 < ε < 1` the mixing time divided by `L²` tends to the unique root of
  `profile B t = ε`.
* `mixing_limit_single`: with a single noncollapsed direction the limit is `4 d a² H(ε)`, where `H` is
  the threshold of the unit interval with generator `∂²`.
* `first_eigenvalue` (in `BoxHeat.Spectrum`): the first positive eigenvalue is `π² / (4 d max a_i²)`.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter MeasureTheory Set Topology
open scoped Real

variable {d : ℕ}

/-- The product integral on the unit cube. The factors of collapsed directions are absent. -/
noncomputable def profile (B : Boxes d) (t : ℝ) : ℝ :=
  open Classical in
  1 / 2 * ∫ y in Icc (0 : Fin d → ℝ) 1,
    |∏ i with 0 < B.a i, K (t / (4 * d * B.a i ^ 2)) 0 (y i) - 1|

/-- The integral of the paper, when no direction collapses. -/
theorem profile_of_pos (B : Boxes d) (h : ∀ i, 0 < B.a i) (t : ℝ) :
    profile B t = 1 / 2 * ∫ y in Icc (0 : Fin d → ℝ) 1,
      |∏ i, K (t / (4 * d * B.a i ^ 2)) 0 (y i) - 1| := by
  simp [profile, h]

/-- The projection of the cube to some of its coordinates preserves uniform probability. -/
theorem measurePreserving_active (p : Fin d → Prop) [DecidablePred p] :
    MeasurePreserving (fun (y : Fin d → ℝ) (i : {i // p i}) => y i)
      (cube (Fin d)) (cube {i // p i}) :=
  measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ => volume.restrict (Icc (0 : ℝ) 1)) p)

theorem profile_eq (B : Boxes d) {t : ℝ} (ht : 0 < t) : profile B t =
    1 / 2 * ∫ y, |∏ i : Active B, K (boxTime B t i) 0 (y i) - 1| ∂cube (Active B) := by
  classical
  have hu (i : Active B) : 0 < boxTime B t i := by
    have : 0 < d := Fin.pos i.1
    have : (0 : ℝ) < d := Nat.cast_pos.2 this
    have := i.2
    unfold boxTime
    positivity
  have hc : Continuous fun y : Active B → ℝ => |∏ i : Active B, K (boxTime B t i) 0 (y i) - 1| := by
    have := fun i => continuous_K_right (hu i) 0
    fun_prop
  have hm := measurePreserving_active fun i => 0 < B.a i
  rw [profile, ← cube_eq, ← hm.map_eq,
    integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  congr 2
  funext y
  rw [Finset.prod_subtype _ (p := fun i => 0 < B.a i) (by simp)]
  rfl

variable [NeZero d] {B : Boxes d} {q : ℝ → B.limit.V → B.limit.V → ℝ}

/-! ### The worst corner -/

/-- The distance to equilibrium as an integral over the unit cube. -/
theorem tv_eq (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t)
    {x : B.limit.V} (hx : x ∈ B.limit.body) : Body.tv B.limit.body q t x =
      1 / 2 * ∫ y, |∏ i : Active B, K (boxTime B t i) (chart B x i) (y i) - 1| ∂cube (Active B) := by
  rw [Body.tv, ← map_vol, (show MeasurableEmbedding (chart B) from
    (chart B).toHomeomorph.measurableEmbedding).integral_map]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol B.limit.isCompact_body] with y hy
  rw [heat_eq hq ht hx hy]
  rfl

/-- A corner of the limit body: every coordinate is `0` or `a i`. -/
def IsCorner (x : B.limit.V) : Prop := ∀ i, x.1 (lo i) = 0 ∨ x.1 (lo i) = B.a i

theorem IsCorner.mem {x : B.limit.V} (h : IsCorner x) : x ∈ B.limit.body := by
  refine (mem_body B).2 fun i => ?_
  rcases h i with h | h <;> rw [h]
  · exact ⟨le_rfl, B.a_nonneg i⟩
  · exact ⟨B.a_nonneg i, le_rfl⟩

theorem tv_corner (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t)
    {x : B.limit.V} (hx : IsCorner x) : Body.tv B.limit.body q t x = profile B t := by
  rw [tv_eq hq ht hx.mem, profile_eq B ht, fold_corner]
  intro i
  rw [chart_apply]
  rcases hx i with h | h
  · left; rw [h, zero_div]
  · right; rw [h, div_self i.2.ne']

theorem tv_le_profile (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t)
    {x : B.limit.V} (hx : x ∈ B.limit.body) : Body.tv B.limit.body q t x ≤ profile B t := by
  rw [tv_eq hq ht hx, profile_eq B ht]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact fold_le (u := fun i : Active B => boxTime B t i) (fun i => boxTime_pos B ht i.2) (chart B x)

theorem isCorner_zero : IsCorner (0 : B.limit.V) := fun _ => Or.inl rfl

/-- The worst distance is the product integral. -/
theorem worst_eq (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t) :
    Body.worstTV B.limit.body q t = profile B t := by
  have : Nonempty B.limit.body := ⟨⟨0, isCorner_zero.mem⟩⟩
  refine le_antisymm (ciSup_le fun x => tv_le_profile hq ht x.2) ?_
  rw [← tv_corner hq ht (isCorner_zero (B := B))]
  exact le_ciSup (f := fun x : B.limit.body => Body.tv B.limit.body q t x)
    ⟨profile B t, by rintro _ ⟨x, rfl⟩; exact tv_le_profile hq ht x.2⟩ ⟨0, isCorner_zero.mem⟩

/-- **All corners attain the maximal distance at every positive time.** -/
theorem corner_worst (hq : Body.IsHeatKernel B.limit.body (coeff B) q) {t : ℝ} (ht : 0 < t)
    {x : B.limit.V} (hx : IsCorner x) :
    Body.tv B.limit.body q t x = Body.worstTV B.limit.body q t ∧
      ∀ y ∈ B.limit.body, Body.tv B.limit.body q t y ≤ Body.tv B.limit.body q t x := by
  rw [worst_eq hq ht, tv_corner hq ht hx]
  exact ⟨rfl, fun y hy => tv_le_profile hq ht hy⟩

/-! ### Fixed thresholds -/

variable (B) in
/-- The product integral decreases strictly from one to zero. -/
theorem profile_strictAnti : StrictAntiOn (profile B) (Ioi 0) ∧
    Tendsto (profile B) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (profile B) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_heat B
  obtain ⟨h1, h2, h3⟩ := Profile.strictProfile_body hq (kernelProperties hq)
  refine ⟨fun s hs t ht hst => ?_, ?_, ?_⟩
  · rw [← worst_eq hq hs, ← worst_eq hq ht]
    exact h1 hs ht hst
  · refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using worst_eq hq ht
  · refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using worst_eq hq ht

variable (B) in
/-- The worst discrete distance converges to the product integral, uniformly over positive times. -/
theorem profile_limit : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t > 0,
    |B.family.worstTV k (B.family.clock k t) - profile B t| < ε := by
  obtain ⟨q, hq⟩ := exists_heat B
  intro ε hε
  filter_upwards [Profile.profileLimit hq (kernelProperties hq) (kernelLimit hq) ε hε]
    with k hk t ht
  rw [← worst_eq hq ht]
  exact hk t ht

variable (B) in
/-- **The product integral gives every fixed threshold.** For `0 < ε < 1` the equation
`profile B τ = ε` has exactly one positive root, and `T_L(ε) / L²` converges to it. -/
theorem mixing_limit {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ τ, 0 < τ ∧ profile B τ = ε ∧
    (∀ t, 0 < t → profile B t = ε → t = τ) ∧
      Tendsto (fun k => (B.family.mixTime k ε : ℝ) / (B.scale k : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨q, hq⟩ := exists_heat B
  have hp := kernelProperties hq
  obtain ⟨h2, h3⟩ := NoCutoff.mixTime_spec hq hp h0 h1
  rw [worst_eq hq h2] at h3
  exact ⟨_, h2, h3, fun t ht h => (profile_strictAnti B).1.injOn ht h2 (h.trans h3.symm),
    NoCutoff.tendsto_mixTime hq hp (kernelLimit hq) h0 h1⟩

variable (B) in
/-- The limit of the mixing times at any root of the integral equation. -/
theorem mixing_limit_of_root {τ : ℝ} (hτ : 0 < τ) (h0 : 0 < profile B τ) (h1 : profile B τ < 1) :
    Tendsto (fun k => (B.family.mixTime k (profile B τ) : ℝ) / (B.scale k : ℝ) ^ 2) atTop
      (𝓝 τ) := by
  obtain ⟨σ, -, -, h, hl⟩ := mixing_limit B h0 h1
  rw [← h τ hτ rfl] at hl
  exact hl

/-! ### One noncollapsed direction -/

/-- The threshold of the unit interval with generator `∂²`. `Interval.H` belongs to the generator
`(1 / 4) ∂²`. -/
noncomputable def H (ε : ℝ) : ℝ := Interval.H ε / 4

/-- The distance of the unit interval at time `u`, started at an endpoint. -/
noncomputable def segmentProfile (u : ℝ) : ℝ := 1 / 2 * ∫ y in Icc (0 : ℝ) 1, |K u 0 y - 1|

theorem segmentProfile_eq (u : ℝ) :
    segmentProfile u = ∫ v in (0 : ℝ)..1, |Interval.series (4 * u) v| := by
  have h (v : ℝ) : |K u 0 v - 1| = 2 * |Interval.series (4 * u) v| := by
    rw [K_zero, circle, add_sub_cancel_left, abs_mul, abs_two]
    refine congrArg (fun s => 2 * |s|) (tsum_congr fun l => ?_)
    rw [term]
    congr 2 <;> ring
  simp only [segmentProfile, h]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  ring

/-- `H ε` is the unique root of `½ ∫₀¹ |K_u(0, y) - 1| dy = ε`. -/
theorem H_spec {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < H ε ∧ segmentProfile (H ε) = ε ∧ ∀ u, 0 < u → segmentProfile u = ε → u = H ε := by
  obtain ⟨a, b, c⟩ := Interval.H_integral_unique h0 h1
  refine ⟨div_pos a (by norm_num), ?_, fun u hu h => ?_⟩
  · rw [segmentProfile_eq, H, mul_div_cancel₀ _ (by norm_num), b]
  · rw [segmentProfile_eq] at h
    rw [H, ← c (4 * u) (by positivity) h]
    ring

omit [NeZero d] in
theorem profile_single (B : Boxes d) {j : Fin d} (hj : 0 < B.a j) (h : ∀ i ≠ j, B.a i = 0)
    {t : ℝ} (ht : 0 < t) : profile B t = segmentProfile (t / (4 * d * B.a j ^ 2)) := by
  classical
  have hf : (Finset.univ.filter fun i => 0 < B.a i) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi => by_contra fun hne => hi.ne' (h i hne), fun hi => hi ▸ hj⟩
  have hm := measurePreserving_eval (fun _ : Fin d => volume.restrict (Icc (0 : ℝ) 1)) j
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Fin.pos j)
  have hc := continuous_K_right (show 0 < t / (4 * d * B.a j ^ 2) by positivity) 0
  have hc' : Continuous fun y => |K (t / (4 * d * B.a j ^ 2)) 0 y - 1| := by fun_prop
  rw [segmentProfile, ← hm.map_eq,
    integral_map hm.measurable.aemeasurable hc'.aestronglyMeasurable, profile, ← cube_eq]
  simp only [hf, Finset.prod_singleton]

variable (B) in
/-- **One noncollapsed direction.** The steps in the collapsed directions are invisible, but their
share in `4 d` remains: the limit is `4 d a² H(ε)`. -/
theorem mixing_limit_single {j : Fin d} (hj : 0 < B.a j) (h : ∀ i ≠ j, B.a i = 0) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (B.family.mixTime k ε : ℝ) / (B.scale k : ℝ) ^ 2) atTop
      (𝓝 (4 * d * B.a j ^ 2 * H ε)) := by
  have hd := d_pos (d := d)
  obtain ⟨a, b, -⟩ := H_spec h0 h1
  obtain ⟨τ, -, -, hu, hl⟩ := mixing_limit B h0 h1
  rwa [hu (4 * d * B.a j ^ 2 * H ε) (by positivity) (by
    rw [profile_single B hj h (by positivity), mul_div_cancel_left₀ _ (by positivity), b])]

end ReflectedFiber.Applications.BoxHeat
