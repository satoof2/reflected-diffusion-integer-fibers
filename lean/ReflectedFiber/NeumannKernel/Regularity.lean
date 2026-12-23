module

public import ReflectedFiber.NeumannKernel.Semigroup

/-!
# Neumann heat kernel: smoothing from a lower kernel

A symmetric Markov semigroup that dominates a continuous kernel carrying a fixed fraction of the
mass (`LowerKernel`), and that is uniformly continuous at time zero on continuous functions
(`UniformInitial`), is `Smoothing`: it maps `L²` to bounded functions with representatives
continuous on all of `K`.

The two hypotheses are proved for the reflected semigroup in `NeumannKernel.Comparison`. The
argument follows `neumannSemigroupL2_ultracontractive` and `neumannSemigroupL2_continuous` in
BirkhoffMix (`satoof2/sharp-mixing-birkhoff`, commit 23f9bca3, `lean/BirkhoffMix/Neumann.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.NeumannKernel

open ReflectedFiber.Neumann

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {T : ℝ → L2 K →L[ℝ] L2 K}

/-- `vec t x` is a kernel `γ t x ·` with `∫ γ t x y f y dν(y) ≤ T t f x` for `f ≥ 0`. For
`0 < t ≤ 1` it is continuous in `x`, has norm at most `M t⁻ᵖ` and mass at least `m`. -/
structure LowerKernel (T : ℝ → L2 K →L[ℝ] L2 K) (vec : ℝ → V → L2 K) (p M m : ℝ) : Prop where
  pos : 0 < m
  lt_one : m < 1
  continuousOn : ∀ t, 0 < t → t ≤ 1 → ∀ f, ContinuousOn (fun x => ⟪vec t x, f⟫) K
  norm_le : ∀ t, 0 < t → t ≤ 1 → ∀ x ∈ K, ‖vec t x‖ ≤ M * t ^ (-p)
  mass : ∀ t, 0 < t → t ≤ 1 → ∀ x ∈ K, m ≤ ⟪vec t x, unit K⟫
  le : ∀ t, 0 < t → t ≤ 1 → ∀ f, 0 ≤ f → ∀ᵐ x ∂Body.vol K, ⟪vec t x, f⟫ ≤ T t f x

/-- Uniform convergence to the initial value for continuous functions. -/
def UniformInitial (hB : IsBody K) (T : ℝ → L2 K →L[ℝ] L2 K) : Prop :=
  ∀ (g : V → ℝ) (hg : ContinuousOn g K), ∀ ε > 0, ∀ᶠ t in 𝓝[>] 0,
    ∀ᵐ y ∂Body.vol K, |T t (hB.toL2 hg) y - g y| ≤ ε

variable {vec : ℝ → V → L2 K} {p M m : ℝ}

/-- The part of `T t` not carried by the lower kernel is a contraction by `1 - m` in the supremum
norm. -/
theorem LowerKernel.residual (hG : LowerKernel T vec p M m) (hT : SymmetricMarkov T)
    (hB : IsBody K) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {B : ℝ} (hB0 : 0 ≤ B) {f : L2 K}
    (hf : |f| ≤ B • unit K) :
    ∀ᵐ x ∂Body.vol K, |T t f x - ⟪vec t x, f⟫| ≤ (1 - m) * B := by
  have h1 : 0 ≤ B • unit K - f := sub_nonneg.2 ((le_abs_self f).trans hf)
  have h2 : 0 ≤ B • unit K + f := by
    have := (neg_le_abs f).trans hf
    rwa [neg_le_iff_add_nonneg] at this
  filter_upwards [hG.le t ht ht1 _ h1, hG.le t ht ht1 _ h2, hB.ae_mem, smul_unit_ae (K := K) B,
    Lp.coeFn_sub (B • unit K) (T t f), Lp.coeFn_add (B • unit K) (T t f)] with x h3 h4 hx h5 h6 h7
  have hm := mul_le_mul_of_nonneg_left (hG.mass t ht ht1 x hx) hB0
  rw [map_sub, map_smul, hT.unit ht.le, h6, Pi.sub_apply, h5, inner_sub_right,
    real_inner_smul_right] at h3
  rw [map_add, map_smul, hT.unit ht.le, h7, Pi.add_apply, h5, inner_add_right,
    real_inner_smul_right] at h4
  rw [abs_le]
  constructor <;> linarith

theorem exists_time_fraction {ρ : ℝ} (hρ : ρ < 1) (p : ℝ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ρ * b ^ (-p) < 1 := by
  have hc : ContinuousAt (fun b : ℝ => ρ * b ^ (-p)) 1 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl one_ne_zero))
  have h : ∀ᶠ b in 𝓝[<] (1 : ℝ), ρ * b ^ (-p) < 1 :=
    (hc.eventually (gt_mem_nhds (by simpa using hρ))).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ b in 𝓝[<] (1 : ℝ), 0 < b :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 := self_mem_nhdsWithin
  exact (hp.and (hl.and h)).exists

/-- Ultracontractivity for bounded functions, with a constant independent of their bound. -/
theorem LowerKernel.bound_of_bounded (hG : LowerKernel T vec p M m) (hT : SymmetricMarkov T)
    (hB : IsBody K) (hM : 0 ≤ M) :
    ∃ L, 0 ≤ L ∧ ∀ (f : L2 K) (A : ℝ), 0 ≤ A → |f| ≤ A • unit K → ∀ t, 0 < t → t ≤ 1 →
      |T t f| ≤ (L * t ^ (-p) * ‖f‖) • unit K := by
  obtain ⟨b, hb, hb1, hβ⟩ := exists_time_fraction (sub_lt_self 1 hG.pos) p
  have hρ0 : 0 ≤ 1 - m := sub_nonneg.2 hG.lt_one.le
  have h1 : 0 < 1 - b := sub_pos.2 hb1
  have h2 : 0 < 1 - (1 - m) * b ^ (-p) := sub_pos.2 hβ
  set L := M * (1 - b) ^ (-p) / (1 - (1 - m) * b ^ (-p)) with hLdef
  have hL : 0 ≤ L := by positivity
  have hLe : L * (1 - (1 - m) * b ^ (-p)) = M * (1 - b) ^ (-p) := div_mul_cancel₀ _ h2.ne'
  refine ⟨L, hL, fun f A hA hf => ?_⟩
  have hn (n : ℕ) : ∀ t, 0 < t → t ≤ 1 →
      |T t f| ≤ (L * t ^ (-p) * ‖f‖ + (1 - m) ^ n * A) • unit K := by
    induction n with
    | zero =>
      intro t ht _
      have h3 := abs_le_smul_unit.1 (hT.abs_le_smul_unit ht.le hf)
      refine abs_le_smul_unit.2 (h3.mono fun x hx => hx.trans ?_)
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    | succ n ih =>
      intro t ht ht1
      have hs : 0 < (1 - b) * t := by positivity
      have hr : 0 < b * t := by positivity
      have hs1 : (1 - b) * t ≤ 1 := by nlinarith
      have hr1 : b * t ≤ 1 := by nlinarith
      have hB0 : 0 ≤ L * (b * t) ^ (-p) * ‖f‖ + (1 - m) ^ n * A := by positivity
      refine abs_le_smul_unit.2 ?_
      have e : T t f = T ((1 - b) * t) (T (b * t) f) := by
        rw [← hT.add hs.le hr.le]; congr 2; ring
      rw [e]
      filter_upwards [hG.residual hT hB hs hs1 hB0 (ih _ hr hr1), hB.ae_mem] with x h3 hx
      have h4 : |⟪vec ((1 - b) * t) x, T (b * t) f⟫| ≤ M * ((1 - b) * t) ^ (-p) * ‖f‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul (hG.norm_le _ hs hs1 x hx)
          (hT.norm_le hr.le f) (norm_nonneg _) (by positivity))
      have h5 : |T ((1 - b) * t) (T (b * t) f) x| ≤ M * ((1 - b) * t) ^ (-p) * ‖f‖ +
          (1 - m) * (L * (b * t) ^ (-p) * ‖f‖ + (1 - m) ^ n * A) := by
        rw [abs_le] at h3 h4 ⊢
        constructor <;> linarith
      refine h5.trans_eq ?_
      rw [Real.mul_rpow h1.le ht.le, Real.mul_rpow hb.le ht.le, pow_succ]
      linear_combination -(t ^ (-p) * ‖f‖) * hLe
  intro t ht ht1
  refine abs_le_smul_unit.2 ?_
  filter_upwards [ae_all_iff.2 fun n => abs_le_smul_unit.1 (hn n t ht ht1)] with x hx
  have hlim : Tendsto (fun n : ℕ => L * t ^ (-p) * ‖f‖ + (1 - m) ^ n * A) atTop
      (𝓝 (L * t ^ (-p) * ‖f‖ + 0 * A)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 (sub_lt_self 1 hG.pos)).mul_const A).const_add _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (.of_forall hx)

/-- **Ultracontractivity**: `L²` is mapped to bounded functions at positive times. -/
theorem LowerKernel.ultracontractive (hG : LowerKernel T vec p M m) (hT : SymmetricMarkov T)
    (hB : IsBody K) (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 ≤ C ∧ ∀ f, |T t f| ≤ (C * ‖f‖) • unit K := by
  obtain ⟨L, hL, h⟩ := hG.bound_of_bounded hT hB hM
  have hs : 0 < min t 1 := lt_min ht one_pos
  have hs1 : min t 1 ≤ 1 := min_le_right _ _
  have hC : 0 ≤ L * min t 1 ^ (-p) := by positivity
  have key (f : L2 K) : |T (min t 1) f| ≤ (L * min t 1 ^ (-p) * ‖f‖) • unit K := by
    have hcl : IsClosed {f : L2 K | |T (min t 1) f| ≤ (L * min t 1 ^ (-p) * ‖f‖) • unit K} :=
      isClosed_le (continuous_abs_L2.comp (T (min t 1)).continuous)
        ((continuous_const.mul continuous_norm).smul continuous_const)
    refine closure_minimal ?_ hcl (Lp.dense_hasCompactSupport_contDiff
      (E := V) (F := ℝ) (μ := ProbabilityTheory.cond volume K) (p := 2) (by norm_num) f)
    rintro w ⟨g, hw, -, hd⟩
    obtain ⟨A, hA⟩ := hB.isCompact.exists_bound_of_continuousOn hd.continuous.continuousOn
    refine h w |A| (abs_nonneg _) (abs_le_smul_unit.2 ?_) _ hs hs1
    filter_upwards [hw, hB.ae_mem] with x h1 h2
    rw [h1, ← Real.norm_eq_abs]
    exact (hA x h2).trans (le_abs_self _)
  refine ⟨_, hC, fun f => ?_⟩
  have h0 : 0 ≤ t - min t 1 := sub_nonneg.2 (min_le_left _ _)
  have e : T t f = T (min t 1) (T (t - min t 1) f) := by
    rw [← hT.add hs.le h0, add_sub_cancel]
  rw [e]
  refine abs_le_smul_unit.2 ((abs_le_smul_unit.1 (key _)).mono fun x hx => hx.trans ?_)
  exact mul_le_mul_of_nonneg_left (hT.norm_le h0 f) hC

/-- A uniform limit of functions continuous on `K` is continuous on `K`. -/
theorem IsBody.exists_rep_of_approx (hB : IsBody K) {u : V → ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n, ∃ g : V → ℝ, ContinuousOn g K ∧ ∀ᵐ x ∂Body.vol K, |u x - g x| ≤ b n) :
    ∃ g : V → ℝ, ContinuousOn g K ∧ u =ᵐ[Body.vol K] g := by
  choose g hg hu using h
  have hd (n k : ℕ) (x : V) (hx : x ∈ K) : |g n x - g k x| ≤ b n + b k := by
    refine hB.le_of_ae_le ((hg n).sub (hg k)).abs continuousOn_const (g := fun _ => b n + b k) ?_ hx
    filter_upwards [hu n, hu k] with y h1 h2
    change |g n y - g k y| ≤ _
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hC : UniformCauchySeqOn g atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun n hn k hk x hx => ?_⟩
    rw [Real.dist_eq]
    linarith [hd n k x hx, hN n hn, hN k hk]
  choose! G hG using fun x (hx : x ∈ K) => cauchySeq_tendsto_of_complete (hC.cauchySeq hx)
  have hlim := hC.tendstoUniformlyOn_of_tendsto hG
  refine ⟨G, hlim.continuousOn (.of_forall hg), ?_⟩
  filter_upwards [ae_all_iff.2 hu, hB.ae_mem] with x h1 hx
  refine tendsto_nhds_unique ?_ (hG x hx)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact h1 n

/-- One step of the approximation by continuous functions: the error improves by a factor. -/
theorem LowerKernel.improve (hG : LowerKernel T vec p M m) (hT : SymmetricMarkov T)
    (hB : IsBody K) (hI : UniformInitial hB T) {u : L2 K}
    (hu : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᵐ x ∂Body.vol K, |T h u x - u x| ≤ ε) {α B : ℝ}
    (hα : 1 - m < α) (hB0 : 0 < B) {g : V → ℝ} (hg : ContinuousOn g K)
    (hug : ∀ᵐ x ∂Body.vol K, |u x - g x| ≤ B) :
    ∃ G : V → ℝ, ContinuousOn G K ∧ ∀ᵐ x ∂Body.vol K, |u x - G x| ≤ α * B := by
  have hε : 0 < (α - (1 - m)) * B / 2 := by
    have := sub_pos.2 hα
    positivity
  have h01 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 :=
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one))
  obtain ⟨h, ⟨hh, hh1⟩, h1, h2⟩ := (h01.and ((hu _ hε).and (hI g hg _ hε))).exists
  have h3 : |u - hB.toL2 hg| ≤ B • unit K := by
    refine abs_le_smul_unit.2 ?_
    filter_upwards [hug, hB.toL2_ae hg, Lp.coeFn_sub u (hB.toL2 hg)] with x h4 h5 h6
    rwa [h6, Pi.sub_apply, h5]
  refine ⟨fun x => g x + ⟪vec h x, u - hB.toL2 hg⟫, hg.add (hG.continuousOn h hh hh1 _), ?_⟩
  filter_upwards [h1, h2, hG.residual hT hB hh hh1 hB0.le h3,
    Lp.coeFn_sub (T h u) (T h (hB.toL2 hg))] with x h4 h5 h6 h7
  rw [map_sub, h7, Pi.sub_apply] at h6
  rw [abs_le] at h4 h5 h6 ⊢
  constructor <;> linarith

/-- **Smoothing up to the boundary.** -/
theorem LowerKernel.smoothing (hG : LowerKernel T vec p M m) (hT : SymmetricMarkov T)
    (hB : IsBody K) (hM : 0 ≤ M) (hI : UniformInitial hB T) : Smoothing T where
  bound t ht := by
    obtain ⟨C, -, h⟩ := hG.ultracontractive hT hB hM ht
    exact ⟨C, fun f => abs_le_smul_unit.1 (h f)⟩
  rep t ht f := by
    obtain ⟨C, hC, h⟩ := hG.ultracontractive hT hB hM ht
    obtain ⟨α, hα, hα1⟩ := exists_between (sub_lt_self 1 hG.pos)
    have hα0 : 0 < α := (sub_nonneg.2 hG.lt_one.le).trans_lt hα
    have hu : ∀ ε > 0, ∀ᶠ s in 𝓝[>] 0, ∀ᵐ x ∂Body.vol K, |T s (T t f) x - T t f x| ≤ ε := by
      intro ε hε
      have h1 := (hT.continuousOn f 0 self_mem_Ici).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rw [hT.zero] at h1
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1).const_mul C
      rw [mul_zero] at h2
      filter_upwards [h2.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with s h3 hs
      have hs : 0 < s := hs
      have e : T s (T t f) = T t (T s f) := by
        rw [← hT.add hs.le ht.le, add_comm, hT.add ht.le hs.le]
      filter_upwards [abs_le_smul_unit.1 (h (T s f - f)), Lp.coeFn_sub (T t (T s f)) (T t f)]
        with x h4 h5
      rw [map_sub, h5, Pi.sub_apply] at h4
      rw [e]
      exact h4.trans h3.le
    have hA : 0 < C * ‖f‖ + 1 := by positivity
    have hlim : Tendsto (fun n : ℕ => α ^ n * (C * ‖f‖ + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const (C * ‖f‖ + 1)
    refine hB.exists_rep_of_approx hlim fun n => ?_
    induction n with
    | zero =>
      refine ⟨fun _ => 0, continuousOn_const, ?_⟩
      filter_upwards [abs_le_smul_unit.1 (h f)] with x hx
      rw [sub_zero, pow_zero, one_mul]
      linarith
    | succ n ih =>
      obtain ⟨g, hg, hug⟩ := ih
      obtain ⟨G, h1, h2⟩ := hG.improve hT hB hI hu hα (by positivity) hg hug
      refine ⟨G, h1, ?_⟩
      rw [pow_succ', mul_assoc]
      exact h2

end ReflectedFiber.NeumannKernel
