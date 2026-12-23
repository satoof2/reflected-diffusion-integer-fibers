module

public import ReflectedFiber.Contracts
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Laws on the space of continuous paths

The general part of the chapter "The process from a corner" (`paper/kernels.tex`). No walk occurs.

* `dist_le_of_dyadic`: increments over adjacent dyadic points control the modulus of continuity.
* `isTightMeasureSet_of_moments`: laws of paths in a compact set with
  `E |ω s - ω t|⁴ ≤ C |s - t|²` form a tight set.
* `IsReflectedLaw.eq`: a law with given start and transition density is unique.

The first two follow the paper, with `2^(-γ) = 9/10`, so that `2 · 4⁻¹ · (9/10)⁻⁴ = 5000/6561 < 1`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.Paths

/-! ### Chaining over dyadic points -/

section Chaining

variable {V : Type*} [PseudoMetricSpace V] {g : ℝ → V} {a : ℝ} {J l : ℕ}

theorem dist_floor_le (hg : Continuous g) (ha0 : 0 ≤ a) (ha : a < 1)
    (h : ∀ j ≥ J, ∀ i : ℕ, i < 2 ^ j →
      dist (g ((i : ℝ) / 2 ^ j)) (g (((i + 1 : ℕ) : ℝ) / 2 ^ j)) ≤ a ^ j)
    (hl : J ≤ l) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    dist (g ((⌊u * 2 ^ l⌋₊ : ℝ) / 2 ^ l)) (g u) ≤ a ^ l / (1 - a) := by
  set f : ℕ → V := fun i => g ((⌊u * 2 ^ (l + i)⌋₊ : ℝ) / 2 ^ (l + i)) with hf
  have hstep : ∀ i, dist (f i) (f (i + 1)) ≤ a ^ l * a ^ i := by
    intro i
    have hj : J ≤ l + i + 1 := by omega
    set N := ⌊u * 2 ^ (l + i)⌋₊ with hN
    set M := ⌊u * 2 ^ (l + i + 1)⌋₊ with hM
    have e : (N : ℝ) / 2 ^ (l + i) = ((2 * N : ℕ) : ℝ) / 2 ^ (l + i + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
    have h1 : 2 * N ≤ M := Nat.le_floor (by
      have := Nat.floor_le (show 0 ≤ u * 2 ^ (l + i) by positivity)
      push_cast
      rw [pow_succ]
      linarith)
    have h2 : M < 2 * N + 2 := (Nat.floor_lt (by positivity)).2 (by
      have := Nat.lt_floor_add_one (u * 2 ^ (l + i))
      push_cast
      rw [pow_succ]
      linarith)
    have hb : dist (f i) (f (i + 1)) ≤ a ^ (l + i + 1) := by
      change dist (g ((N : ℝ) / 2 ^ (l + i))) (g ((M : ℝ) / 2 ^ (l + i + 1))) ≤ _
      rw [e]
      obtain h3 | h3 : M = 2 * N ∨ M = 2 * N + 1 := by omega
      · rw [h3, dist_self]
        positivity
      · rw [h3]
        refine h _ hj _ ?_
        have h4 : (M : ℝ) ≤ 2 ^ (l + i + 1) :=
          (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) hu1)
        have h5 : M ≤ 2 ^ (l + i + 1) := by exact_mod_cast h4
        omega
    refine hb.trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one ha0 ha.le (Nat.le_succ _)
  have hlim : Tendsto f atTop (𝓝 (g u)) := by
    refine (hg.tendsto u).comp ((tendsto_nat_floor_mul_div_atTop hu0).comp
      (f := fun i : ℕ => (2 : ℝ) ^ (l + i)) ?_)
    refine (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp ?_
    exact tendsto_atTop_mono (fun i => Nat.le_add_left i l) tendsto_id
  simpa [hf] using dist_le_of_le_geometric_of_tendsto₀ a (a ^ l) ha hstep hlim

/-- If the increments over adjacent dyadic points of `[0, 1]` of level `j ≥ J` are at most `a ^ j`,
the path has the modulus of continuity `|u - v| ≤ 2⁻ˡ → |g u - g v| ≤ C a ^ l` for `l ≥ J`. -/
theorem dist_le_of_dyadic (hg : Continuous g) (ha0 : 0 ≤ a) (ha : a < 1)
    (h : ∀ j ≥ J, ∀ i : ℕ, i < 2 ^ j →
      dist (g ((i : ℝ) / 2 ^ j)) (g (((i + 1 : ℕ) : ℝ) / 2 ^ j)) ≤ a ^ j)
    (hl : J ≤ l) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (huv : |u - v| ≤ 1 / 2 ^ l) : dist (g u) (g v) ≤ (1 + 2 / (1 - a)) * a ^ l := by
  wlog hle : u ≤ v generalizing u v
  · rw [dist_comm]
    exact this hv hu (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  have h1 := dist_floor_le hg ha0 ha h hl hu.1 hu.2
  have h2 := dist_floor_le hg ha0 ha h hl hv.1 hv.2
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  set N := ⌊u * 2 ^ l⌋₊ with hN
  set M := ⌊v * 2 ^ l⌋₊ with hM
  have h3 : N ≤ M := Nat.floor_mono (mul_le_mul_of_nonneg_right hle hp.le)
  have h4 : M < N + 2 := (Nat.floor_lt (mul_nonneg hv.1 hp.le)).2 (by
    have h5 := Nat.lt_floor_add_one (u * 2 ^ l)
    have h6 : (v - u) * 2 ^ l ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), le_div_iff₀ hp] at huv
      exact huv
    push_cast
    linarith)
  have h5 : dist (g ((N : ℝ) / 2 ^ l)) (g ((M : ℝ) / 2 ^ l)) ≤ a ^ l := by
    obtain h6 | h6 : M = N ∨ M = N + 1 := by omega
    · rw [h6, dist_self]
      positivity
    · rw [h6]
      refine h _ hl _ ?_
      have h7 : (M : ℝ) ≤ 2 ^ l :=
        (Nat.floor_le (mul_nonneg hv.1 hp.le)).trans (mul_le_of_le_one_left hp.le hv.2)
      have h8 : M ≤ 2 ^ l := by exact_mod_cast h7
      omega
  have h6 := dist_triangle4 (g u) (g ((N : ℝ) / 2 ^ l)) (g ((M : ℝ) / 2 ^ l)) (g v)
  rw [dist_comm (g u) (g ((N : ℝ) / 2 ^ l))] at h6
  have h7 : (1 + 2 / (1 - a)) * a ^ l = a ^ l / (1 - a) + a ^ l + a ^ l / (1 - a) := by ring
  rw [h7]
  linarith

end Chaining

/-! ### Tightness -/

section Tight

variable {V : Type*} [MetricSpace V] {K : Set V} {T : ℝ}

/-- Paths in `K` with a prescribed modulus of continuity. -/
def modSet (K : Set V) (T : ℝ) (J : ℕ) (B a : ℝ) : Set C(Icc 0 T, V) :=
  {ω | (∀ t, ω t ∈ K) ∧ ∀ l ≥ J, ∀ s t : Icc 0 T, |(s : ℝ) - t| ≤ T / 2 ^ l →
    dist (ω s) (ω t) ≤ B * a ^ l}

/-- Arzelà–Ascoli. -/
theorem isCompact_modSet (hK : IsCompact K) (hT : 0 < T) (J : ℕ) (B : ℝ) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) : IsCompact (modSet K T J B a) := by
  set P : (Icc 0 T → V) → Prop := fun f => (∀ t, f t ∈ K) ∧ ∀ l ≥ J, ∀ s t : Icc 0 T,
    |(s : ℝ) - t| ≤ T / 2 ^ l → dist (f s) (f t) ≤ B * a ^ l with hP
  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ s t : Icc 0 T, dist s t < δ → ∀ f, P f →
      dist (f s) (f t) < ε := by
    intro ε hε
    have h0 : Tendsto (fun l : ℕ => B * a ^ l) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul B
    obtain ⟨l, hl, hlJ⟩ := ((h0.eventually_lt_const hε).and (eventually_ge_atTop J)).exists
    exact ⟨T / 2 ^ l, by positivity, fun s t hst f hf => (hf.2 l hlJ s t hst.le).trans_lt hl⟩
  have hcont : ∀ f, P f → Continuous f := fun f hf => Metric.continuous_iff.2 fun t ε hε => by
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    exact ⟨δ, hδ, fun s hs => h s t hs f hf⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have himg : ContinuousMap.toFun '' modSet K T J B a = {f | P f} := by
      ext f
      constructor
      · rintro ⟨ω, hω, rfl⟩
        exact hω
      · exact fun hf => ⟨⟨f, hcont f hf⟩, hf, rfl⟩
    have hcl : IsClosed {f | P f} := by
      simp only [hP, ofPred_and, ofPred_forall]
      refine (isClosed_iInter fun t => hK.isClosed.preimage (continuous_apply t)).inter ?_
      refine isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_iInter fun s =>
        isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
      exact (continuous_apply s).dist (continuous_apply t)
    rw [himg]
    exact (isCompact_univ_pi fun _ => hK).of_isClosed_subset hcl fun f hf t _ => hf.1 t
  · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.2 ?_)
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hmod ε hε
    exact ⟨δ, hδ, fun s t hst ω => h s t hst _ ω.2⟩

/-- The point `T i / 2 ^ j` of `[0, T]`. -/
noncomputable def node (hT : 0 ≤ T) (j i : ℕ) : Icc 0 T := projIcc 0 T hT (T * ((i : ℝ) / 2 ^ j))

theorem abs_node_sub_le (hT : 0 ≤ T) (j i : ℕ) :
    |(node hT j i : ℝ) - node hT j (i + 1)| ≤ T / 2 ^ j := by
  refine (abs_projIcc_sub_projIcc hT).trans ?_
  rw [abs_sub_comm, ← mul_sub, ← sub_div]
  push_cast
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-- **Tightness from fourth moments of the increments.** -/
theorem isTightMeasureSet_of_moments (hK : IsCompact K) (hT : 0 < T) (C : ℝ)
    {S : Set (Measure C(Icc 0 T, V))}
    (hS : ∀ μ ∈ S, IsProbabilityMeasure μ ∧ (∀ᵐ ω ∂μ, ∀ t, ω t ∈ K) ∧
      ∀ s t : Icc 0 T, ∫ ω, dist (ω s) (ω t) ^ 4 ∂μ ≤ C * |(s : ℝ) - t| ^ 2) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set b : ℝ := 5000 / 6561 with hb
  have hb0 : 0 ≤ b := by norm_num [hb]
  have hb1 : b < 1 := by norm_num [hb]
  -- choose the level
  have hlim : Tendsto (fun J : ℕ => ENNReal.ofReal (max C 0 * T ^ 2 * b ^ J * (1 - b)⁻¹)) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul
      (max C 0 * T ^ 2)).mul_const (1 - b)⁻¹
  obtain ⟨J, hJ⟩ := (hlim.eventually_le_const hε).exists
  refine ⟨modSet K T J (1 + 2 / (1 - 9 / 10)) (9 / 10),
    isCompact_modSet hK hT J _ (by norm_num) (by norm_num), fun μ hμ => ?_⟩
  obtain ⟨hprob, hmem, hmom⟩ := hS μ hμ
  refine le_trans ?_ hJ
  -- one increment
  have hinc (j i : ℕ) : μ.real {ω | (9 / 10 : ℝ) ^ j < dist (ω (node hT.le j i))
      (ω (node hT.le j (i + 1)))} ≤ max C 0 * T ^ 2 * (b ^ j / 2 ^ j) := by
    set s := node hT.le j i
    set t := node hT.le j (i + 1)
    have hcont : Continuous fun ω : C(Icc 0 T, V) => dist (ω s) (ω t) ^ 4 :=
      ((ContinuousEvalConst.continuous_eval_const s).dist
        (ContinuousEvalConst.continuous_eval_const t)).pow 4
    have hint : Integrable (fun ω : C(Icc 0 T, V) => dist (ω s) (ω t) ^ 4) μ := by
      refine Integrable.of_bound hcont.measurable.aestronglyMeasurable (Metric.diam K ^ 4) ?_
      filter_upwards [hmem] with ω hω
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hK.isBounded (hω s) (hω t)) 4
    have hnn : 0 ≤ᵐ[μ] fun ω : C(Icc 0 T, V) => dist (ω s) (ω t) ^ 4 := .of_forall fun ω => by
      change (0 : ℝ) ≤ dist (ω s) (ω t) ^ 4
      positivity
    have h1 := mul_meas_ge_le_integral_of_nonneg hnn hint (((9 / 10 : ℝ) ^ j) ^ 4)
    have h2 : μ.real {ω | (9 / 10 : ℝ) ^ j < dist (ω s) (ω t)} ≤
        μ.real {ω | ((9 / 10 : ℝ) ^ j) ^ 4 ≤ dist (ω s) (ω t) ^ 4} := by
      refine measureReal_mono fun ω hω => ?_
      have h0 : (9 / 10 : ℝ) ^ j < dist (ω s) (ω t) := hω
      exact pow_le_pow_left₀ (by positivity) h0.le 4
    have h3 : C * |(s : ℝ) - t| ^ 2 ≤ max C 0 * (T / 2 ^ j) ^ 2 :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (abs_nonneg _) (abs_node_sub_le hT.le j i) 2)
        (by positivity) (le_max_right _ _)
    have hp : (0 : ℝ) < ((9 / 10 : ℝ) ^ j) ^ 4 := by positivity
    have h4 : ((9 / 10 : ℝ) ^ j) ^ 4 * μ.real {ω | (9 / 10 : ℝ) ^ j < dist (ω s) (ω t)} ≤
        max C 0 * (T / 2 ^ j) ^ 2 :=
      ((mul_le_mul_of_nonneg_left h2 hp.le).trans h1).trans ((hmom s t).trans h3)
    have h5 : max C 0 * (T / 2 ^ j) ^ 2 =
        ((9 / 10 : ℝ) ^ j) ^ 4 * (max C 0 * T ^ 2 * (b ^ j / 2 ^ j)) := by
      have e : (((9 / 10 : ℝ) ^ j) ^ 4) * (b ^ j / 2 ^ j) = (1 / 2 ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm j 4, pow_mul, ← div_pow, ← mul_pow, ← one_div_pow, ← pow_mul,
          mul_comm j 2, pow_mul]
        norm_num [hb]
      calc _ = max C 0 * T ^ 2 * (1 / 2 ^ j) ^ 2 := by ring
        _ = _ := by rw [← e]; ring
    rw [h5] at h4
    exact le_of_mul_le_mul_left h4 hp
  -- all increments of one level
  set bad : ℕ → Set C(Icc 0 T, V) := fun j => ⋃ i ∈ Finset.range (2 ^ j),
    {ω | (9 / 10 : ℝ) ^ j < dist (ω (node hT.le j i)) (ω (node hT.le j (i + 1)))} with hbad
  have hlevel (j : ℕ) : μ (bad j) ≤ ENNReal.ofReal (max C 0 * T ^ 2 * b ^ j) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (bad j))]
    refine ENNReal.ofReal_le_ofReal ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => hinc j i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have hsub : ∀ᵐ ω ∂μ, ω ∈ (modSet K T J (1 + 2 / (1 - 9 / 10)) (9 / 10))ᶜ →
      ω ∈ ⋃ i, bad (J + i) := by
    filter_upwards [hmem] with ω hω h
    by_contra hnot
    refine h ⟨hω, fun l hl s t hst => ?_⟩
    have hgood : ∀ j ≥ J, ∀ i : ℕ, i < 2 ^ j →
        dist (ω (node hT.le j i)) (ω (node hT.le j (i + 1))) ≤ (9 / 10 : ℝ) ^ j := by
      intro j hj i hi
      by_contra hlt
      refine hnot (mem_iUnion.2 ⟨j - J, ?_⟩)
      rw [Nat.add_sub_cancel' hj]
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) (not_le.1 hlt)
    have hg : Continuous fun u : ℝ => ω (projIcc 0 T hT.le (T * u)) :=
      ω.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id))
    have e (r : Icc 0 T) : projIcc 0 T hT.le (T * ((r : ℝ) / T)) = r := by
      rw [mul_div_cancel₀ _ hT.ne', projIcc_val]
    have hm (r : Icc 0 T) : (r : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg r.2.1 hT.le, (div_le_one hT).2 r.2.2⟩
    have := dist_le_of_dyadic hg (by norm_num) (by norm_num) hgood hl (hm s) (hm t) (by
      rw [← sub_div, abs_div, abs_of_pos hT, div_le_iff₀ hT]
      exact hst.trans (le_of_eq (by ring)))
    simpa only [e] using this
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum fun i => hlevel (J + i)).trans (le_of_eq ?_)
  have hgeo := (summable_geometric_of_lt_one hb0 hb1).mul_left (max C 0 * T ^ 2 * b ^ J)
  have hterm (i : ℕ) : max C 0 * T ^ 2 * b ^ (J + i) = max C 0 * T ^ 2 * b ^ J * b ^ i := by
    rw [pow_add, mul_assoc]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hgeo, tsum_mul_left,
    tsum_geometric_of_lt_one hb0 hb1]

end Tight

/-! ### Uniqueness of the law -/

section Unique

open Body

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {q : ℝ → V → V → ℝ} {T : ℝ} {hT : 0 ≤ T} {x : V}

/-- The observations `f t` at the increasing times `t ∈ l`, in the form used by `pathObs`. -/
def incr (f : ℝ → V → ℝ) : ℝ → List ℝ → List (ℝ × (V → ℝ))
  | _, [] => []
  | s, t :: l => (t - s, f t) :: incr f t l

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pathObs_incr (f : ℝ → V → ℝ) (ω : C(Icc 0 T, V)) (l : List ℝ) (s : ℝ) :
    pathObs hT ω s (incr f s l) = (l.map fun t => f t (ω (projIcc 0 T hT t))).prod := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih => simp only [incr, pathObs, add_sub_cancel, ih, List.map_cons, List.prod_cons]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] in
theorem sum_incr_le (f : ℝ → V → ℝ) (l : List ℝ) {s : ℝ} (hs : s ≤ T) (hl : ∀ t ∈ l, t ≤ T) :
    s + ((incr f s l).map Prod.fst).sum ≤ T := by
  induction l generalizing s with
  | nil => simpa [incr] using hs
  | cons t l ih =>
    have := ih (hl t List.mem_cons_self) fun r hr => hl r (List.mem_cons_of_mem _ hr)
    simp only [incr, List.map_cons, List.sum_cons]
    linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem pos_of_mem_incr {f : ℝ → V → ℝ} (hf : ∀ t, Continuous (f t)) (l : List ℝ) {s : ℝ}
    (hl : (s :: l).Pairwise (· < ·)) : ∀ a ∈ incr f s l, 0 < a.1 ∧ Continuous a.2 := by
  induction l generalizing s with
  | nil => simp [incr]
  | cons t l ih =>
    rw [List.pairwise_cons] at hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨sub_pos.2 (hl.1 t List.mem_cons_self), hf t⟩
    · exact ih hl.2 a ha

/-- The expectation of a product of observations at finitely many times is determined by the start
and the transition density. -/
theorem integral_prod_eval {Q : Measure C(Icc 0 T, V)} (h : IsReflectedLaw K q hT x Q)
    (I : Finset (Icc 0 T)) {f : ℝ → V → ℝ} (hf : ∀ t, Continuous (f t)) :
    ∫ ω, ∏ t ∈ I, f t (ω t) ∂Q = (∏ t ∈ I.filter (fun t : Icc 0 T => ¬ 0 < (t : ℝ)), f t x) *
      chainExp K q x (incr f 0 ((I.filter fun t : Icc 0 T => 0 < (t : ℝ)).image Subtype.val).sort) := by
  classical
  set L := ((I.filter fun t : Icc 0 T => 0 < (t : ℝ)).image Subtype.val).sort with hL
  have hLm : ∀ t ∈ L, 0 < t ∧ t ≤ T := by
    intro t ht
    rw [hL, Finset.mem_sort, Finset.mem_image] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact ⟨(Finset.mem_filter.1 hr).2, r.2.2⟩
  have hsorted : (0 :: L).Pairwise (· < ·) :=
    List.pairwise_cons.2 ⟨fun t ht => (hLm t ht).1, (Finset.sortedLT_sort _).pairwise⟩
  have hfdd := h.fdd (incr f 0 L) (pos_of_mem_incr hf L hsorted) (by
    simpa using sum_incr_le (s := 0) f L hT fun t ht => (hLm t ht).2)
  rw [← hfdd, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.start] with ω hω
  rw [pathObs_incr, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Finset.prod_image Subtype.val_injective.injOn, mul_comm,
    ← Finset.prod_filter_mul_prod_filter_not I fun t : Icc 0 T => 0 < (t : ℝ)]
  congr 1
  · exact Finset.prod_congr rfl fun t _ => by rw [projIcc_val]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have h0 : t = ⟨0, left_mem_Icc.2 hT⟩ :=
      Subtype.ext (le_antisymm (not_lt.1 (Finset.mem_filter.1 ht).2) t.2.1)
    rw [h0, hω]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem ext_pi {ι : Type*} [Fintype ι] [SecondCountableTopology V] {μ ν : Measure (ι → V)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ι → BoundedContinuousFunction V ℝ,
      ∫ y, ∏ i, f i (y i) ∂μ = ∫ y, ∏ i, f i (y i) ∂ν) : μ = ν := by
  have hm : Measurable fun y : ι → V => (y, ()) := measurable_id.prodMk measurable_const
  have key : μ.map (fun y => (y, ())) = ν.map fun y => (y, ()) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g => ?_
    have hc : Continuous fun p : (ι → V) × Unit => (∏ i, f i (p.1 i)) * g p.2 := by fun_prop
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable,
      integral_map hm.aemeasurable hc.aestronglyMeasurable]
    change ∫ y, (∏ i, f i (y i)) * g () ∂μ = ∫ y, (∏ i, f i (y i)) * g () ∂ν
    rw [integral_mul_const, integral_mul_const, h f]
  have := congrArg (Measure.map Prod.fst) key
  rwa [Measure.map_map measurable_fst hm, Measure.map_map measurable_fst hm,
    show Prod.fst ∘ (fun y : ι → V => (y, ())) = id from rfl, Measure.map_id, Measure.map_id] at this

/-- **Uniqueness.** The values at finitely many times determine a law on continuous paths. -/
theorem IsReflectedLaw.eq {Q Q' : Measure C(Icc 0 T, V)} (h : IsReflectedLaw K q hT x Q)
    (h' : IsReflectedLaw K q hT x Q') : Q = Q' := by
  classical
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  set ev : C(Icc 0 T, V) → Icc 0 T → V := fun ω t => ω t with hev
  have hm1 (t : Icc 0 T) : Measurable fun ω : C(Icc 0 T, V) => ω t :=
    (ContinuousEvalConst.continuous_eval_const t).measurable
  have hm : Measurable ev := measurable_pi_iff.2 hm1
  have hfin (I : Finset (Icc 0 T)) :
      Q.map (fun ω => I.restrict (ev ω)) = Q'.map fun ω => I.restrict (ev ω) := by
    have hr : Measurable fun ω => I.restrict (ev ω) := (Finset.measurable_restrict I).comp hm
    refine ext_pi fun f => ?_
    set g : ℝ → V → ℝ := fun t =>
      if ht : ∃ r ∈ I, (r : ℝ) = t then f ⟨ht.choose, ht.choose_spec.1⟩ else fun _ => 0 with hg
    have hgc (t : ℝ) : Continuous (g t) := by
      rw [hg]
      dsimp only
      split_ifs
      · exact (f _).continuous
      · exact continuous_const
    have hgf (r : I) : g r = f r := by
      have ht : ∃ r' ∈ I, (r' : ℝ) = r := ⟨r, r.2, rfl⟩
      rw [hg]
      dsimp only
      rw [dite_eq_left ht]
      congr
      exact Subtype.ext ht.choose_spec.2
    have hprod (ω : C(Icc 0 T, V)) : ∏ i, f i (I.restrict (ev ω) i) = ∏ t ∈ I, g t (ω t) := by
      refine Eq.trans ?_ (Finset.prod_coe_sort I fun t => g t (ω t))
      exact Finset.prod_congr rfl fun r _ => (congrFun (hgf r) (ω r)).symm
    have hc : Continuous fun y : I → V => ∏ i, f i (y i) := by fun_prop
    rw [integral_map hr.aemeasurable hc.aestronglyMeasurable,
      integral_map hr.aemeasurable hc.aestronglyMeasurable]
    simp_rw [hprod]
    rw [integral_prod_eval h I hgc, integral_prod_eval h' I hgc]
  have hmap : Q.map ev = Q'.map ev := by
    have h1 := ProbabilityTheory.isProjectiveLimit_map (P := Q)
      (X := fun (t : Icc 0 T) (ω : C(Icc 0 T, V)) => ω t) hm.aemeasurable
    have h2 := ProbabilityTheory.isProjectiveLimit_map (P := Q')
      (X := fun (t : Icc 0 T) (ω : C(Icc 0 T, V)) => ω t) hm.aemeasurable
    have h3 : (fun I : Finset (Icc 0 T) => Q.map fun ω => I.restrict (ev ω)) =
        fun I => Q'.map fun ω => I.restrict (ev ω) := funext hfin
    have (I : Finset (Icc 0 T)) : IsFiniteMeasure (Q.map fun ω => I.restrict (ev ω)) :=
      inferInstance
    refine IsProjectiveLimit.unique (P := fun I => Q.map fun ω => I.restrict (ev ω)) h1 ?_
    rw [h3]
    exact h2
  have hcomap : (inferInstance : MeasurableSpace C(Icc 0 T, V)) =
      MeasurableSpace.comap ev MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    exact ContinuousMap.measurableSpace_eq_iSup_comap_eval
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap ev MeasurableSpace.pi] s := hcomap ▸ hs
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [← Measure.map_apply hm ht, ← Measure.map_apply hm ht, hmap]

end Unique

end ReflectedFiber.Paths
