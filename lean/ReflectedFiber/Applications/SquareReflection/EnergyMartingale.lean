/- Doob's bound, the one-time second moment and the martingale property of the compensated
squared distance `radialNoise`. -/
module
public import ReflectedFiber.Applications.SquareReflection.Energy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open ReflectedFiber.SquareBridge Filter MeasureTheory ProbabilityTheory Set Reflection
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

variable {k : ℕ}

/-- Maximum of `|N|` over the dyadic points of level `m` in `[0, T]`. -/
@[expose] def dyadicMax {Ω : Type*} (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  runMax (fun j => N (j * mesh T m) ω) (2 ^ m)

theorem grid_end (T : ℝ≥0) (m : ℕ) : ((2 ^ m : ℕ) : ℝ≥0) * mesh T m = T := by
  unfold mesh
  push_cast
  field_simp

theorem grid_le_end {T : ℝ≥0} {m j : ℕ} (hj : j ≤ 2 ^ m) : (j : ℝ≥0) * mesh T m ≤ T := by
  calc
    _ ≤ ((2 ^ m : ℕ) : ℝ≥0) * mesh T m := by gcongr
    _ = T := grid_end T m

/-- Every time in `[0, T]` is a limit from above of dyadic points of `[0, T]`. -/
theorem exists_grid_approx {T s : ℝ≥0} (hs : s ≤ T) :
    ∃ j : ℕ → ℕ, (∀ m, j m ≤ 2 ^ m) ∧ (∀ m, s ≤ j m * mesh T m) ∧
      Tendsto (fun m => (j m : ℝ≥0) * mesh T m) atTop (𝓝 s) := by
  rcases eq_or_ne T 0 with rfl | hT
  · have : s = 0 := le_antisymm hs bot_le
    subst this
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ => by simp, by simp⟩
  have hpos (m : ℕ) : 0 < mesh T m := div_pos (pos_iff_ne_zero.mpr hT) (by positivity)
  have hle (m : ℕ) : s ≤ (⌈s / mesh T m⌉₊ : ℝ≥0) * mesh T m := by
    rw [← div_le_iff₀ (hpos m)]
    exact Nat.le_ceil _
  refine ⟨fun m => ⌈s / mesh T m⌉₊, fun m => ?_, hle, ?_⟩
  · refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ (hpos m), grid_end]
    exact hs
  · have hup (m : ℕ) : (⌈s / mesh T m⌉₊ : ℝ≥0) * mesh T m ≤ s + mesh T m := by
      have h1 := (Nat.ceil_lt_add_one (a := s / mesh T m) bot_le).le
      calc
        _ ≤ (s / mesh T m + 1) * mesh T m := by gcongr
        _ = _ := by rw [add_mul, div_mul_cancel₀ _ (hpos m).ne', one_mul]
    have h2 : Tendsto (fun m => s + mesh T m) atTop (𝓝 s) := by
      simpa using (mesh_tendsto T).const_add s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hle hup

section Path
variable {Ω : Type*} {N : ℝ≥0 → Ω → ℝ} {ω : Ω}

theorem energySup_isLUB (hN : Continuous (N · ω)) (T : ℝ≥0) :
    (∀ t ≤ T, |N t ω| ≤ energySup N T ω) ∧ ∃ t ≤ T, |N t ω| = energySup N T ω := by
  have hc : IsCompact ((fun t => |N t ω|) '' Icc 0 T) :=
    isCompact_Icc.image (continuous_abs.comp hN)
  have hne : ((fun t => |N t ω|) '' Icc 0 T).Nonempty := ⟨_, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  constructor
  · exact fun t ht => le_csSup hc.bddAbove ⟨t, ⟨bot_le, ht⟩, rfl⟩
  · obtain ⟨t, ht, he⟩ := hc.sSup_mem hne
    exact ⟨t, ht.2, he⟩

private theorem runMax_le {s : ℕ → ℝ} {C : ℝ} {n : ℕ} (h : ∀ i ≤ n, |s i| ≤ C) :
    runMax s n ≤ C := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact max_le (ih fun i hi => h i (hi.trans n.le_succ)) (h _ le_rfl)

theorem dyadicMax_tendsto (hN : Continuous (N · ω)) (T : ℝ≥0) :
    Tendsto (fun m => dyadicMax N T m ω) atTop (𝓝 (energySup N T ω)) := by
  obtain ⟨hle, t, ht, he⟩ := energySup_isLUB hN T
  obtain ⟨j, hj, -, hlim⟩ := exists_grid_approx ht
  have h1 : Tendsto (fun m => |N (j m * mesh T m) ω|) atTop (𝓝 (energySup N T ω)) := by
    rw [← he]
    exact ((hN.tendsto t).comp hlim).abs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun m => abs_le_runMax (fun j => N (j * mesh T m) ω) (hj m))
    (fun m => runMax_le fun i hi => hle _ (grid_le_end hi))

end Path

/-- Fatou's lemma for squares. -/
theorem sq_integral_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ} (hX : ∀ n, MemLp (X n) 2 μ)
    (hY : AEStronglyMeasurable Y μ) (hC : ∀ n, ∫ ω, X n ω ^ 2 ∂μ ≤ C)
    (h : ∀ᵐ ω ∂μ, Tendsto (X · ω) atTop (𝓝 (Y ω))) :
    MemLp Y 2 μ ∧ ∫ ω, Y ω ^ 2 ∂μ ≤ C := by
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (hC 0)
  have hl : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (X n ω ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae (h.mono fun ω hω => ?_)
        exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (X n ω ^ 2) ∂μ) atTop :=
        lintegral_liminf_le' fun n =>
          ((hX n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨n, hn⟩ := hb.exists
        refine hn.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hX n).integrable_sq
          (ae_of_all _ fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hC n)
  have hi : Integrable (fun ω => Y ω ^ 2) μ := by
    refine ⟨hY.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hY).mpr hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hY.pow 2)]
  exact ENNReal.toReal_le_of_le_ofReal hC0 hl

namespace ReflectedRealization

variable {a : ℝ} {P : HeatKernel k} {μ : Measure (Driver k)} {z : E k} {Z L : Driver k → ℝ → E k}
  (h : ReflectedRealization a P μ z Z L) {c : E k} {R : ℝ}
include h

/-- Left-point integrand on a grid. -/
theorem integrand_adapted (c : E k) (δ : ℝ≥0) (i : ℕ) :
    StronglyMeasurable[driverFiltration k (i * δ)] fun w => Z w ((i * δ : ℝ≥0) : ℝ) - c :=
  (h.adapted_pair _).1.sub stronglyMeasurable_const

theorem approx_orthIncr (c : E k) (hR : ∀ w t, ‖Z w t - c‖ ≤ R) (δ : ℝ≥0) :
    OrthIncr (gridFiltration k δ) (noiseSum δ fun i w => Z w ((i * δ : ℝ≥0) : ℝ) - c) μ :=
  h.noise.noiseSum_orthIncr (h.integrand_adapted c δ) fun _ _ => hR _ _

theorem approx_sq_le (c : E k) (hR : ∀ w t, ‖Z w t - c‖ ≤ R) (δ : ℝ≥0) (n : ℕ) :
    ∫ w, noiseSum δ (fun i w => Z w ((i * δ : ℝ≥0) : ℝ) - c) n w ^ 2 ∂μ ≤ 2 * R ^ 2 * (n * δ) :=
  h.noise.noiseSum_sq_le (h.integrand_adapted c δ) (fun _ _ => hR _ _) n

theorem radialNoise_aesm (c : E k) (t : ℝ≥0) :
    AEStronglyMeasurable (radialNoise Z L c t) μ :=
  ((h.radialNoise_adapted c t).mono ((driverFiltration k).le t)).aestronglyMeasurable

/-- The second moment at one time: `E M_t² ≤ 8 R² t` when `R` bounds the distance to `c`. -/
theorem radialNoise_sq (hk : 0 < k) (hc : c ∈ Body k a) (hR : ∀ w t, ‖Z w t - c‖ ≤ R) (t : ℝ≥0) :
    MemLp (radialNoise Z L c t) 2 μ ∧ ∫ w, radialNoise Z L c t w ^ 2 ∂μ ≤ 8 * R ^ 2 * t := by
  have hlim := h.noiseSum_tendsto hk hc t 0 1
  have e1 : ((1 : ℕ) : ℝ≥0) * mesh t 0 = t := by simp [mesh]
  rw [e1] at hlim
  refine sq_integral_le_of_tendsto (fun m => ((h.approx_orthIncr c hR _).memLp _).const_mul 2)
    (h.radialNoise_aesm c t) (fun m => ?_) hlim
  have hb := h.approx_sq_le c hR (mesh t (0 + m)) (1 * 2 ^ m)
  have e2 : ((1 * 2 ^ m : ℕ) : ℝ) * ((mesh t (0 + m) : ℝ≥0) : ℝ) = t := by
    have := grid_end t m
    rw [zero_add, one_mul]
    exact_mod_cast this
  rw [e2] at hb
  simp only [mul_pow, integral_const_mul]
  linarith

theorem dyadicMax_sq (hk : 0 < k) (hc : c ∈ Body k a) (hR : ∀ w t, ‖Z w t - c‖ ≤ R) (T : ℝ≥0)
    (m₀ : ℕ) :
    MemLp (dyadicMax (radialNoise Z L c) T m₀) 2 μ ∧
      ∫ w, dyadicMax (radialNoise Z L c) T m₀ w ^ 2 ∂μ ≤ 32 * R ^ 2 * T := by
  let S (m : ℕ) := noiseSum (k := k) (mesh T (m₀ + m))
    fun i w => Z w ((i * mesh T (m₀ + m) : ℝ≥0) : ℝ) - c
  let X (m : ℕ) (w : Driver k) : ℝ := runMax (fun j => 2 * S m (j * 2 ^ m) w) (2 ^ m₀)
  have hO (m : ℕ) : OrthIncr (gridFiltration k (mesh T (m₀ + m))) (S m) μ := h.approx_orthIncr c hR _
  have hmem (f : ℕ → Driver k → ℝ) (hf : ∀ j, MemLp (f j) 2 μ) (n : ℕ) :
      MemLp (fun w => runMax (f · w) n) 2 μ := by
    induction n with
    | zero => exact (hf 0).norm
    | succ n ih => exact ih.sup (hf (n + 1)).norm
  have hX (m : ℕ) : MemLp (X m) 2 μ := hmem _ (fun j => ((hO m).memLp _).const_mul 2) _
  have hXle (m : ℕ) (w : Driver k) : X m w ^ 2 ≤ 4 * runMax (S m · w) (2 ^ (m₀ + m)) ^ 2 := by
    have h1 : X m w ≤ 2 * runMax (S m · w) (2 ^ (m₀ + m)) := by
      refine runMax_le fun j hj => ?_
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left (abs_le_runMax (S m · w) ?_) zero_le_two
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hj
    refine (pow_le_pow_left₀ (runMax_nonneg _ _) h1 2).trans_eq (by ring)
  have hXb (m : ℕ) : ∫ w, X m w ^ 2 ∂μ ≤ 32 * R ^ 2 * T := by
    have hd := (hO m).integral_runMax_sq_le (2 ^ (m₀ + m))
    have hb := h.approx_sq_le c hR (mesh T (m₀ + m)) (2 ^ (m₀ + m))
    have e2 : ((2 ^ (m₀ + m) : ℕ) : ℝ) * ((mesh T (m₀ + m) : ℝ≥0) : ℝ) = T := by
      exact_mod_cast grid_end T (m₀ + m)
    rw [e2] at hb
    have h1 := integral_mono (hX m).integrable_sq
      (((hO m).runMax_memLp (2 ^ (m₀ + m))).integrable_sq.const_mul 4) (hXle m)
    rw [integral_const_mul] at h1
    change ∫ w, S m _ w ^ 2 ∂μ ≤ _ at hb
    linarith
  have hlim : ∀ᵐ w ∂μ, Tendsto (X · w) atTop (𝓝 (dyadicMax (radialNoise Z L c) T m₀ w)) := by
    filter_upwards [ae_all_iff.mpr fun j => h.noiseSum_tendsto hk hc T m₀ j] with w hw
    have hr (n : ℕ) : Tendsto (fun m => runMax (fun j => 2 * S m (j * 2 ^ m) w) n) atTop
        (𝓝 (runMax (fun j => radialNoise Z L c (j * mesh T m₀) w) n)) := by
      induction n with
      | zero => exact (hw 0).abs
      | succ n ih => exact ih.max (hw (n + 1)).abs
    exact hr _
  have hms : AEStronglyMeasurable (dyadicMax (radialNoise Z L c) T m₀) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hX m).aestronglyMeasurable) hlim
  exact sq_integral_le_of_tendsto hX hms hXb hlim

/-- Doob's bound for the supremum over `[0, T]`. -/
theorem radialNoise_sup (hk : 0 < k) (hc : c ∈ Body k a) (hR : ∀ w t, ‖Z w t - c‖ ≤ R)
    (T : ℝ≥0) :
    MemLp (energySup (radialNoise Z L c) T) 2 μ ∧
      ∫ w, energySup (radialNoise Z L c) T w ^ 2 ∂μ ≤ 32 * R ^ 2 * T := by
  have hlim : ∀ᵐ w ∂μ, Tendsto (fun m => dyadicMax (radialNoise Z L c) T m w) atTop
      (𝓝 (energySup (radialNoise Z L c) T w)) :=
    ae_of_all _ fun w => dyadicMax_tendsto (h.radialNoise_continuous c w) T
  exact sq_integral_le_of_tendsto (fun m => (h.dyadicMax_sq hk hc hR T m).1)
    (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (h.dyadicMax_sq hk hc hR T m).1.aestronglyMeasurable) hlim)
    (fun m => (h.dyadicMax_sq hk hc hR T m).2) hlim

/-- Orthogonality to the past at dyadic times. -/
private theorem dyadic_orth (hk : 0 < k) (hc : c ∈ Body k a) (hR : ∀ w t, ‖Z w t - c‖ ≤ R)
    (t : ℝ≥0) {m₀ j : ℕ} (hj : j ≤ 2 ^ m₀) {B : Set (Driver k)}
    (hB : MeasurableSet[driverFiltration k (j * mesh t m₀)] B) :
    ∫ w in B, radialNoise Z L c t w ∂μ = ∫ w in B, radialNoise Z L c (j * mesh t m₀) w ∂μ := by
  have := h.noise.isProbabilityMeasure
  have hB' : MeasurableSet B := (driverFiltration k).le _ _ hB
  let S (m : ℕ) := noiseSum (k := k) (mesh t (m₀ + m))
    fun i w => Z w ((i * mesh t (m₀ + m) : ℝ≥0) : ℝ) - c
  have hO (m : ℕ) : OrthIncr (gridFiltration k (mesh t (m₀ + m))) (S m) μ := h.approx_orthIncr c hR _
  let φ : Driver k → ℝ := B.indicator fun _ => 1
  have hφle (w : Driver k) (x : ℝ) : (φ w * x) ^ 2 ≤ x ^ 2 := by
    by_cases hw : w ∈ B <;> simp [φ, hw, sq_nonneg]
  have hφmem {f : Driver k → ℝ} (hf : MemLp f 2 μ) : MemLp (fun w => φ w * f w) 2 μ := by
    refine MemLp.ae_eq (ae_of_all _ fun w => ?_) (hf.indicator hB'.nullMeasurableSet)
    by_cases hw : w ∈ B <;> simp [φ, hw]
  have hφint (f : Driver k → ℝ) : ∫ w, φ w * f w ∂μ = ∫ w in B, f w ∂μ := by
    rw [← integral_indicator hB']
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ B <;> simp [φ, hw]
  have hgrid (m : ℕ) : ((j * 2 ^ m : ℕ) : ℝ≥0) * mesh t (m₀ + m) = j * mesh t m₀ := by
    unfold mesh
    rw [pow_add]
    push_cast
    field_simp
  have hend := (h.radialNoise_sq hk hc hR t).1
  have hj2 := (h.radialNoise_sq hk hc hR (j * mesh t m₀)).1
  let X (m : ℕ) (w : Driver k) : ℝ := φ w * (2 * (S m (2 ^ m₀ * 2 ^ m) w - S m (j * 2 ^ m) w))
  let Y (w : Driver k) : ℝ := φ w * (radialNoise Z L c t w - radialNoise Z L c (j * mesh t m₀) w)
  have hX0 (m : ℕ) : ∫ w, X m w ∂μ = 0 := by
    have hφm : StronglyMeasurable[gridFiltration k (mesh t (m₀ + m)) (j * 2 ^ m)] φ := by
      rw [gridFiltration_apply, hgrid]
      exact stronglyMeasurable_const.indicator hB
    have hz := (hO m).orth_of_le (Nat.mul_le_mul_right (2 ^ m) hj) hφm
      ((memLp_const (1 : ℝ)).indicator hB'.nullMeasurableSet)
    have e : X m = fun w => 2 * (φ w * (S m (2 ^ m₀ * 2 ^ m) w - S m (j * 2 ^ m) w)) := by
      funext w; simp only [X]; ring
    rw [e, integral_const_mul, hz, mul_zero]
  have hXm (m : ℕ) : MemLp (X m) 2 μ :=
    hφmem ((((hO m).memLp _).sub ((hO m).memLp _)).const_mul 2)
  have hYm : MemLp Y 2 μ := hφmem (hend.sub hj2)
  have hXb (m : ℕ) : ∫ w, X m w ^ 2 ∂μ ≤ 32 * R ^ 2 * t := by
    have b (n : ℕ) (hn : n ≤ 2 ^ (m₀ + m)) : ∫ w, S m n w ^ 2 ∂μ ≤ 2 * R ^ 2 * t := by
      refine (h.approx_sq_le c hR _ n).trans ?_
      have h1 : (n : ℝ) * ((mesh t (m₀ + m) : ℝ≥0) : ℝ) ≤ t := by exact_mod_cast grid_le_end hn
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have b1 := b (2 ^ m₀ * 2 ^ m) (by rw [pow_add])
    have b2 := b (j * 2 ^ m) (by rw [pow_add]; exact Nat.mul_le_mul_right _ hj)
    have i1 := ((hO m).memLp (2 ^ m₀ * 2 ^ m)).integrable_sq
    have i2 := ((hO m).memLp (j * 2 ^ m)).integrable_sq
    calc
      _ ≤ ∫ w, (8 * S m (2 ^ m₀ * 2 ^ m) w ^ 2 + 8 * S m (j * 2 ^ m) w ^ 2) ∂μ := by
        refine integral_mono (hXm m).integrable_sq ((i1.const_mul 8).add (i2.const_mul 8))
          fun w => (hφle w _).trans ?_
        nlinarith [sq_nonneg (S m (2 ^ m₀ * 2 ^ m) w + S m (j * 2 ^ m) w)]
      _ ≤ _ := by
        rw [integral_add (i1.const_mul 8) (i2.const_mul 8), integral_const_mul, integral_const_mul]
        linarith
  have hlim : ∀ᵐ w ∂μ, Tendsto (X · w) atTop (𝓝 (Y w)) := by
    filter_upwards [h.noiseSum_tendsto hk hc t m₀ (2 ^ m₀), h.noiseSum_tendsto hk hc t m₀ j]
      with w h1 h2
    rw [grid_end] at h1
    refine ((h1.sub h2).const_mul (φ w)).congr fun m => ?_
    simp only [X, S]
    ring
  have hYb := (sq_integral_le_of_tendsto hXm hYm.aestronglyMeasurable hXb hlim).2
  have hfin := integral_tendsto_of_sq_bdd hXm hYm hXb hYb hlim
  simp only [hX0] at hfin
  have hY0 : ∫ w, Y w ∂μ = 0 := tendsto_nhds_unique hfin tendsto_const_nhds |>.symm ▸ rfl
  simp only [Y] at hY0
  rw [hφint, integral_sub (hend.integrable one_le_two).integrableOn
    (hj2.integrable one_le_two).integrableOn] at hY0
  linarith

/-- The compensated squared distance is a martingale for the driver filtration. -/
theorem radialNoise_martingale (hk : 0 < k) (hc : c ∈ Body k a) (hR : ∀ w t, ‖Z w t - c‖ ≤ R) :
    Martingale (radialNoise Z L c) (driverFiltration k) μ := by
  have := h.noise.isProbabilityMeasure
  have hi (t : ℝ≥0) : Integrable (radialNoise Z L c t) μ :=
    (h.radialNoise_sq hk hc hR t).1.integrable one_le_two
  refine ⟨h.radialNoise_adapted c, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((driverFiltration k).le s) (hi t)
    (fun B _ _ => (hi s).integrableOn) (fun B hB _ => ?_)
    (h.radialNoise_adapted c s).aestronglyMeasurable).symm
  obtain ⟨j, hj, hsj, hlim⟩ := exists_grid_approx hst
  have heq (m : ℕ) := h.dyadic_orth hk hc hR t (hj m) ((driverFiltration k).mono (hsj m) _ hB)
  have hsup := (h.radialNoise_sup hk hc hR t).1.integrable one_le_two
  have hT : Tendsto (fun m => ∫ w in B, radialNoise Z L c (j m * mesh t m) w ∂μ) atTop
      (𝓝 (∫ w in B, radialNoise Z L c s w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (energySup (radialNoise Z L c) t)
      (fun m => (h.radialNoise_aesm c _).restrict) hsup.integrableOn
      (fun m => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · exact (energySup_isLUB (h.radialNoise_continuous c w) t).1 _ (grid_le_end (hj m))
    · exact ((h.radialNoise_continuous c w).tendsto s).comp hlim
  simp only [← heq] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

end ReflectedRealization

end ReflectedFiber.SquareReflection
