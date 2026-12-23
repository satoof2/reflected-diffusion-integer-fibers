/- The exponential maximal inequality for a centred Gaussian process with stationary
independent increments. This discharges `GaussianMaximalInput` from Noise.lean. -/
module
public import ReflectedFiber.Applications.SquareReflection.Noise
import Mathlib.Algebra.Order.Nonneg.Floor
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

public section
noncomputable section

namespace ReflectedFiber.SquareReflection

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Ville's inequality for the exponential of a random walk whose independent steps have
exponential mean one. -/
theorem expWalk_maximal [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (ξ i))
    (hi : iIndepFun ξ P) (hint : ∀ i, Integrable (fun ω => Real.exp (ξ i ω)) P)
    (hone : ∀ i, ∫ ω, Real.exp (ξ i ω) ∂P = 1) (n : ℕ) (c : ℝ) :
    P {ω | ∃ j ≤ n, c ≤ ∑ i ∈ Finset.range j, ξ i ω} ≤ ENNReal.ofReal (Real.exp (-c)) := by
  -- index the filtration so that time `n` sees `ξ 0, …, ξ (n - 1)`
  let ζ : ℕ → Ω → ℝ := fun n => Nat.casesOn n 0 ξ
  have hζ : ∀ i, StronglyMeasurable (ζ i) := by
    rintro (_ | i)
    · exact stronglyMeasurable_const
    · exact (hm i).stronglyMeasurable
  let 𝓕 := Filtration.natural ζ hζ
  let M : ℕ → Ω → ℝ := fun n ω => Real.exp (∑ i ∈ Finset.range n, ξ i ω)
  have hsum : ∀ n, StronglyMeasurable[𝓕 n] (fun ω => ∑ i ∈ Finset.range n, ξ i ω) := by
    intro n
    refine Finset.stronglyMeasurable_fun_sum _ fun i hin => ?_
    exact (Filtration.stronglyAdapted_natural hζ (i + 1)).mono
      (𝓕.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hin)))
  have hM : StronglyAdapted 𝓕 M := fun n => Real.continuous_exp.comp_stronglyMeasurable (hsum n)
  have hsucc : ∀ n, M (n + 1) = M n * fun ω => Real.exp (ξ n ω) := by
    intro n
    funext ω
    simp only [M, Pi.mul_apply, Finset.sum_range_succ, Real.exp_add]
  have hind : ∀ n, Indep (MeasurableSpace.comap (ξ n) inferInstance) (𝓕 n) P := by
    intro n
    have h1 : Indep (⨆ k ∈ ({n} : Set ℕ), MeasurableSpace.comap (ξ k) inferInstance)
        (⨆ k ∈ {k | k < n}, MeasurableSpace.comap (ξ k) inferInstance) P :=
      indep_iSup_of_disjoint (fun k => (hm k).comap_le) hi (by simp)
    rw [iSup_singleton] at h1
    refine indep_of_indep_of_le_right h1 ?_
    refine iSup₂_le fun j hj => ?_
    rcases j with _ | j
    · exact (measurable_const (a := (0 : ℝ))).comap_le
    · exact le_iSup₂_of_le j (Nat.lt_of_succ_le hj) le_rfl
  have hMint : ∀ n, Integrable (M n) P := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      rw [hsucc]
      refine IndepFun.integrable_mul ?_ ih (hint n)
      have h1 : IndepFun (ξ n) (M n) P :=
        indep_of_indep_of_le_right (hind n) (hM n).measurable.comap_le
      exact (h1.comp Real.measurable_exp measurable_id).symm
  have hmart : Martingale M 𝓕 P := by
    refine martingale_nat hM hMint fun n => ?_
    have h1 : P[M (n + 1) | 𝓕 n] =ᵐ[P] M n * P[fun ω => Real.exp (ξ n ω) | 𝓕 n] := by
      rw [hsucc]
      exact condExp_mul_of_stronglyMeasurable_left (hM n) (hsucc n ▸ hMint (n + 1)) (hint n)
    have h2 : P[fun ω => Real.exp (ξ n ω) | 𝓕 n] =ᵐ[P] fun _ => 1 := by
      have := condExp_indep_eq (hm n).comap_le (𝓕.le n)
        (Real.continuous_exp.comp_stronglyMeasurable (comap_measurable (ξ n)).stronglyMeasurable)
        (hind n)
      simpa [Function.comp_def, hone] using this
    filter_upwards [h1, h2] with ω a b
    simp [a, b]
  have hint1 : ∀ n, ∫ ω, M n ω ∂P = 1 := by
    intro n
    have := hmart.setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    simpa [M] using this.symm
  let e : ℝ≥0 := ⟨Real.exp c, (Real.exp_pos c).le⟩
  have hmax := maximal_ineq (ε := e) hmart.submartingale
    (fun n ω => (Real.exp_pos _).le) n
  have hset : {ω | ∃ j ≤ n, c ≤ ∑ i ∈ Finset.range j, ξ i ω} =
      {ω | Real.exp c ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k => M k ω} := by
    ext ω
    simp [M, Finset.le_sup'_iff]
  rw [hset]
  have hle : ENNReal.ofReal (Real.exp c) * P {ω | Real.exp c ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one fun k => M k ω} ≤ 1 := by
    have h3 : ENNReal.ofReal (Real.exp c) = (e : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal _
    rw [h3]
    refine hmax.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (setIntegral_le_integral (hMint n) (ae_of_all _ fun ω => (Real.exp_pos _).le)).trans
      (hint1 n).le
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos c), ← one_div,
    ENNReal.le_div_iff_mul_le (by simp [Real.exp_pos]) (by simp), mul_comm]
  exact hle

theorem gaussianMaximalInput (P : Measure Ω) : GaussianMaximalInput P := by
  intro X r hr hG hzero hcov hcont u θ hθ z
  have := hG.isProbabilityMeasure
  -- the walk along the grid of mesh `δ`
  have grid (δ : ℝ≥0) (n : ℕ) :
      P {ω | ∃ j ≤ n, z + θ * r * ((j * δ : ℝ≥0) : ℝ) ≤ X (u + j * δ) ω - X u ω} ≤
        ENNReal.ofReal (Real.exp (-θ * z)) := by
    let D : ℕ → Ω → ℝ := fun i ω => X (u + (i + 1 : ℕ) * δ) ω - X (u + i * δ) ω
    have hmono : Monotone fun i : ℕ => u + (i : ℝ≥0) * δ := fun a b h => by
      have : (a : ℝ≥0) ≤ b := by exact_mod_cast h
      dsimp only
      gcongr
    have hDl (i : ℕ) : HasGaussianLaw (D i) P := hG.hasGaussianLaw_fun_sub
    have hL2 (t : ℝ≥0) : MemLp (X t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
    have hDi : iIndepFun D P := by
      have hinc : HasIndepIncrements X P := by
        refine fun n t ht => hG.hasGaussianLaw_increments.iIndepFun_of_covariance_eq_zero
          fun i j hij => ?_
        rw [covariance_fun_sub_fun_sub (hL2 _) (hL2 _) (hL2 _) (hL2 _)]
        simp only [hcov]
        wlog h : i < j generalizing i j
        · have := this j i hij.symm (by grind)
          simp only [min_comm] at this ⊢
          linarith
        have h1 : i.succ ≤ j.succ := Fin.strictMono_succ h |>.le
        have h2 : i.castSucc ≤ j.succ := Fin.le_of_lt h1
        have h3 : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr h1
        rw [min_eq_left (ht h1), min_eq_left (ht h), min_eq_left (ht h2), min_eq_left (ht h3)]
        ring
      exact hinc.nat hmono
    have hD0 (i : ℕ) : ∫ ω, D i ω ∂P = 0 := by
      rw [integral_sub (hL2 _ |>.integrable one_le_two) (hL2 _ |>.integrable one_le_two),
        hzero, hzero, sub_zero]
    have hDv (i : ℕ) : Var[D i; P] = 2 * r * δ := by
      have hle : u + (i : ℝ≥0) * δ ≤ u + (i + 1 : ℕ) * δ := hmono (Nat.le_succ i)
      change Var[fun ω => X (u + (i + 1 : ℕ) * δ) ω - X (u + i * δ) ω; P] = _
      rw [variance_fun_sub (hL2 _) (hL2 _), ← covariance_self (hL2 _).aemeasurable,
        ← covariance_self (hL2 _).aemeasurable]
      simp only [hcov, min_self, min_eq_right hle]
      push_cast
      ring
    have hDlaw (i : ℕ) : HasLaw (D i) (gaussianReal 0 (2 * r * δ).toNNReal) P :=
      ⟨(hDl i).aemeasurable, by rw [(hDl i).map_eq_gaussianReal, hD0, hDv]⟩
    let c := θ ^ 2 * r * δ
    -- measurable versions of the compensated steps
    let ξ : ℕ → Ω → ℝ := fun i ω => θ * (hDl i).aemeasurable.mk (D i) ω - c
    have hae : ∀ i, (fun ω => θ * D i ω - c) =ᵐ[P] ξ i := fun i => by
      filter_upwards [(hDl i).aemeasurable.ae_eq_mk] with ω h
      simp only [ξ, h]
    have hexp (i : ℕ) : Integrable (fun ω => Real.exp (θ * D i ω - c)) P ∧
        ∫ ω, Real.exp (θ * D i ω - c) ∂P = 1 := by
      have h1 : Integrable (fun ω => Real.exp (θ * D i ω)) P := by
        have := (integrable_exp_mul_gaussianReal (μ := 0) (v := (2 * r * δ).toNNReal) θ)
        rw [← (hDlaw i).map_eq] at this
        exact this.comp_aemeasurable (hDlaw i).aemeasurable
      have h2 := mgf_gaussianReal (hDlaw i) θ
      simp only [mgf, zero_mul, zero_add] at h2
      rw [Real.coe_toNNReal _ (by positivity)] at h2
      simp only [Real.exp_sub]
      refine ⟨h1.div_const _, ?_⟩
      rw [integral_div, h2, ← Real.exp_sub]
      simp only [c, Real.exp_eq_one_iff]
      ring
    have key := expWalk_maximal (P := P) (ξ := ξ)
      (fun i => ((hDl i).aemeasurable.measurable_mk.const_mul θ).sub_const c)
      ((hDi.comp (fun _ x => θ * x - c) (fun _ => by fun_prop)).congr hae)
      (fun i => (hexp i).1.congr ((hae i).fun_comp Real.exp))
      (fun i => (integral_congr_ae ((hae i).fun_comp Real.exp)).symm.trans (hexp i).2) n (θ * z)
    rw [neg_mul]
    refine (measure_mono_ae ?_).trans key
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    rintro ⟨j, hj, h⟩
    refine ⟨j, hj, ?_⟩
    have htel : ∑ i ∈ Finset.range j, ξ i ω = θ * (X (u + j * δ) ω - X u ω) - j * c := by
      simp only [← hω, Finset.sum_sub_distrib (f := fun i => θ * D i ω), ← Finset.mul_sum, D]
      rw [Finset.sum_range_sub (fun i : ℕ => X (u + i * δ) ω)]
      simp
    rw [htel]
    have := mul_le_mul_of_nonneg_left h hθ.le
    push_cast at this
    simp only [c]
    linarith
  -- refine the grid
  let S : ℕ → Set Ω := fun m => {ω | ∃ j ≤ m * 2 ^ m,
    z + θ * r * ((j * (1 / 2 ^ m) : ℝ≥0) : ℝ) ≤ X (u + j * (1 / 2 ^ m)) ω - X u ω}
  have hS (m : ℕ) : P (S m) ≤ ENNReal.ofReal (Real.exp (-θ * z)) := grid _ _
  have hSm : Monotone S := by
    refine monotone_nat_of_le_succ fun m ω => ?_
    rintro ⟨j, hj, h⟩
    refine ⟨2 * j, ?_, ?_⟩
    · rw [pow_succ]
      nlinarith [Nat.zero_le (2 ^ m)]
    · have he : ((2 * j : ℕ) : ℝ≥0) * (1 / 2 ^ (m + 1)) = j * (1 / 2 ^ m) := by
        rw [pow_succ]
        push_cast
        field_simp
      rw [he]
      exact h
  have hUnion : P (⋃ m, S m) ≤ ENNReal.ofReal (Real.exp (-θ * z)) := by
    rw [hSm.measure_iUnion]
    exact iSup_le hS
  refine (measure_mono_ae ?_).trans hUnion
  filter_upwards [hcont] with ω hω
  rintro ⟨v, hv⟩
  -- the dyadic points `⌊v 2^m⌋ / 2^m` converge to `v`
  let q : ℕ → ℝ≥0 := fun m => (⌊v * 2 ^ m⌋₊ : ℝ≥0) * (1 / 2 ^ m)
  have hq : Tendsto q atTop (𝓝 v) := by
    rw [← NNReal.tendsto_coe]
    have h3 : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have := (tendsto_nat_floor_mul_div_atTop v.coe_nonneg).comp h3
    refine this.congr fun m => ?_
    have hf : ⌊v * 2 ^ m⌋₊ = ⌊(v : ℝ) * 2 ^ m⌋₊ := (Nonneg.nat_floor_coe (v * 2 ^ m)).symm
    simp [q, hf, div_eq_mul_inv]
  have hev : ∀ᶠ m in atTop,
      z + θ * r * (q m : ℝ) < X (u + q m) ω - X u ω := by
    have h1 : Tendsto (fun m => z + θ * r * (q m : ℝ)) atTop (𝓝 (z + θ * r * (v : ℝ))) :=
      (((NNReal.continuous_coe.tendsto v).comp hq).const_mul _).const_add _
    have h2 : Tendsto (fun m => X (u + q m) ω - X u ω) atTop (𝓝 (X (u + v) ω - X u ω)) :=
      ((hω.tendsto (u + v)).comp (hq.const_add u)).sub_const _
    exact h1.eventually_lt h2 hv
  obtain ⟨m, hm, hvm⟩ := (hev.and (eventually_ge_atTop ⌈v⌉₊)).exists
  refine mem_iUnion.mpr ⟨m, ⌊v * 2 ^ m⌋₊, ?_, hm.le⟩
  have hvm' : v ≤ m := (Nat.le_ceil v).trans (by exact_mod_cast hvm)
  refine Nat.floor_le_of_le ?_
  push_cast
  gcongr

variable {k : ℕ} {A : ℝ≥0 → Ω → SquareBridge.E k}

/-- `RawBM.projected_window_le` with the maximal inequality supplied. -/
theorem RawBM.projected_window (h : RawBM P A) (T : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    P {ω | ∃ p t, t ≤ T ∧ R < |projectedNoise A t ω p|} ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ 2 * Real.exp (-θ * (R - θ * (T : ℝ)))) :=
  h.projected_window_le (gaussianMaximalInput P) T hθ R

/-- `RawBM.error_window_le` with the maximal inequality supplied. -/
theorem RawBM.error_window (h : RawBM P A) (T : ℝ≥0) {θ : ℝ} (hθ : 0 < θ) (R : ℝ) :
    P {ω | ∃ p t, t ≤ T ∧ R < |A t ω p - projectedNoise A t ω p|} ≤
      ENNReal.ofReal (2 * (k : ℝ) ^ 2 *
        Real.exp (-θ * (R - θ * (2 / k) * (T : ℝ)))) :=
  h.error_window_le (gaussianMaximalInput P) T hθ R

/-- `RawBM.drawdown_le` with the maximal inequality supplied. -/
theorem RawBM.drawdown (h : RawBM P A) {b : ℝ} (hb : 0 < b) (z w : ℝ) :
    P {ω | ∃ (p : SquareBridge.Cell k) (u v : ℝ≥0), u ≤ v ∧ v ≤ (3 * k : ℕ) ∧
        b * ((v : ℝ) - u) + (z + w + b + 1) <
          projectedNoise A v ω p - projectedNoise A u ω p} ≤
      ENNReal.ofReal ((k : ℝ)^2 * (3 * k + 1) * (Real.exp (-b * z) + Real.exp (-w))) :=
  h.drawdown_le (gaussianMaximalInput P) hb z w

/-- Equation `eq:draw`, the window maximum and the projection error, uniformly over the
starting points, for every family of raw Brownian drivers. -/
theorem projectedBounds_of_rawBM {Start Sample : ℕ → Type*} [∀ k, MeasurableSpace (Sample k)]
    {μ : (k : ℕ) → Start k → Measure (Sample k)}
    {D : (k : ℕ) → Start k → ℝ≥0 → Sample k → SquareBridge.E k}
    (hD : ∀ k x, RawBM (μ k x) (D k x)) : ProjectedBounds μ D :=
  projectedBounds hD fun _ _ => gaussianMaximalInput _

end ReflectedFiber.SquareReflection
