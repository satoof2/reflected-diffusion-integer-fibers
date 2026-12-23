import ReflectedFiber.Applications.DiagonalBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Nat.Sqrt

/-! # The diagonal obstruction in the simultaneous limit -/

open Filter Asymptotics
open scoped Topology BigOperators

namespace ReflectedFiber.DiagonalLimit

open DiagonalBound

/-- Time is measured in proposals. -/
noncomputable def scale (k : ℕ) : ℝ := (k : ℝ)^3 * Real.log k

private theorem scale_pos {k : ℕ} (hk : 2 ≤ k) : 0 < scale k :=
  mul_pos (pow_pos (by exact_mod_cast (show 0 < k by omega)) _)
    (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))

private noncomputable def dimensionFactor (R S k : ℕ) : ℝ :=
  ((R : ℝ) / k) * (((R : ℝ) - 1) / k) * ((S : ℝ) / k) * (((S : ℝ) - 1) / k)

private theorem inv_nat_limit : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) := by
  simpa [one_div, Pi.inv_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop

private theorem dimension_limit {R S : ℕ → ℕ} {r s : ℝ}
    (hr : Tendsto (fun k => (R k : ℝ) / k) atTop (𝓝 r))
    (hs : Tendsto (fun k => (S k : ℝ) / k) atTop (𝓝 s)) :
    Tendsto (fun k => dimensionFactor (R k) (S k) k) atTop (𝓝 (r^2 * s^2)) := by
  have hr' := hr.sub inv_nat_limit
  have hs' := hs.sub inv_nat_limit
  simp only [sub_zero, ← sub_div] at hr' hs'
  simpa only [dimensionFactor, pow_two, mul_assoc] using ((hr.mul hr').mul hs).mul hs'

private noncomputable def numerator (k B : ℕ) (ε : ℝ) : ℝ :=
  Real.log (1 + (1 - ε - 2 / k) * (k : ℝ)^2 / (2 * (k + B)))

private theorem numerator_bound {B : ℕ → ℕ} {η ε : ℝ} (hη : η ≤ 1) (hε : ε < 1)
    (hB : (fun k => (B k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (2 - η))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, η * Real.log k + Real.log c ≤ numerator k (B k) ε := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hB
  let c := (1 - ε) / (4 * (1 + max C 0))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  have ht : Tendsto (fun k : ℕ => 2 / (k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul inv_nat_limit
  have he : ∀ᶠ k : ℕ in atTop, 2 / (k : ℝ) < (1 - ε) / 2 :=
    (tendsto_order.mp ht).2 _ (by positivity)
  filter_upwards [hC, he, eventually_ge_atTop (2 : ℕ)] with k hCk hek hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (B k)),
    abs_of_pos (Real.rpow_pos_of_pos hk0 _)] at hCk
  have hpower : (k : ℝ) ≤ (k : ℝ) ^ (2 - η) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 (show 1 ≤ 2 - η by linarith)
  have hsum : (k : ℝ) + B k ≤ (1 + max C 0) * (k : ℝ) ^ (2 - η) := by
    rw [add_mul, one_mul]
    exact add_le_add hpower (hCk.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  have hiden : (k : ℝ) ^ η * (k : ℝ) ^ (2 - η) = (k : ℝ)^2 := by
    rw [← Real.rpow_add hk0, show η + (2 - η) = 2 by ring, Real.rpow_two]
  have hprod : (c * (k : ℝ)^η) * (2 * ((k : ℝ) + B k)) ≤ (1 - ε - 2 / k) * (k : ℝ)^2 := by
    calc
      _ ≤ (c * (k : ℝ)^η) * (2 * ((1 + max C 0) * (k : ℝ)^(2-η))) := by gcongr
      _ = (1 - ε) / 2 * (k : ℝ)^2 := by
        rw [show c * (k : ℝ)^η * (2 * ((1 + max C 0) * (k : ℝ)^(2-η))) =
          (c * (2 * (1 + max C 0))) * ((k : ℝ)^η * (k : ℝ)^(2-η)) by ring, hiden]
        dsimp [c]
        have : 0 < 1 + max C 0 := by positivity
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have harg := (le_div_iff₀ (show 0 < 2 * ((k : ℝ) + B k) by positivity)).2 hprod
  rw [numerator, add_comm, ← Real.log_rpow hk0, ← Real.log_mul hc.ne' (Real.rpow_pos_of_pos hk0 _).ne']
  exact Real.log_le_log (by positivity) (harg.trans (by linarith))

/-- The numerator in the finite size bound is at least η log k plus a fixed constant. -/
theorem numerator_lower {B : ℕ → ℕ} {η ε : ℝ} (hη : η ≤ 1) (hε : ε < 1)
    (hB : (fun k => (B k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (2 - η))) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, η * Real.log k + C ≤
      Real.log (1 + (1 - ε - 2 / k) * (k : ℝ)^2 / (2 * (k + B k))) := by
  obtain ⟨c, _, hc⟩ := numerator_bound hη hε hB
  exact ⟨Real.log c, hc⟩

/-- The logarithmic denominator, multiplied by k³, tends to the reciprocal
of r²s². The rectangle count uses both ordered row and column factors. -/
theorem denominator_tendsto {R S : ℕ → ℕ} {r s : ℝ}
    (hr : Tendsto (fun k => (R k : ℝ) / k) atTop (𝓝 r))
    (hs : Tendsto (fun k => (S k : ℝ) / k) atTop (𝓝 s))
    (hsize : ∀ᶠ k : ℕ in atTop, k ≤ R k ∧ k ≤ S k) :
    Tendsto (fun k : ℕ => (k : ℝ)^3 * Real.log (1 + proposal (R k) (S k) * k))
      atTop (𝓝 (1 / (r^2 * s^2))) := by
  let u (k : ℕ) := proposal (R k) (S k) * (k : ℝ)
  let v (k : ℕ) := (k : ℝ)^3 * u k
  have hd : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ 2 ≤ R k ∧ 2 ≤ S k := by
    filter_upwards [hsize, eventually_ge_atTop (2 : ℕ)] with k ⟨hR, hS⟩ hk
    exact ⟨hk, hk.trans hR, hk.trans hS⟩
  have hr0 : 0 < r := by
    refine zero_lt_one.trans_le (ge_of_tendsto hr ?_)
    filter_upwards [hsize, hd] with k ⟨hR, _⟩ ⟨hk, _, _⟩
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega))).2 (by simpa only [one_mul] using (show (k : ℝ) ≤ R k by exact_mod_cast hR))
  have hs0 : 0 < s := by
    refine zero_lt_one.trans_le (ge_of_tendsto hs ?_)
    filter_upwards [hsize, hd] with k ⟨_, hS⟩ ⟨hk, _, _⟩
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega))).2 (by simpa only [one_mul] using (show (k : ℝ) ≤ S k by exact_mod_cast hS))
  have hg : Tendsto v atTop (𝓝 (1 / (r^2 * s^2))) := by
    apply (tendsto_const_nhds.div (dimension_limit hr hs) (by positivity)).congr'
    filter_upwards [hd] with k ⟨hk, hR, hS⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hR0 : (1 : ℝ) < R k := by exact_mod_cast (show 1 < R k by omega)
    have hS0 : (1 : ℝ) < S k := by exact_mod_cast (show 1 < S k by omega)
    dsimp [v, u, dimensionFactor, proposal]
    field_simp
  have hu : Tendsto u atTop (𝓝 0) := by
    have hh := hg.mul (inv_nat_limit.pow 3)
    simp only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] at hh
    apply hh.congr'
    filter_upwards [hd] with k ⟨hk, _, _⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    dsimp [v]
    field_simp
  have hlow := hg.div ((tendsto_const_nhds (x := (1 : ℝ))).add hu) (by norm_num)
  simp only [add_zero, div_one] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hg ?_ ?_
  · filter_upwards [hd] with k ⟨hk, hR, hS⟩
    have hp : 0 < u k := mul_pos (proposal_pos hR hS)
      (by exact_mod_cast (show 0 < k by omega))
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + u k by linarith)
    rw [show 1 - (1 + u k)⁻¹ = u k / (1 + u k) by
      have : 1 + u k ≠ 0 := by linarith
      field_simp
      ring] at h
    change v k / (1 + u k) ≤ (k : ℝ)^3 * Real.log (1 + u k)
    rw [show v k / (1 + u k) = (k : ℝ)^3 * (u k / (1 + u k)) by
      simp [v, mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · filter_upwards [hd] with k ⟨hk, hR, hS⟩
    have hp : 0 < u k := mul_pos (proposal_pos hR hS)
      (by exact_mod_cast (show 0 < k by omega))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u k by linarith)]

private noncomputable def logBound (R S k B : ℕ) (ε : ℝ) : ℝ :=
  numerator k B ε / Real.log (1 + proposal R S * k)

private theorem eventually_lt_logBound {R S B : ℕ → ℕ} {r s η ε a : ℝ}
    (hr : Tendsto (fun k => (R k : ℝ) / k) atTop (𝓝 r))
    (hs : Tendsto (fun k => (S k : ℝ) / k) atTop (𝓝 s))
    (hd : ∀ᶠ k : ℕ in atTop, 2 ≤ R k ∧ 2 ≤ S k)
    (hη : η ≤ 1) (hε : ε < 1)
    (hB : (fun k => (B k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (2 - η)))
    (ha : a < η * (r^2 * s^2)) :
    ∀ᶠ k : ℕ in atTop, ε < 1 - 2 / (k : ℝ) ∧
      a < logBound (R k) (S k) k (B k) ε / scale k := by
  obtain ⟨c, -, hc⟩ := numerator_bound hη hε hB
  have hl : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun k : ℕ => Real.log c / Real.log k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have ht := ((tendsto_const_nhds (x := η)).add hz).mul (dimension_limit hr hs)
  simp only [add_zero] at ht
  have he : ∀ᶠ k : ℕ in atTop, 2 / (k : ℝ) < 1 - ε := by
    have h : Tendsto (fun k : ℕ => 2 / (k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_assoc] using (tendsto_const_nhds (x := (2 : ℝ))).mul inv_nat_limit
    exact (tendsto_order.mp h).2 _ (sub_pos.mpr hε)
  filter_upwards [hc, hd, he, eventually_ge_atTop (2 : ℕ), (tendsto_order.mp ht).1 _ ha]
    with k hck ⟨hR, hS⟩ hek hk hlt
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl0 : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hp : 0 < proposal (R k) (S k) * k := mul_pos (proposal_pos hR hS) hk0
  have hlog : 0 < Real.log (1 + proposal (R k) (S k) * k) := Real.log_pos (by linarith)
  have hnum : 0 ≤ numerator k (B k) ε := by
    apply Real.log_nonneg
    have : 0 ≤ 1 - ε - 2 / (k : ℝ) := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have hD : dimensionFactor (R k) (S k) k = 1 / ((proposal (R k) (S k) * k) * (k : ℝ)^3) := by
    have hR0 : (1 : ℝ) < R k := by exact_mod_cast (show 1 < R k by omega)
    have hS0 : (1 : ℝ) < S k := by exact_mod_cast (show 1 < S k by omega)
    unfold dimensionFactor proposal
    field_simp
  refine ⟨by linarith, hlt.trans_le ?_⟩
  calc
    _ = ((η * Real.log k + Real.log c) / Real.log k) * dimensionFactor (R k) (S k) k := by
      rw [add_div, mul_div_cancel_right₀ _ hl0.ne']
    _ ≤ (numerator k (B k) ε / Real.log k) * dimensionFactor (R k) (S k) k := by
      rw [hD]
      gcongr
    _ = (numerator k (B k) ε / (proposal (R k) (S k) * k)) / scale k := by
      rw [hD, scale]
      ring
    _ ≤ _ := by
      unfold logBound
      apply div_le_div_of_nonneg_right _ (scale_pos hk).le
      apply div_le_div_of_nonneg_left hnum hlog
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + proposal (R k) (S k) * k by positivity)]


/-- Worst starting state's mixing time in proposals. The finitely many invalid
dimensions are assigned zero. -/
noncomputable def mixingTime {R S B : ℕ → ℕ}
    {rows : (k : ℕ) → Fin (R k) → ℕ} {cols : (k : ℕ) → Fin (S k) → ℕ}
    (d : ∀ k, Diagonal k (B k) (rows k) (cols k)) (ε : ℝ) (k : ℕ) : ℕ :=
  if hR : 2 ≤ R k then
    if hS : 2 ≤ S k then ((d k).walk hR hS).mixTime 0 ε else 0
  else 0

/-- The logarithmic lower bound in the simultaneous limit (Chapter 18).
The extended real liminf also covers divergence to positive infinity. -/
theorem mixingTime_liminf {R S B : ℕ → ℕ}
    {rows : (k : ℕ) → Fin (R k) → ℕ} {cols : (k : ℕ) → Fin (S k) → ℕ}
    (d : ∀ k, Diagonal k (B k) (rows k) (cols k)) {r s η ε : ℝ}
    (hr : Tendsto (fun k => (R k : ℝ) / k) atTop (𝓝 r))
    (hs : Tendsto (fun k => (S k : ℝ) / k) atTop (𝓝 s))
    (hη : η ≤ 1) (h0 : 0 < ε) (hε : ε < 1)
    (hB : (fun k => (B k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (2 - η))) :
    ((η * (r^2 * s^2) : ℝ) : EReal) ≤
      liminf (fun k => (((mixingTime d ε k : ℝ) / scale k : ℝ) : EReal)) atTop := by
  have hd : ∀ᶠ k : ℕ in atTop, 2 ≤ R k ∧ 2 ≤ S k := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hR := Fintype.card_le_of_embedding (d k).row
    have hS := Fintype.card_le_of_embedding (d k).col
    simp only [Fintype.card_fin] at hR hS
    exact ⟨hk.trans hR, hk.trans hS⟩
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real h
  apply ha.not_ge
  rw [liminf_eq]
  apply le_sSup
  filter_upwards [eventually_lt_logBound hr hs hd hη hε hB (EReal.coe_lt_coe_iff.mp ha'),
    hd, eventually_ge_atTop (2 : ℕ)] with k ⟨he, hlt⟩ ⟨hR, hS⟩ hk
  apply EReal.coe_le_coe_iff.mpr
  have hf : logBound (R k) (S k) k (B k) ε ≤ ((d k).walk hR hS).mixTime 0 ε :=
    (d k).mixTime_lower hR hS (by omega) 0 h0 he
  simpa [mixingTime, hR, hS] using
    hlt.le.trans (div_le_div_of_nonneg_right hf (scale_pos hk).le)

private theorem same_dimension : Tendsto (fun k : ℕ => (k : ℝ) / k) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  rw [div_self (by exact_mod_cast (show k ≠ 0 by omega))]

/-- With no additional margins the square case has liminf at least one. -/
theorem square_mixingTime_liminf {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1) :
    ((1 : ℝ) : EReal) ≤
      liminf (fun k => (((mixingTime square ε k : ℝ) / scale k : ℝ) : EReal)) atTop := by
  have hB : (fun _ : ℕ => ((0 : ℕ) : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (2 - (1 : ℝ))) := by
    simp only [Nat.cast_zero]
    exact isBigO_zero (fun k : ℕ => (k : ℝ) ^ (2 - (1 : ℝ))) atTop
  simpa using mixingTime_liminf square same_dimension same_dimension le_rfl h0 hε hB

private theorem square_logBound {a ε : ℝ} (ha : a < 1) (hε : ε < 1) :
    ∀ᶠ k : ℕ in atTop, ε < 1 - 2 / (k : ℝ) ∧ a < logBound k k k 0 ε / scale k := by
  have hB : (fun _ : ℕ => ((0 : ℕ) : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (2 - (1 : ℝ))) := by
    simp only [Nat.cast_zero]
    exact isBigO_zero (fun k : ℕ => (k : ℝ) ^ (2 - (1 : ℝ))) atTop
  exact eventually_lt_logBound same_dimension same_dimension
    ((eventually_ge_atTop (2 : ℕ)).mono fun _ hk => ⟨hk, hk⟩) le_rfl hε hB (by simpa using ha)

/-- The full diagonal start in the square table. -/
noncomputable def squareStart (k : ℕ) (hk : 2 ≤ k) : ((square k).walk hk hk).State 0 :=
  ((square k).exists_start (hR := hk) (hS := hk)).choose

private theorem squareStart_entry (k : ℕ) (hk : 2 ≤ k) (i : Fin k) :
    entry (squareStart k hk).1 ((square k).row i) ((square k).col i) = k := by
  simpa [squareStart] using (((square k).exists_start (hR := hk) (hS := hk)).choose_spec.1 i i)

/-- Proposition prop:obstruction. From the full diagonal, TV tends to one at
the integer part of (1 - δ) k³ log k. -/
theorem square_tv_tendsto_one {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (fun k : ℕ => if hk : 2 ≤ k then
      ((square k).walk hk hk).tv 0 ⌊(1 - δ) * scale k⌋₊ (squareStart k hk) else 0)
      atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro ε hε
    filter_upwards [square_logBound (a := 1 - δ) (by linarith) hε,
      eventually_ge_atTop (2 : ℕ)] with k ⟨he, hlt⟩ hk
    rw [dite_eq_left hk]
    by_contra! ht
    have hfin := (square k).tv_lower hk hk (by omega) 0 ⌊(1 - δ) * scale k⌋₊
      (squareStart k hk) (squareStart_entry k hk)
    have hl := Diagonal.log_div_log_le (B := 0) hk hk (by omega) he (hfin.trans ht)
    have ha := (lt_div_iff₀ (scale_pos hk)).mp hlt
    exact ha.not_ge (hl.trans (Nat.floor_le (mul_nonneg (by linarith) (scale_pos hk).le)))
  · intro a ha
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    rw [dite_eq_left hk]
    exact ((Profile.tv_le_worstTV' _ 0 _ _).trans (Profile.worstTV_mem_Icc _ 0 _).2).trans_lt ha

/-- For the full diagonal start the mixing time divided by k³ diverges.
This is the normalization kn² at n = k. -/
theorem square_mixingTimeFrom_div_cube {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1) :
    Tendsto (fun k : ℕ => if hk : 2 ≤ k then
      (((square k).walk hk hk).mixTimeFrom 0 (squareStart k hk) ε : ℝ) / (k : ℝ)^3 else 0)
      atTop atTop := by
  have hl : Tendsto (fun k : ℕ => Real.log k / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [tendsto_atTop.mp hl b, square_logBound (a := 1 / 2) (by norm_num) hε,
    eventually_ge_atTop (2 : ℕ)] with k hb ⟨he, hlt⟩ hk
  rw [dite_eq_left hk]
  have hfin := (square k).mixTimeFrom_lower hk hk (by omega) 0 h0 he (squareStart k hk)
    (squareStart_entry k hk)
  have h : Real.log k / 2 ≤ (((square k).walk hk hk).mixTimeFrom 0 (squareStart k hk) ε : ℝ) /
      (k : ℝ)^3 := by
    apply (le_div_iff₀ (by positivity)).2
    have h' := (lt_div_iff₀ (scale_pos hk)).1 hlt
    convert h'.le.trans hfin using 1
    unfold scale
    ring
  exact hb.trans h

/-- The same divergence for the worst starting table. -/
theorem square_mixingTime_div_cube {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1) :
    Tendsto (fun k : ℕ => (mixingTime square ε k : ℝ) / (k : ℝ)^3) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (square_mixingTimeFrom_div_cube h0 hε)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  simp only [mixingTime, dite_eq_left hk]
  gcongr
  exact Nat.sInf_le ((Profile.tv_le_worstTV' _ 0 _ _).trans
    ((square k).worstTV_mixTime_le hk hk 0 h0 hε.le))

/-- On L = k, each side has k margins of size k and k of size ⌊√k⌋. -/
def addedMargins (k : ℕ) (i : Fin (k + k)) : ℕ := if i.val < k then k else k.sqrt

/-- The two margin blocks for the finite size bound. -/
def addedDiagonal (k : ℕ) : Diagonal k (k * k.sqrt) (addedMargins k) (addedMargins k) := by
  classical
  have hsum : ∑ i ∈ (Finset.univ.map (Fin.castAddEmb (n := k) k))ᶜ, addedMargins k i =
      k * k.sqrt := by
    rw [Finset.sum_congr rfl (g := fun _ => k.sqrt), Finset.sum_const, Finset.card_compl]
    · simp
    · intro i hi
      have hi' : ¬ i.val < k := by
        intro h
        exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
      simp [addedMargins, hi']
  exact ⟨Fin.castAddEmb k, Fin.castAddEmb k, fun i => ite_eq_left i.isLt,
    fun i => ite_eq_left i.isLt, hsum, hsum⟩

private theorem added_growth :
    (fun k : ℕ => ((k * k.sqrt : ℕ) : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ (2 - (1/2 : ℝ))) := by
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun k => ?_⟩
  have h : (k.sqrt : ℝ) ≤ Real.sqrt k := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' k
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul, Nat.cast_mul]
  calc
    _ ≤ (k : ℝ) * Real.sqrt k := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (k : ℝ)^((1 : ℝ) + 1/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add_of_nonneg (Nat.cast_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1/2), Real.rpow_one]
    _ = _ := by norm_num

/-- The simultaneous lower bound for the added margins on L = k (Chapter 18). -/
theorem added_mixingTime_liminf {ε : ℝ} (h0 : 0 < ε) (hε : ε < 1) :
    ((8 : ℝ) : EReal) ≤ liminf (fun k => (((mixingTime addedDiagonal ε k : ℝ) / scale k : ℝ) : EReal)) atTop := by
  have ht : Tendsto (fun k : ℕ => ((k + k : ℕ) : ℝ) / k) atTop (𝓝 2) := by
    simpa only [Nat.cast_add, add_div, one_add_one_eq_two] using same_dimension.add same_dimension
  convert mixingTime_liminf addedDiagonal ht ht (by norm_num : (1/2 : ℝ) ≤ 1)
    h0 hε added_growth using 1
  norm_num

end ReflectedFiber.DiagonalLimit
