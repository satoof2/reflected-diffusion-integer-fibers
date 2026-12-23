import ReflectedFiber.Applications.StripThreshold.Grid
import ReflectedFiber.Applications.StripSpeed

/-!
# Rounding the time (Chapter 54, Section 3)

`paper/strip.tex` lines 155–160: the worst distance is monotone in the step count, so the
transverse crossing of `d_*` localizes the mixing time to `H/D + O(δ)` in units of `N²`.
-/

namespace ReflectedFiber.Applications.StripThreshold

open Finset
open ReflectedFiber.Applications.StripSpeed (Box speed)
open ReflectedFiber.Applications.StripResidual
open ReflectedFiber.Applications.StripModes

noncomputable section

/-- Worst total variation distance after `s` steps. -/
def worst (m n s : ℕ) : ℝ := ⨆ z : Box m n, rowTV m n s z

/-- The quarter mixing time on the rectangle; it equals `tableTime` when `m ≤ n`. -/
def stripTime (m n : ℕ) : ℕ := sInf {s : ℕ | worst m n s ≤ 1 / 4}

theorem stripTime_eq_tableTime {m n : ℕ} (hmn : m ≤ n) :
    StripSpeed.tableTime hmn = stripTime m n := tableTime_eq hmn

theorem rowTV_le_worst (m n s : ℕ) (z : Box m n) : rowTV m n s z ≤ worst m n s :=
  le_ciSup (f := fun z => rowTV m n s z) (Set.finite_range _).bddAbove z

theorem worst_succ_le (m n s : ℕ) : worst m n (s + 1) ≤ worst m n s := by
  refine ciSup_le fun z => ?_
  set c : ℝ := (Fintype.card (Box m n) : ℝ)⁻¹
  have hterm : ∀ w, |(P_box m n ^ (s + 1)) z w - c| ≤
      ∑ v, P_box m n z v * |(P_box m n ^ s) v w - c| := by
    intro w
    have e : (P_box m n ^ (s + 1)) z w - c = ∑ v, P_box m n z v * ((P_box m n ^ s) v w - c) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, P_box_sum_row, one_mul, pow_succ', Matrix.mul_apply]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun v _ => ?_)
    rw [abs_mul, abs_of_nonneg (P_box_nonneg m n z v)]
  calc rowTV m n (s + 1) z
      ≤ 1 / 2 * ∑ w, ∑ v, P_box m n z v * |(P_box m n ^ s) v w - c| := by
        unfold rowTV
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => hterm w) (by norm_num)
    _ = ∑ v, P_box m n z v * rowTV m n s v := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        unfold rowTV
        rw [← mul_sum]; ring
    _ ≤ ∑ v, P_box m n z v * worst m n s := sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (rowTV_le_worst m n s v) (P_box_nonneg m n z v)
    _ = worst m n s := by rw [← sum_mul, P_box_sum_row, one_mul]

theorem worst_antitone (m n : ℕ) : Antitone (worst m n) := antitone_nat_of_succ_le (worst_succ_le m n)

theorem stripTime_le {m n s : ℕ} (h : worst m n s ≤ 1 / 4) : stripTime m n ≤ s := Nat.sInf_le h

/-- A step count with distance above `1/4` lies strictly before the mixing time. The hypothesis on
`r` rules out the convention `sInf ∅ = 0`. -/
theorem lt_stripTime {m n s r : ℕ} (hr : worst m n r ≤ 1 / 4) (h : 1 / 4 < worst m n s) :
    s < stripTime m n := by
  by_contra hlt
  have hmem : worst m n (stripTime m n) ≤ 1 / 4 := Nat.sInf_mem (s := {s | worst m n s ≤ 1 / 4}) ⟨r, hr⟩
  exact absurd ((worst_antitone m n (not_lt.mp hlt)).trans hmem) (not_le.mpr h)

theorem speed_bounds (m : ℕ) : 1 / 12 ≤ speed m ∧ speed m ≤ 1 / 8 :=
  ⟨speed_ge_one_twelfth m, speed_le_one_eighth m⟩

/-- Deterministic step: a profile error `C₁ δ` and the transverse crossing bracket the mixing
time once `(C + 1) δ ≤ ρ`, where `C = 12 C₁ / c + 1`. -/
theorem abs_stripTime_sub_le {m n : ℕ} {c ρ C₁ : ℝ} (hc : 0 < c) (hρH : ρ < HStar) (hC₁ : 0 < C₁)
    (hlow : ∀ x, 0 ≤ x → x ≤ ρ → 1 / 4 + c * x ≤ dStar (HStar - x))
    (hup : ∀ x, 0 ≤ x → x ≤ ρ → dStar (HStar + x) ≤ 1 / 4 - c * x)
    (herr : ∀ s : ℕ, 8 * (HStar - ρ) ≤ (s : ℝ) / N n ^ 2 → (s : ℝ) / N n ^ 2 ≤ 24 * HStar →
      |worst m n s - dStar (speed m * ((s : ℝ) / N n ^ 2))| ≤ C₁ * delta m n)
    (hsmall : (12 * C₁ / c + 1 + 1) * delta m n ≤ ρ) :
    |(stripTime m n : ℝ) / N n ^ 2 - HStar / speed m| ≤ (12 * C₁ / c + 1 + 1) * delta m n := by
  obtain ⟨hD1, hD2⟩ := speed_bounds m
  have hD : 0 < speed m := StripSpeed.speed_pos m
  have hH := HStar_pos
  have hδ := delta_pos m n
  have hN := N_pos n
  have hN2 : 0 < N n ^ 2 := by positivity
  set D := speed m
  set δ := delta m n
  set C : ℝ := 12 * C₁ / c + 1 with hC
  have hCpos : 0 < C := by positivity
  have hCc : 12 * C₁ + c = c * C := by rw [hC]; field_simp
  have hinv : (N n ^ 2)⁻¹ ≤ δ := by
    refine le_trans (inv_anti₀ hN ?_) (inv_N_le_delta m n)
    exact le_self_pow₀ (N_ge_one n) (by norm_num)
  have hCδ : 0 < C * δ := by positivity
  have hHD : D * (HStar / D) = HStar := mul_div_cancel₀ _ hD.ne'
  -- any time at distance between `Cδ` and `(C + 1)δ` from `H / D` lies in the window
  have hwin : ∀ e : ℝ, C * δ ≤ e → e ≤ (C + 1) * δ →
      0 ≤ D * e ∧ D * e ≤ ρ ∧ (C₁ * δ < c * (D * e)) := by
    intro e h1 h2
    have he : 0 ≤ e := hCδ.le.trans h1
    refine ⟨by positivity, by nlinarith, ?_⟩
    have h3 : 1 / 12 * (C * δ) ≤ D * e := mul_le_mul hD1 h1 hCδ.le hD.le
    have h4 := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : c * (1 / 12 * (C * δ)) = C₁ * δ + c * δ / 12 := by linear_combination (-δ / 12) * hCc
    have h6 : 0 < c * δ := by positivity
    linarith
  have hbd : ∀ t : ℝ, HStar - ρ ≤ D * t → D * t ≤ HStar + ρ → 8 * (HStar - ρ) ≤ t ∧ t ≤ 24 * HStar := by
    intro t h1 h2
    have ht : 0 ≤ t := by
      by_contra hneg
      have := mul_neg_of_pos_of_neg hD (not_le.mp hneg)
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  -- upper side
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, HStar / D + C * δ ≤ (s : ℝ) / N n ^ 2 ∧
      (s : ℝ) / N n ^ 2 ≤ HStar / D + (C + 1) * δ := by
    have h0 : 0 ≤ (HStar / D + C * δ) * N n ^ 2 := by positivity
    refine ⟨⌈(HStar / D + C * δ) * N n ^ 2⌉₊, ?_, ?_⟩
    · rw [le_div_iff₀ hN2]; exact Nat.le_ceil _
    · rw [div_le_iff₀ hN2]
      have h1 := (Nat.ceil_lt_add_one h0).le
      have h2 := mul_le_mul_of_nonneg_right hinv hN2.le
      rw [inv_mul_cancel₀ hN2.ne'] at h2
      linarith
  have hsup : worst m n s ≤ 1 / 4 := by
    obtain ⟨w0, w1, w2⟩ := hwin ((s : ℝ) / N n ^ 2 - HStar / D) (by linarith) (by linarith)
    have e : D * ((s : ℝ) / N n ^ 2) = HStar + D * ((s : ℝ) / N n ^ 2 - HStar / D) := by
      rw [mul_sub, hHD]; ring
    obtain ⟨b1, b2⟩ := hbd ((s : ℝ) / N n ^ 2) (by linarith) (by linarith)
    have h1 := (abs_le.mp (herr s b1 b2)).2
    have h2 := hup _ w0 w1
    rw [← e] at h2
    linarith
  -- lower side
  obtain ⟨r, hr1, hr2, hr3⟩ : ∃ r : ℕ, (r : ℝ) / N n ^ 2 ≤ HStar / D - C * δ ∧
      HStar / D - (C + 1) * δ ≤ (r : ℝ) / N n ^ 2 ∧
      (HStar / D - C * δ) * N n ^ 2 ≤ (r : ℝ) + 1 := by
    have h0 : 0 ≤ HStar / D - C * δ := by
      have h1 : HStar ≤ HStar / D := by rw [le_div_iff₀ hD]; nlinarith
      nlinarith
    have h1 := (Nat.lt_floor_add_one ((HStar / D - C * δ) * N n ^ 2)).le
    refine ⟨⌊(HStar / D - C * δ) * N n ^ 2⌋₊, ?_, ?_, h1⟩
    · rw [div_le_iff₀ hN2]; exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hN2]
      have h2 := mul_le_mul_of_nonneg_right hinv hN2.le
      rw [inv_mul_cancel₀ hN2.ne'] at h2
      linarith
  have hrlow : 1 / 4 < worst m n r := by
    obtain ⟨w0, w1, w2⟩ := hwin (HStar / D - (r : ℝ) / N n ^ 2) (by linarith) (by linarith)
    have e : D * ((r : ℝ) / N n ^ 2) = HStar - D * (HStar / D - (r : ℝ) / N n ^ 2) := by
      rw [mul_sub, hHD]; ring
    obtain ⟨b1, b2⟩ := hbd ((r : ℝ) / N n ^ 2) (by linarith) (by linarith)
    have h1 := (abs_le.mp (herr r b1 b2)).1
    have h2 := hlow _ w0 w1
    rw [← e] at h2
    linarith
  have hT1 : (stripTime m n : ℝ) ≤ s := by exact_mod_cast stripTime_le hsup
  have hT2 : (r : ℝ) + 1 ≤ stripTime m n := by exact_mod_cast lt_stripTime hsup hrlow
  rw [abs_le]
  constructor
  · have : HStar / D - C * δ ≤ (stripTime m n : ℝ) / N n ^ 2 := by
      rw [le_div_iff₀ hN2]; exact hr3.trans hT2
    linarith
  · have : (stripTime m n : ℝ) / N n ^ 2 ≤ (s : ℝ) / N n ^ 2 := by gcongr
    linarith

theorem le_of_paper_range {m n : ℕ} (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) :
    m ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := hm.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 : ℝ) / 5 ≤ 1))
  rw [Real.rpow_one] at this
  exact_mod_cast this

/-- `δ` is uniformly small on the paper range. -/
theorem exists_delta_small {ε : ℝ} (hε : 0 < ε) : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → 1 ≤ n → ∀ m : ℕ,
    (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) → delta m n ≤ ε := by
  have hlim : Filter.Tendsto (fun n : ℕ => 4 * N n ^ (-(3 : ℝ) / 5)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto N Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp h1
    have h3 := h2.const_mul 4
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    norm_num
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hε)
  exact ⟨N₁, fun n hn hn1 m hm => (delta_le_paper_range hn1 hm).trans (hN₁ n hn).le⟩

/-- `T / N² = H / D + O(δ)` uniformly on the paper range (`paper/strip.tex`: 156–159). -/
theorem exists_stripTime_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      |(stripTime m n : ℝ) / N n ^ 2 - HStar / speed m| ≤ C * delta m n := by
  obtain ⟨c, ρ, hc, hρ, hρH, hlow, hup⟩ := exists_transverse
  obtain ⟨C₁, hC₁, herr⟩ := exists_worst_profile_error
    (t₀ := 8 * (HStar - ρ)) (by linarith) (24 * HStar)
  set C : ℝ := 12 * C₁ / c + 1 + 1 with hC
  have hCpos : 0 < C := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_delta_small (div_pos hρ hCpos)
  -- finitely many small sizes
  let e : ℕ × ℕ → ℝ := fun q =>
    |(stripTime q.1 q.2 : ℝ) / N q.2 ^ 2 - HStar / speed q.1| / delta q.1 q.2
  have he : ∀ q, 0 ≤ e q := fun q => div_nonneg (abs_nonneg _) (delta_pos _ _).le
  set K : ℝ := ∑ q ∈ range N₁ ×ˢ range N₁, e q
  have hK : 0 ≤ K := sum_nonneg fun q _ => he q
  refine ⟨C + K, by linarith, fun n hn m hm => ?_⟩
  have hδ := delta_pos m n
  by_cases hbig : N₁ ≤ n
  · have hs : C * delta m n ≤ ρ := by
      have := hN₁ n hbig hn m hm
      rw [le_div_iff₀ hCpos] at this
      linarith
    refine (abs_stripTime_sub_le hc hρH hC₁ hlow hup (herr n hn m hm) hs).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  · have hmn := le_of_paper_range hn hm
    have hmem : (m, n) ∈ range N₁ ×ˢ range N₁ := by
      rw [mem_product, mem_range, mem_range]; constructor <;> simp only <;> omega
    have h := single_le_sum (fun q _ => he q) hmem
    have h2 : |(stripTime m n : ℝ) / N n ^ 2 - HStar / speed m| ≤ K * delta m n :=
      (div_le_iff₀ hδ).mp h
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)

/-- `1 / D = 8 (1 + 1 / (3m + 2))`. -/
theorem HStar_div_speed (m : ℕ) :
    HStar / speed m = 8 * HStar * (1 + 1 / (3 * (m : ℝ) + 2)) := by
  rw [div_eq_mul_inv, StripSpeed.speed, StripSpeed.inverse_cell_speed]; ring

/-- The uniform remainder with the unit-interval crossing time, in units of `n²`
(`paper/strip.tex`: 160). -/
theorem exists_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      |(stripTime m n : ℝ) / (n : ℝ) ^ 2 - 8 * HStar * (1 + 1 / (3 * (m : ℝ) + 2))| ≤
        C * (1 / (n : ℝ) + (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, hC, herr⟩ := exists_stripTime_error
  have hH := HStar_pos
  refine ⟨C + 3 * (12 * HStar + 2 * C), by positivity, fun n hn m hm => ?_⟩
  have h := herr n hn m hm
  have hmn := le_of_paper_range hn hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN := N_pos n
  have hNn : N n = (n : ℝ) + 1 := rfl
  obtain ⟨hD1, hD2⟩ := speed_bounds m
  have hD := StripSpeed.speed_pos m
  rw [← HStar_div_speed]
  set E : ℝ := (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hδ : delta m n = (N n)⁻¹ + E := rfl
  have hinv : (N n)⁻¹ ≤ 1 / n := by
    rw [one_div]; exact inv_anti₀ hn0 (by rw [hNn]; linarith)
  have hinv1 : (1 : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hn1
  set T : ℝ := (stripTime m n : ℝ)
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hTN : T / N n ^ 2 ≤ 12 * HStar + 2 * C := by
    have h1 := (abs_le.mp h).2
    have h2 : HStar / speed m ≤ 12 * HStar := by
      rw [div_le_iff₀ hD]; nlinarith
    have h3 : C * delta m n ≤ C * 2 := by
      rw [hδ]; gcongr; linarith
    linarith
  have hratio : T / (n : ℝ) ^ 2 - T / N n ^ 2 ≤ 3 * (12 * HStar + 2 * C) * (1 / n) := by
    have e : T / (n : ℝ) ^ 2 - T / N n ^ 2 = T / N n ^ 2 * ((2 * n + 1) / (n : ℝ) ^ 2) := by
      rw [hNn]; field_simp; ring
    have h4 : (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 ≤ 3 * (1 / n) := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    rw [e]
    calc T / N n ^ 2 * ((2 * n + 1) / (n : ℝ) ^ 2)
        ≤ (12 * HStar + 2 * C) * (3 * (1 / n)) := by gcongr
      _ = _ := by ring
  have hratio0 : 0 ≤ T / (n : ℝ) ^ 2 - T / N n ^ 2 := by
    rw [sub_nonneg]; rw [hNn]; gcongr; linarith
  have h5 := abs_add_le (T / (n : ℝ) ^ 2 - T / N n ^ 2) (T / N n ^ 2 - HStar / speed m)
  rw [sub_add_sub_cancel, abs_of_nonneg hratio0] at h5
  have h6 : C * delta m n ≤ C * (1 / n + E) := by rw [hδ]; gcongr
  have h7 : 0 ≤ 3 * (12 * HStar + 2 * C) * E := by positivity
  linarith

end
end ReflectedFiber.Applications.StripThreshold
