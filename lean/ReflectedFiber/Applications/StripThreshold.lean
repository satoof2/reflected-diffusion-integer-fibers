import ReflectedFiber.Applications.StripThreshold.Time

/-!
# A short column and the second term (Chapters 16 and 54)

Public entrypoint for StripThreshold: `paper/tables.tex` lines 26–65 and `paper/strip.tex` lines 120–160.

- `StripThreshold.Crossing`: the endpoint profile `d_*` and its transverse crossing at `1/4`.
- `StripThreshold.Grid`: integration over the shifted grids and the worst starting point.
- `StripThreshold.Time`: monotonicity in time, rounding, and the remainder in units of `n²`.

`tableTime` is the worst-start total variation mixing time at accuracy `1/4` of the walk on the
`2 × 3` tables, counting every attempted proposal. `StripSpeed.H` is the quarter mixing time of the
unit-speed heat flow on the unit interval.
-/

namespace ReflectedFiber.Applications.StripThreshold

open Filter Topology Asymptotics
open ReflectedFiber.Applications.StripSpeed (tableTime H Thin)

noncomputable section

/-! ### The constant `H` -/

/-- The crossing time of `d_*` is the interval time `H(1/4)` used in the leading term. Both are
limits of the same scaled times, along width zero. -/
theorem H_eq : H = HStar := by
  obtain ⟨C, hC, herr⟩ := exists_remainder
  have h1 := StripSpeed.leading (fun _ => 0) (by simp [Thin]) (fun k => Nat.zero_le _)
  have hinv : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpow : Tendsto (fun k : ℕ => ((((0 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1)) ^ ((3 : ℝ) / 2))
      atTop (𝓝 0) := by
    have h := (hinv.comp (tendsto_add_atTop_nat 1)).rpow_const (p := (3 : ℝ) / 2)
      (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [zero_add]
  have h2 : Tendsto (fun k : ℕ => (stripTime 0 (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 -
      8 * HStar * (1 + 1 / (3 * ((0 : ℕ) : ℝ) + 2))) atTop (𝓝 0) := by
    have h := (hinv.add hpow).const_mul C
    rw [add_zero, mul_zero] at h
    refine squeeze_zero_norm (fun k => ?_) h
    exact herr (k + 1) (by omega) 0 (by push_cast; positivity)
  have h3 := h2.sub h1
  simp only [stripTime_eq_tableTime] at h3
  have h4 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr (f₁ := fun _ : ℕ => 12 * (H - HStar))
    fun k => by push_cast; ring)
  linarith

/-- `H` is a positive crossing time of `d_*` with `0.35 < e^{-π² H} < 0.45`, and agrees with the
quarter time of the interval benchmark (`paper/strip.tex`: 140–143). -/
theorem H_spec : 0 < H ∧ dStar H = 1 / 4 ∧ 0.35 < qOf H ∧ qOf H < 0.45 ∧
    Interval.H (1 / 4) = 4 * H := by
  rw [H_eq]
  exact ⟨HStar_pos, dStar_HStar, qOf_HStar_mem.1, qOf_HStar_mem.2, interval_H_eq⟩

/-! ### The boxed remainder (`paper/tables.tex`: 41–46) -/

theorem one_le_of_range {m n : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)] at hm
    have : m ≤ 0 := by exact_mod_cast hm
    omega
  · exact hn

/-- The paper range lies inside the family `m ≤ n`. -/
theorem range_le {m n : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) : m ≤ n :=
  le_of_paper_range (one_le_of_range hm1 hm) hm

/-- **The two-sided remainder estimate.** One absolute constant for all `1 ≤ m ≤ n^(3/5)`. -/
theorem uniform_remainder :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)),
      |(tableTime (range_le hm1 hm) : ℝ) / (n : ℝ) ^ 2 - 8 * H * (1 + 1 / (3 * (m : ℝ) + 2))| ≤
        C * (1 / (n : ℝ) + (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨C, hC, h⟩ := exists_remainder
  refine ⟨C, hC, fun m n hm1 hm => ?_⟩
  rw [stripTime_eq_tableTime, H_eq]
  exact h n (one_le_of_range hm1 hm) m hm

/-! ### The second term (`paper/tables.tex`: 47–50) -/

theorem rpow_shift_le {m n : ℕ} (hm1 : 1 ≤ m) (hn : 1 ≤ n) :
    (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤ 3 * ((m : ℝ) / n) ^ ((3 : ℝ) / 2) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((m : ℝ) + 1) / ((n : ℝ) + 1) ≤ 2 * ((m : ℝ) / n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  calc (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤ (2 * ((m : ℝ) / n)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((m : ℝ) / n) ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h23 (by positivity)

/-- `m δ` is controlled by `m / n^(3/5)` (`paper/strip.tex`: 160). -/
theorem mul_remainder_le {m n : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5)) :
    (m : ℝ) * (1 / (n : ℝ) + (((m : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) ≤
      4 * ((m : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 5)) := by
  have hn := one_le_of_range hm1 hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ) ^ ((3 : ℝ) / 5) := by positivity
  set r : ℝ := (m : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 5) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one hx).mpr hm
  have h1 : (m : ℝ) * (1 / n) ≤ r := by
    rw [mul_one_div, hr]
    refine div_le_div_of_nonneg_left hm0.le hx ?_
    have := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (3 : ℝ) / 5 ≤ 1)
    rwa [Real.rpow_one] at this
  have h2 : (m : ℝ) * ((m : ℝ) / n) ^ ((3 : ℝ) / 2) = r ^ ((5 : ℝ) / 2) := by
    rw [hr, Real.div_rpow hm0.le hn0.le, Real.div_rpow hm0.le hx.le, ← Real.rpow_mul hn0.le,
      show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hm0, Real.rpow_one, mul_div_assoc]
    norm_num
  have h3 : r ^ ((5 : ℝ) / 2) ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
    rwa [Real.rpow_one] at this
  have h4 := mul_le_mul_of_nonneg_left (rpow_shift_le hm1 hn) hm0.le
  rw [mul_add]
  linarith

/-- Limit form of the second term: `(T - 8 H n²) / (n² / m) → 8H/3` whenever `m → ∞` and
`m = o(n^(3/5))`, along any filter. -/
theorem second_term_tendsto {ι : Type*} {l : Filter ι} {m n : ι → ℕ} (hle : ∀ i, m i ≤ n i)
    (hm : Tendsto m l atTop)
    (ho : Tendsto (fun i => (m i : ℝ) / (n i : ℝ) ^ ((3 : ℝ) / 5)) l (𝓝 0)) :
    Tendsto (fun i => ((tableTime (hle i) : ℝ) - 8 * H * (n i : ℝ) ^ 2) / ((n i : ℝ) ^ 2 / m i))
      l (𝓝 (8 * H / 3)) := by
  obtain ⟨C, hC, herr⟩ := uniform_remainder
  have hmR : Tendsto (fun i => (m i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hm
  have hcor : Tendsto (fun i => 16 * H / 3 * (3 * (m i : ℝ) + 2)⁻¹) l (𝓝 0) := by
    simpa using (((tendsto_mul_add_inv_atTop_nhds_zero 3 2 (by norm_num)).comp hmR).const_mul
      (16 * H / 3))
  have hev : ∀ᶠ i in l, 1 ≤ m i ∧ (m i : ℝ) ≤ (n i : ℝ) ^ ((3 : ℝ) / 5) := by
    filter_upwards [hm.eventually_ge_atTop 1, ho.eventually_lt_const one_pos] with i h1 h2
    have hn : (0 : ℝ) < n i := by exact_mod_cast h1.trans (hle i)
    exact ⟨h1, ((div_lt_one (by positivity)).mp h2).le⟩
  have herr0 : Tendsto (fun i => (m i : ℝ) * ((tableTime (hle i) : ℝ) / (n i : ℝ) ^ 2 -
      8 * H * (1 + 1 / (3 * (m i : ℝ) + 2)))) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using ho.const_mul (C * 4))
    filter_upwards [hev] with i hi
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (herr _ _ hi.1 hi.2) (Nat.cast_nonneg _)).trans ?_
    have := mul_le_mul_of_nonneg_left (mul_remainder_le hi.1 hi.2) hC.le
    linarith
  have hsum := (herr0.sub hcor).add_const (8 * H / 3)
  rw [sub_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with i hi
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast hi.1
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast one_le_of_range hi.1 hi.2
  field_simp
  ring

/-- **The second term.** For `m → ∞` with `m = o(n^(3/5))`,
`T = 8 H n² + (8H/3) n²/m + o(n²/m)`. -/
theorem second_term {ι : Type*} {l : Filter ι} {m n : ι → ℕ} (hle : ∀ i, m i ≤ n i)
    (hm : Tendsto m l atTop)
    (ho : (fun i => (m i : ℝ)) =o[l] fun i => (n i : ℝ) ^ ((3 : ℝ) / 5)) :
    (fun i => (tableTime (hle i) : ℝ) - (8 * H * (n i : ℝ) ^ 2 + 8 * H / 3 * ((n i : ℝ) ^ 2 / m i)))
      =o[l] fun i => (n i : ℝ) ^ 2 / m i := by
  have h := second_term_tendsto hle hm ho.tendsto_div_nhds_zero
  have hpos : ∀ᶠ i in l, 0 < (n i : ℝ) ^ 2 / m i := by
    filter_upwards [hm.eventually_ge_atTop 1] with i h1
    have hm0 : (0 : ℝ) < m i := by exact_mod_cast h1
    have hn0 : (0 : ℝ) < n i := by exact_mod_cast h1.trans (hle i)
    positivity
  refine (isLittleO_iff_tendsto' (hpos.mono fun i hi h0 => absurd h0 hi.ne')).mpr ?_
  have h' := h.sub_const (8 * H / 3)
  rw [sub_self] at h'
  refine h'.congr' (hpos.mono fun i hi => ?_)
  simp only
  rw [← sub_sub, sub_div _ (8 * H / 3 * _), mul_div_cancel_right₀ _ hi.ne']

/-! ### The three rows of the table (`paper/tables.tex`: 53–64) -/

/-- Row `m = 1`: `T = (48/5) H n² + O(n)`, with one constant for all `n ≥ 1`. -/
theorem row_one : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n),
    |(tableTime hn : ℝ) - 48 / 5 * H * (n : ℝ) ^ 2| ≤ C * n := by
  obtain ⟨C, hC, herr⟩ := uniform_remainder
  refine ⟨4 * C, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := herr 1 n le_rfl (by rw [Nat.cast_one]; exact Real.one_le_rpow hn1 (by norm_num))
  have h1 := rpow_shift_le (m := 1) le_rfl hn
  have h2 : (((1 : ℕ) : ℝ) / n) ^ ((3 : ℝ) / 2) ≤ 1 / n := by
    rw [Nat.cast_one]
    have := Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / n)
      ((div_le_one hn0).mpr hn1) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rwa [Real.rpow_one] at this
  have h3 := h.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ 4 * (1 / (n : ℝ)) by linarith) hC.le)
  have e : (tableTime hn : ℝ) - 48 / 5 * H * (n : ℝ) ^ 2 =
      ((tableTime hn : ℝ) / (n : ℝ) ^ 2 - 8 * H * (1 + 1 / (3 * ((1 : ℕ) : ℝ) + 2))) *
        (n : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
  field_simp

theorem floor_rpow_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) : ⌊(n : ℝ) ^ a⌋₊ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow ha.ne']
  · refine Nat.floor_le_of_le ?_
    have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) ha1
    rwa [Real.rpow_one] at this

theorem floor_sqrt_le (n : ℕ) : ⌊Real.sqrt n⌋₊ ≤ n := by
  rw [Real.sqrt_eq_rpow]; exact floor_rpow_le (by norm_num) (by norm_num) n

/-- Row `m = ⌊√n⌋`: `T = 8 H n² + (8H/3) n^(3/2) + O(n^(5/4))`, with one constant for all `n ≥ 1`. -/
theorem row_sqrt : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    |(tableTime (floor_sqrt_le n) : ℝ) -
      (8 * H * (n : ℝ) ^ 2 + 8 * H / 3 * (n : ℝ) ^ ((3 : ℝ) / 2))| ≤ C * (n : ℝ) ^ ((5 : ℝ) / 4) := by
  obtain ⟨C, hC, herr⟩ := uniform_remainder
  have hH : 0 < H := H_spec.1
  refine ⟨4 * C + 8 * H, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := Real.sqrt n with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hn1
  have hs0 : 0 < s := by linarith
  have hss : s * s = n := Real.mul_self_sqrt hn0.le
  set m : ℕ := ⌊s⌋₊ with hmdef
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hs1)
  have hms : (m : ℝ) ≤ s := Nat.floor_le hs0.le
  have hsm : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  have hsr : s = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hrange : (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := by
    refine hms.trans ?_
    rw [hsr]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h := herr m n hm1 hrange
  have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ 2 / s := by
    rw [hsr, ← Real.rpow_natCast, ← Real.rpow_sub hn0]; norm_num
  set X : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 4) with hX
  have hX54 : X * (n : ℝ) ^ 2 = (n : ℝ) ^ ((5 : ℝ) / 4) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num
  have hinv : 1 / (n : ℝ) ≤ X := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hpow : ((m : ℝ) / n) ^ ((3 : ℝ) / 2) ≤ X := by
    have e : (s / n) ^ ((3 : ℝ) / 2) = X := by
      have : s / n = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [hsr]; nth_rewrite 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn0]; norm_num
      rw [hX, this, ← Real.rpow_mul hn0.le, show -(1 : ℝ) / 2 * (3 / 2) = -3 / 4 by norm_num]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  have h1 : |(tableTime (floor_sqrt_le n) : ℝ) / (n : ℝ) ^ 2 -
      8 * H * (1 + 1 / (3 * (m : ℝ) + 2))| ≤ C * (4 * X) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith [rpow_shift_le hm1 hn]
  have h2 : |1 / (3 * (m : ℝ) + 2) - 1 / (3 * s)| ≤ 1 / n := by
    have hm0 : (0 : ℝ) < 3 * (m : ℝ) + 2 := by positivity
    rw [div_sub_div _ _ hm0.ne' (by positivity), abs_div, abs_of_pos (by positivity :
      (0 : ℝ) < (3 * (m : ℝ) + 2) * (3 * s)), div_le_div_iff₀ (by positivity) hn0]
    have hnum : |1 * (3 * s) - (3 * (m : ℝ) + 2) * 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hnum hn0.le
      _ ≤ 1 * ((3 * (m : ℝ) + 2) * (3 * s)) := by rw [← hss]; nlinarith
  have e : (tableTime (floor_sqrt_le n) : ℝ) -
      (8 * H * (n : ℝ) ^ 2 + 8 * H / 3 * (n : ℝ) ^ ((3 : ℝ) / 2)) =
      (((tableTime (floor_sqrt_le n) : ℝ) / (n : ℝ) ^ 2 - 8 * H * (1 + 1 / (3 * (m : ℝ) + 2))) +
        8 * H * (1 / (3 * (m : ℝ) + 2) - 1 / (3 * s))) * (n : ℝ) ^ 2 := by
    rw [h32]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  have h3 : |8 * H * (1 / (3 * (m : ℝ) + 2) - 1 / (3 * s))| ≤ 8 * H * X := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * H)]
    exact mul_le_mul_of_nonneg_left (h2.trans hinv) (by positivity)
  calc _ ≤ (C * (4 * X) + 8 * H * X) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h3)) (by positivity)
    _ = (4 * C + 8 * H) * (X * (n : ℝ) ^ 2) := by ring
    _ = _ := by rw [hX54]

theorem floor_three_quarters_le (n : ℕ) : ⌊(n : ℝ) ^ ((3 : ℝ) / 4)⌋₊ ≤ n :=
  floor_rpow_le (by norm_num) (by norm_num) n

/-- Row `m = ⌊n^(3/4)⌋`: `T = 8 H n² + o(n²)`. This width is outside the range of
`uniform_remainder`; the statement follows from the diffusion limit `StripSpeed.leading`. -/
theorem row_three_quarters :
    (fun n : ℕ => (tableTime (floor_three_quarters_le n) : ℝ) - 8 * H * (n : ℝ) ^ 2)
      =o[atTop] fun n : ℕ => (n : ℝ) ^ 2 := by
  let w : ℕ → ℕ := fun k => ⌊((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)⌋₊
  have hcast : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hw : Thin w := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hcast
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    simp only [Function.comp_apply]
    calc (w k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / ((k + 1 : ℕ) : ℝ) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
          nth_rewrite 2 [← Real.rpow_one ((k + 1 : ℕ) : ℝ)]
          rw [← Real.rpow_sub hk]; norm_num
  have hwtop : Tendsto w atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp hcast)
  have h1 := StripSpeed.leading w hw fun k => floor_three_quarters_le (k + 1)
  have h2 := (StripSpeed.coefficient_tendsto.comp hwtop).const_mul H
  have h3 : Tendsto (fun k : ℕ => (tableTime (floor_three_quarters_le (k + 1)) : ℝ) /
      ((k + 1 : ℕ) : ℝ) ^ 2 - 8 * H) atTop (𝓝 0) := by
    have h := (h1.add h2).sub_const (8 * H)
    rw [zero_add, show H * 8 - 8 * H = 0 by ring] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply]
    ring
  have h4 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ =>
    (tableTime (floor_three_quarters_le n) : ℝ) / (n : ℝ) ^ 2 - 8 * H) 1).mp h3
  refine (isLittleO_iff_tendsto' ?_).mpr (h4.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h0 (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp

/-- At `m = ⌊n^(3/4)⌋` the error term of `uniform_remainder`, relative to the correction `1/m`, is
unbounded, so that estimate would not resolve the second term (`paper/tables.tex`: 65). -/
theorem error_exceeds_correction :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) *
      (((⌊(n : ℝ) ^ ((3 : ℝ) / 4)⌋₊ : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2)) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ => 1 / 8 * (n : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set y : ℝ := (n : ℝ) ^ ((3 : ℝ) / 4) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by norm_num)
  have hf1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hy1)
  have hf2 := Nat.lt_floor_add_one y
  have hm : 1 / 2 * y ≤ (⌊y⌋₊ : ℝ) := by linarith
  have hq : 1 / 2 * (n : ℝ) ^ (-(1 : ℝ) / 4) ≤ ((⌊y⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) := by
    have e : (n : ℝ) ^ (-(1 : ℝ) / 4) = y / n := by
      rw [hy]; nth_rewrite 3 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn0]; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    calc 1 / 2 * (y / n) * ((n : ℝ) + 1) ≤ 1 / 2 * (y / n) * (2 * n) := by gcongr; linarith
      _ = y := by field_simp
      _ ≤ _ := hf2.le
  have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hz : 1 / 4 * (n : ℝ) ^ (-(3 : ℝ) / 8) ≤
      (((⌊y⌋₊ : ℝ) + 1) / ((n : ℝ) + 1)) ^ ((3 : ℝ) / 2) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hq (by norm_num))
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le,
      show -(1 : ℝ) / 4 * (3 / 2) = -3 / 8 by norm_num]
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  calc 1 / 8 * (n : ℝ) ^ ((3 : ℝ) / 8) = 1 / 2 * y * (1 / 4 * (n : ℝ) ^ (-(3 : ℝ) / 8)) := by
        rw [show (3 : ℝ) / 8 = 3 / 4 + -3 / 8 by norm_num, Real.rpow_add hn0, hy]; ring
    _ ≤ _ := mul_le_mul hm hz (by positivity) (by positivity)

end
end ReflectedFiber.Applications.StripThreshold
