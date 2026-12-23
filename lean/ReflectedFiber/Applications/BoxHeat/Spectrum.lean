import ReflectedFiber.Applications.BoxHeat.Kernel
import ReflectedFiber.Spectrum.Cluster.Effective

/-!
# The first positive eigenvalue of a box

`paper/special.tex`: "The first positive eigenvalue is `π² / (4 d max a_i²)`". The second largest
eigenvalue of the walk is the eigenvalue of a product of cosines by completeness, and hence that of
a first cosine in one direction. Theorem C transfers the limit to the diffusion.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter Matrix Set Topology
open scoped Real

variable {d : ℕ} [NeZero d] (B : Boxes d)

theorem gap_mono {N m m' : ℕ} (h : m ≤ m') (h' : m' ≤ N) : gap N m ≤ gap N m' := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have h1 : (m : ℝ) * π / (N + 1) ≤ m' * π / (N + 1) := by gcongr
  have h2 : (m' : ℝ) * π / (N + 1) ≤ π := by
    rw [div_le_iff₀ hN, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h'.trans (Nat.le_succ N)) Real.pi_pos.le
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h2 h1
  unfold gap
  linarith

theorem gap_one_pos {N : ℕ} (h : 1 ≤ N) : 0 < gap N 1 :=
  lt_of_lt_of_le (by positivity) (le_gap h)

/-- Pairing with an eigenfunction: the walk is symmetric. -/
theorem sum_mul_mode {k : ℕ} {θ : ℝ} {f : B.family.State k → ℝ} (hf : B.family.P k *ᵥ f = θ • f)
    (m : Fin d → ℕ) :
    θ * ∑ z, f z * mode B k m z = rate (B.width k) m * ∑ z, f z * mode B k m z := by
  have hs : (B.family.P k)ᵀ = B.family.P k := by
    ext z w
    exact (data d).P_comm w z
  have h := dotProduct_mulVec f (B.family.P k) (mode B k m)
  rw [P_mode, ← hs, vecMul_transpose, hf, dotProduct_smul, smul_dotProduct] at h
  exact h.symm

/-- Every eigenvalue belongs to a product of cosines. -/
theorem exists_mode {k : ℕ} {θ : ℝ} {f : B.family.State k → ℝ} (hf : B.family.P k *ᵥ f = θ • f)
    (h0 : f ≠ 0) (hs : ∑ z, f z = 0) :
    ∃ m ∈ freqs (B.width k), m ≠ 0 ∧ θ = rate (B.width k) m := by
  by_contra hn
  push Not at hn
  have hz (m) (hm : m ∈ freqs (B.width k)) : ∑ z, f z * mode B k m z = 0 := by
    by_cases h : m = 0
    · subst h
      simpa [mode] using hs
    · have := sum_mul_mode B hf m
      rw [← sub_eq_zero, ← sub_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hn m hm h))
  refine h0 (funext fun w => ?_)
  have h : ∑ z, f z * ∑ m ∈ freqs (B.width k), (∏ i, wt (m i)) * (mode B k m z * mode B k m w) =
      f w * B.family.card k := by
    simp [sum_mode]
  have h2 : ∑ z, f z * ∑ m ∈ freqs (B.width k), (∏ i, wt (m i)) * (mode B k m z * mode B k m w) =
      ∑ m ∈ freqs (B.width k), (∏ i, wt (m i)) * mode B k m w * ∑ z, f z * mode B k m z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => by ring
  rw [h2, Finset.sum_eq_zero fun m hm => by rw [hz m hm, mul_zero]] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (Nat.cast_ne_zero.2 (B.family.card_pos k).ne')

omit [NeZero d] in
theorem rate_single (n : Fin d → ℕ) (j : Fin d) :
    rate n (Pi.single j 1) = 1 - 1 / d * gap (n j) 1 := by
  rw [rate, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]

theorem mode_single_pos (k : ℕ) (j : Fin d) (hj : 1 ≤ B.width k j) :
    0 < mode B k (Pi.single j 1) (state B k 0) := by
  refine Finset.prod_pos fun i _ => ?_
  rw [state_lo]
  rcases eq_or_ne i j with rfl | hi
  · rw [Pi.single_eq_same, wave]
    have hN : (1 : ℝ) ≤ B.width k i := by exact_mod_cast hj
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · exact (neg_neg_of_pos (by positivity)).trans_le (by positivity)
    · simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, Int.cast_zero, zero_add, Nat.cast_one,
        one_mul]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
  · rw [Pi.single_eq_of_ne hi, wave_zero]
    exact one_pos

/-- The gap of the walk lies between the first gaps of the directions. -/
theorem theta_bounds {k : ℕ} {j : Fin d} (hj : 1 ≤ B.width k j) :
    1 - Precision.theta B.family k ≤ 1 / d * gap (B.width k j) 1 ∧
      ∃ i, 1 ≤ B.width k i ∧ 1 / d * gap (B.width k i) 1 ≤ 1 - Precision.theta B.family k := by
  have hd := d_pos (d := d)
  have hc : 1 < B.family.card k := by
    have h : 1 < (B.family.card k : ℝ) := by
      rw [card_eq]
      have h1 : (1 : ℝ) < (B.width k j : ℝ) + 1 := by
        have : (1 : ℝ) ≤ B.width k j := by exact_mod_cast hj
        linarith
      refine h1.trans_le ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      refine le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun i _ => ?_)
      have : (0 : ℝ) ≤ B.width k i := by positivity
      linarith
    exact_mod_cast h
  obtain ⟨hθ, -, ⟨f, hf, hs, h0⟩, hb⟩ := Precision.gap hc
  constructor
  · let m : Fin d → ℕ := Pi.single j 1
    have hg := gap_one_pos hj
    have hr1 : rate (B.width k) m < 1 := by
      rw [rate_single]
      have : 0 < 1 / (d : ℝ) * gap (B.width k j) 1 := by positivity
      linarith
    have hsum : ∑ z, mode B k m z = 0 := by
      have h := sum_mul_mode B (θ := 1) (f := 1) (k := k)
        (by rw [Precision.P_mulVec_one, one_smul]) m
      simp only [Pi.one_apply, one_mul] at h
      rw [← sub_eq_zero, ← one_sub_mul] at h
      exact (mul_eq_zero.1 h).resolve_left (by linarith)
    have hb := hb _ hsum
    rw [P_mode] at hb
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at hb
    have hpos : 0 < ∑ z, mode B k m z ^ 2 :=
      (pow_pos (mode_single_pos B k j hj) 2).trans_le (Finset.single_le_sum
        (f := fun z => mode B k m z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ _))
    have h := abs_le_of_sq_le_sq (le_of_mul_le_mul_right hb hpos) hθ
    have h2 := (abs_le.1 h).2
    rw [rate_single] at h2
    linarith
  · obtain ⟨m, hm, hm0, he⟩ := exists_mode B hf h0 hs
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hm0
    have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 hi
    have h2 := mem_freqs.1 hm i
    refine ⟨i, h1.trans h2, ?_⟩
    rw [he, rate, sub_sub_cancel]
    refine mul_le_mul_of_nonneg_left ((gap_mono h1 h2).trans ?_) (by positivity)
    exact Finset.single_le_sum (f := fun i => gap (B.width k i) (m i))
      (fun j _ => gap_nonneg _ _) (Finset.mem_univ i)

/-- **The rescaled spectral gap of the walk** tends to `π² / (4 d a_j²)`, where `a_j` is the largest
side. -/
theorem tendsto_eigenvalue {j : Fin d} (hj : ∀ i, B.a i ≤ B.a j) :
    Tendsto (fun k => B.family.eigenvalue k 1) atTop (𝓝 (π ^ 2 / (4 * d * B.a j ^ 2))) := by
  have hd := d_pos (d := d)
  have ha : 0 < B.a j := B.exists_pos.elim fun i hi => hi.trans_le (hj i)
  have hlim {i : Fin d} (hi : 0 < B.a i) :
      Tendsto (fun k => (B.scale k : ℝ) ^ 2 * (1 / d * gap (B.width k i) 1)) atTop
        (𝓝 (π ^ 2 / (4 * d * B.a i ^ 2))) := by
    have h := (tendsto_gap (scale_pos' B) hi (tendsto_width_succ B i) (tendsto_scale' B) 1).const_mul
      (1 / (d : ℝ))
    rw [show 1 / (d : ℝ) * ((1 : ℕ) * π / (2 * B.a i)) ^ 2 = π ^ 2 / (4 * d * B.a i ^ 2) by
      push_cast; field_simp; ring] at h
    exact h.congr fun k => by ring
  have hw : ∀ᶠ k in atTop, 1 ≤ B.width k j := by
    have := eventually_mem_freqs B (m := Pi.single j 1) fun i hi =>
      Pi.single_eq_of_ne (by rintro rfl; exact ha.ne' hi) _
    filter_upwards [this] with k hk
    simpa using mem_freqs.1 hk j
  have he (k : ℕ) : B.family.eigenvalue k 1 =
      (B.scale k : ℝ) ^ 2 * (1 - Precision.theta B.family k) := by
    have hL := scale_pos' B k
    have hL' : (B.family.scale k : ℝ) = B.scale k := rfl
    rw [Precision.theta, sub_sub_cancel, hL', mul_div_cancel₀ _ (by positivity)]
  simp only [he]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- every direction with at least two states has an eventually larger gap
    have hev : ∀ i, ∀ᶠ k in atTop, 1 ≤ B.width k i →
        c < (B.scale k : ℝ) ^ 2 * (1 / d * gap (B.width k i) 1) := by
      intro i
      by_cases hi : 0 < B.a i
      · have h1 : π ^ 2 / (4 * d * B.a j ^ 2) ≤ π ^ 2 / (4 * d * B.a i ^ 2) := by
          have := hj i
          gcongr
        filter_upwards [(hlim hi).eventually_const_lt (hc.trans_le h1)] with k hk _ using hk
      · have h1 : Tendsto (fun k => (B.scale k : ℝ) / ((B.width k i : ℝ) + 1)) atTop atTop := by
          have h := tendsto_width_succ B i
          rw [eq_zero_of_not_pos B hi] at h
          have h' : Tendsto (fun k => ((B.width k i : ℝ) + 1) / B.scale k) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun k => by
              have := scale_pos' B k
              simp only [mem_Ioi]; positivity⟩
          exact (tendsto_inv_nhdsGT_zero.comp h').congr fun k => inv_div _ _
        have h2 := ((tendsto_pow_atTop two_ne_zero).comp h1).const_mul_atTop
          (show 0 < 1 / (d : ℝ) by positivity)
        filter_upwards [h2.eventually_gt_atTop c] with k hk hk1
        refine hk.trans_le ?_
        have h3 := le_gap hk1
        rw [Nat.cast_one] at h3
        calc
          _ = (B.scale k : ℝ) ^ 2 * (1 / d * (1 / ((B.width k i : ℝ) + 1)) ^ 2) := by
            simp only [Function.comp_apply]; field_simp
          _ ≤ _ := by gcongr
    filter_upwards [eventually_all.2 hev, hw] with k hk hk1
    obtain ⟨-, i, hi, h⟩ := theta_bounds B hk1
    exact (hk i hi).trans_le (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  · filter_upwards [(hlim ha).eventually_lt_const hc, hw] with k hk hk1
    exact (mul_le_mul_of_nonneg_left (theta_bounds B hk1).1 (sq_nonneg _)).trans_lt hk

/-- **The first positive eigenvalue of the box** is `π² / (4 d max a_i²)`. -/
theorem first_eigenvalue {β : ℕ → ℝ} {u : ℕ → B.limit.V → ℝ}
    (hs : Body.IsSpectrum B.limit.body (coeff B) β u) {j : Fin d} (hj : ∀ i, B.a i ≤ B.a j) :
    β 1 = π ^ 2 / (4 * d * B.a j ^ 2) := by
  obtain ⟨φ, hφ, ⟨Λ⟩⟩ := Cell.subsequenceExists B.family
  have h := (Spectrum.spectral (B.subseq φ hφ).limit Λ (effective (B.subseq φ hφ) Λ) β u hs).1 1
  exact tendsto_nhds_unique h ((tendsto_eigenvalue B hj).comp hφ.tendsto_atTop)

end ReflectedFiber.Applications.BoxHeat
