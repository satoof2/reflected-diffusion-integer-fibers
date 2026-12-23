module

public import ReflectedFiber.Columns
public import ReflectedFiber.Spectrum.Gram
public import ReflectedFiber.Spectrum.Projection
public import ReflectedFiber.Spectrum.Transfer

/-! Independent steps in the discrete-to-continuous spectral limit. -/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- Every fixed spectral rank is eventually present. -/
theorem eventual_dimension (S : ScalingLimit F) (i : ℕ) :
    ∀ᶠ k in atTop, i < F.card k := by
  obtain ⟨c⟩ := Columns.nonempty_chart S
  let v := volume.real c.body
  have hv : 0 < v := c.volume_body_pos
  have hs : Tendsto (fun k => (F.scale k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp F.tendsto_scale
  filter_upwards [c.tendsto_card.eventually (lt_mem_nhds (show v / 2 < v by linarith)),
    hs.eventually (eventually_gt_atTop ((i : ℝ) / (v / 2)))] with k hk hscale
  have hp : (0 : ℝ) < (F.scale k : ℝ) := F.scale_cast_pos k
  have hlabel : (1 : ℝ) ≤ (c.labels k).card := by
    exact_mod_cast (c.labels_nonempty k).card_pos
  have hpow : (F.scale k : ℝ) ≤ (F.scale k : ℝ) ^ c.d := by
    have hbase : (1 : ℝ) ≤ (F.scale k : ℝ) := by exact_mod_cast F.scale_pos k
    simpa using (pow_le_pow_right₀ hbase c.d_pos : (F.scale k : ℝ) ^ 1 ≤ _)
  have hden : (F.scale k : ℝ) ≤ (c.labels k).card * (F.scale k : ℝ) ^ c.d := by
    exact hpow.trans (le_mul_of_one_le_left (by positivity) hlabel)
  have hdiv := (lt_div_iff₀ (hp.trans_le hden)).1 hk
  have hi : (i : ℝ) < (F.card k : ℝ) :=
    ((div_lt_iff₀ (half_pos hv)).1 hscale).trans_le
      ((mul_le_mul_of_nonneg_right hden (half_pos hv).le).trans
        (by simpa [FiberFamily.card, mul_comm] using hdiv.le))
  exact_mod_cast hi

/-- A bounded spectral window eventually selects exactly the same valid ranks on both sides.
The cutoff comes from divergence of the limiting spectrum. -/
theorem eventually_cluster_ranks {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (hconv : EigenvalueLimit (F := F) β) {a b : ℝ}
    (hab : ∀ i, β i ≠ a ∧ β i ≠ b) :
    ∃ N : ℕ, (∀ i, a < β i → β i < b → i < N) ∧
      ∀ᶠ k in atTop, N < F.card k ∧ ∀ i < F.card k,
        (a < F.eigenvalue k i ∧ F.eigenvalue k i < b) ↔ (a < β i ∧ β i < b) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hβ.eventually (eventually_gt_atTop b))
  refine ⟨N, fun i _ hi => lt_of_not_ge fun h => (hN i h).not_gt hi, ?_⟩
  have hcut := (hconv N).2.eventually (lt_mem_nhds (hN N le_rfl))
  have htest (i : Fin N) : ∀ᶠ k in atTop,
      (a < F.eigenvalue k i ∧ F.eigenvalue k i < b) ↔ (a < β i ∧ β i < b) := by
    have ht := (hconv i).2
    have ha : ∀ᶠ k in atTop, a < F.eigenvalue k i ↔ a < β i := by
      rcases (hab i).1.lt_or_gt with h | h
      · filter_upwards [ht.eventually (gt_mem_nhds h)] with k hk
        simp [h.not_gt, hk.not_gt]
      · filter_upwards [ht.eventually (lt_mem_nhds h)] with k hk
        simp [h, hk]
    have hb : ∀ᶠ k in atTop, F.eigenvalue k i < b ↔ β i < b := by
      rcases (hab i).2.lt_or_gt with h | h
      · filter_upwards [ht.eventually (gt_mem_nhds h)] with k hk
        simp [h, hk]
      · filter_upwards [ht.eventually (lt_mem_nhds h)] with k hk
        simp [h.not_gt, hk.not_gt]
    filter_upwards [ha, hb] with k ha hb
    rw [ha, hb]
  filter_upwards [(hconv N).1, hcut, Filter.eventually_all.2 htest] with k hk hcut ht
  refine ⟨hk, fun i hi => ?_⟩
  by_cases h : i < N
  · exact ht ⟨i, h⟩
  · have hle := Nat.le_of_not_lt h
    have hdisc := hcut.trans_le (F.eigenvalue_le_eigenvalue hle hi)
    simp [hdisc.not_gt, (hN i hle).not_gt]

/-- On moving state spaces, uniform convergence of finitely many uniformly bounded modes
implies uniform convergence of their projection sums in both endpoints. -/
theorem eventually_projection_sum {ι X : Type*} [Fintype ι] {Z : ℕ → Type*}
    (p : ∀ k, Z k → X) (u : ι → X → ℝ) (v : ∀ k, ι → Z k → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hu : ∀ k j z, |u j (p k z)| ≤ M)
    (hv : ∀ δ > 0, ∀ᶠ k in atTop, ∀ j z, |v k j z - u j (p k z)| < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z w, |(∑ j, v k j z * v k j w) -
      ∑ j, u j (p k z) * u j (p k w)| < ε := by
  let B : ℝ := 2 * M + 1
  let C : ℝ := (Fintype.card ι : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 (ε / (C * B))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos hC hB))
  filter_upwards [hv δ hδ] with k hk z w
  rw [← Finset.sum_sub_distrib]
  have hterm (j : ι) : |v k j z * v k j w - u j (p k z) * u j (p k w)| ≤ δ * B := by
    have hw : |v k j w| ≤ M + 1 := by
      calc
        _ = |(v k j w - u j (p k w)) + u j (p k w)| := by ring_nf
        _ ≤ |v k j w - u j (p k w)| + |u j (p k w)| :=
          abs_add_le (v k j w - u j (p k w)) (u j (p k w))
        _ ≤ M + 1 := by
          simpa only [add_comm M 1] using
            add_le_add ((hk j w).le.trans (min_le_left _ _)) (hu k j w)
    calc
      _ = |(v k j z - u j (p k z)) * v k j w +
            u j (p k z) * (v k j w - u j (p k w))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ δ * (M + 1) + M * δ := by
        rw [abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (hk j z).le hw (abs_nonneg _) hδ.le)
          (mul_le_mul (hu k j z) (hk j w).le (abs_nonneg _) hM)
      _ = δ * B := by dsimp [B]; ring
  calc
    _ ≤ ∑ j, |v k j z * v k j w - u j (p k z) * u j (p k w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, δ * B := Finset.sum_le_sum fun j _ => hterm j
    _ = (Fintype.card ι : ℝ) * (δ * B) := by simp
    _ < C * (δ * B) := by
      apply mul_lt_mul_of_pos_right _ (mul_pos hδ hB)
      dsimp [C]
      linarith
    _ ≤ ε := by
      have h := (le_div_iff₀ (mul_pos hC hB)).1 (min_le_right 1 (ε / (C * B)))
      convert h using 1
      ring

/-- A change of frame with orthonormal columns preserves the projection sum. -/
theorem projection_sum_eq_of_orthogonal {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (O : κ → ι → ℝ) (u : ι → X → ℝ)
    (hO : ∀ i j, ∑ l, O l i * O l j = if i = j then 1 else 0) (x y : X) :
    (∑ l, (∑ i, O l i * u i x) * (∑ j, O l j * u j y)) = ∑ i, u i x * u i y := by
  calc
    _ = ∑ l, ∑ i, ∑ j, (O l i * O l j) * (u i x * u j y) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (∑ l, O l i * O l j) * (u i x * u j y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = _ := by simp [hO, ite_mul]

/-- At time one, a uniform heat-kernel error controls the error after testing against any
discrete function by its mean absolute value. The kernel limit is an explicit input from 14. -/
theorem eventually_heat_test_error (S : ScalingLimit F) {q : ℝ → S.V → S.V → ℝ}
    (hq : KernelLimit S q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (z : F.State k) (f : F.State k → ℝ),
      |(F.card k : ℝ)⁻¹ * (∑ w, F.density k (F.clock k 1) z w * f w) -
        (F.card k : ℝ)⁻¹ * (∑ w, q 1 (S.pos k z) (S.pos k w) * f w)| ≤
        ε * ((F.card k : ℝ)⁻¹ * ∑ w, |f w|) := by
  filter_upwards [hq 1 zero_lt_one ε hε] with k hk z f
  have hm : 0 ≤ (F.card k : ℝ)⁻¹ := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hm, ← Finset.sum_sub_distrib]
  rw [mul_left_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hk 1 le_rfl z w).le (abs_nonneg _)

end ReflectedFiber.Spectrum
