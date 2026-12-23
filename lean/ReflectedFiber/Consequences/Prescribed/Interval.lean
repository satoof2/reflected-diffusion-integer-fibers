import ReflectedFiber.Precision
import ReflectedFiber.Profile
import ReflectedFiber.Test.Core

/-!
# The half-lazy walk on an interval

The family `x + y = L` of `Test.Core`, with `L = k + 1` at the index `k`. Its walk is the half-lazy
reflecting walk on the `L + 1` points `0, …, L`. This file contains the exact computations behind the
counterexample of `Prescribed.Midpoint`.

* `P_mulVec_mode`: the first cosine is an eigenfunction, with eigenvalue `lam k`.
* `theta_le_lam`: `lam k` bounds the second largest eigenvalue (it is equal to it).
* `center_tv`: for odd `L = 2 M + 1` the average of the laws from the two central states has the
  distance to equilibrium of the walk on `0, …, M` started at an endpoint.
-/

open Filter Set Topology Matrix

namespace ReflectedFiber.Prescribed

open Test

/-! ### Coordinates -/

/-- The coordinate of a state. -/
def idx {k : ℕ} (z : segFamily.State k) : ℤ := z.1 0

/-- The state with coordinate `i`. -/
def st (k i : ℕ) (h : i ≤ k + 1) : segFamily.State k := segState (k + 1) i h

@[simp] theorem idx_st (k i : ℕ) (h : i ≤ k + 1) : idx (st k i h) = i := by
  simp [idx, st, segState]

theorem exists_st {k : ℕ} (z : segFamily.State k) : ∃ i, ∃ h : i ≤ k + 1, z = st k i h :=
  exists_segState (L := k + 1) z

theorem idx_nonneg {k : ℕ} (z : segFamily.State k) : 0 ≤ idx z := by
  obtain ⟨i, h, rfl⟩ := exists_st z
  simp

theorem idx_le {k : ℕ} (z : segFamily.State k) : idx z ≤ k + 1 := by
  obtain ⟨i, h, rfl⟩ := exists_st z
  rw [idx_st]
  exact_mod_cast h

/-- The extension of a function on the states to all integers, constant outside the interval. -/
def ext {k : ℕ} (f : segFamily.State k → ℝ) (i : ℤ) : ℝ :=
  f (st k (min i.toNat (k + 1)) (min_le_right _ _))

theorem ext_idx {k : ℕ} (f : segFamily.State k → ℝ) (z : segFamily.State k) :
    ext f (idx z) = f z := by
  obtain ⟨i, h, rfl⟩ := exists_st z
  simp [ext, h]

theorem ext_natCast {k : ℕ} (f : segFamily.State k → ℝ) {i : ℕ} (h : i ≤ k + 1) :
    ext f i = f (st k i h) := by
  simp [ext, h]

theorem ext_left {k : ℕ} (f : segFamily.State k → ℝ) : ext f (-1) = ext f 0 := by simp [ext]

theorem ext_right {k : ℕ} (f : segFamily.State k → ℝ) : ext f (k + 2) = ext f (k + 1) := by
  have h1 : ((k : ℤ) + 2).toNat = k + 2 := by omega
  have h2 : ((k : ℤ) + 1).toNat = k + 1 := by omega
  simp [ext, h1, h2]

theorem sum_state {k : ℕ} (H : ℤ → ℝ) :
    ∑ z : segFamily.State k, H (idx z) = ∑ i ∈ Finset.range (k + 2), H i := by
  rw [Finset.sum_range]
  refine (Function.Bijective.sum_comp (e := fun i : Fin (k + 2) => st k i (by omega)) ⟨?_, ?_⟩
    fun z => H (idx z)).symm.trans ?_
  · intro i j h
    have := congrArg idx h
    simp only [idx_st] at this
    exact Fin.ext (by exact_mod_cast this)
  · intro z
    obtain ⟨i, h, rfl⟩ := exists_st z
    exact ⟨⟨i, by omega⟩, rfl⟩
  · simp

theorem card_seg (k : ℕ) : segFamily.card k = k + 2 := by
  have h := sum_state (k := k) fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at h
  exact_mod_cast h

/-! ### One step -/

theorem seg_prob : segData.prob = 1 / 4 := by simp [MoveData.prob, MoveData.s, segData]

/-- One step on a function extended by reflection at both ends. -/
theorem P_mulVec {k : ℕ} {G : ℤ → ℝ} (h0 : G (-1) = G 0) (h1 : G (k + 2) = G (k + 1))
    (z : segFamily.State k) : (segFamily.P k *ᵥ fun w => G (idx w)) z =
      1 / 2 * G (idx z) + 1 / 4 * (G (idx z + 1) + G (idx z - 1)) := by
  have e1 : G (idx (segData.step z ![1, -1])) = G (idx z + 1) := by
    unfold MoveData.step
    split_ifs with h
    · simp [idx]
    · have h2 : idx z = k + 1 := by
        by_contra hne
        refine h ((mem_seg (L := k + 1)).2 ?_)
        have h3 := (mem_seg (L := k + 1)).1 z.2
        have h4 := idx_le z
        simp only [idx] at hne h4
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast at h3 ⊢
        omega
      rw [h2, ← h1]
      congr 1
  have e2 : G (idx (segData.step z (-![1, -1]))) = G (idx z - 1) := by
    unfold MoveData.step
    split_ifs with h
    · simp [idx, sub_eq_add_neg]
    · have h2 : idx z = 0 := by
        by_contra hne
        refine h ((mem_seg (L := k + 1)).2 ?_)
        have h3 := (mem_seg (L := k + 1)).1 z.2
        simp only [idx] at hne
        simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast at h3 ⊢
        omega
      rw [h2, ← h0]
      rfl
  have hm : segData.moves = {![1, -1]} := rfl
  simp only [mulVec, dotProduct, FiberFamily.P, MoveData.P, hm, Finset.sum_singleton, seg_prob,
    add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, e1, e2]

/-! ### The first cosine -/

/-- The eigenvalue of the first cosine. -/
noncomputable def lam (k : ℕ) : ℝ := 1 / 2 + 1 / 2 * Real.cos (Real.pi / (k + 2))

/-- The first cosine `cos (π (i + 1/2) / (L + 1))`. -/
noncomputable def mode (k : ℕ) (i : ℤ) : ℝ := Real.cos (Real.pi * (2 * i + 1) / (2 * (k + 2)))

theorem P_mulVec_mode (k : ℕ) : segFamily.P k *ᵥ (fun w => mode k (idx w)) =
    lam k • fun w => mode k (idx w) := by
  have hN : (k : ℝ) + 2 ≠ 0 := by positivity
  ext z
  rw [P_mulVec]
  · set i := idx z
    have e1 : mode k (i + 1) = Real.cos (Real.pi * (2 * i + 1) / (2 * (k + 2)) +
        Real.pi / (k + 2)) := by
      unfold mode; congr 1; push_cast; field_simp; ring
    have e2 : mode k (i - 1) = Real.cos (Real.pi * (2 * i + 1) / (2 * (k + 2)) -
        Real.pi / (k + 2)) := by
      unfold mode; congr 1; push_cast; field_simp; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, Pi.smul_apply, smul_eq_mul, lam]
    unfold mode
    ring
  · unfold mode
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring
  · unfold mode
    rw [← Real.cos_neg, ← Real.cos_add_two_pi]
    congr 1
    push_cast
    field_simp
    ring

theorem half_le_lam (k : ℕ) : 1 / 2 ≤ lam k := by
  have h : 0 ≤ Real.cos (Real.pi / (k + 2)) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have := Real.pi_pos
      have h2 : 0 ≤ Real.pi / ((k : ℝ) + 2) := by positivity
      linarith
    · exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith [k.cast_nonneg (α := ℝ)])
  unfold lam
  linarith

theorem lam_lt_one (k : ℕ) : lam k < 1 := by
  have h : Real.cos (Real.pi / (k + 2)) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (by linarith [k.cast_nonneg (α := ℝ)])) (by positivity)
  rw [Real.cos_zero] at h
  unfold lam
  linarith

/-- **Testing the distance with an eigenfunction**, for any walk and any start. -/
theorem abs_eigen_le_tv {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {k : ℕ}
    {f : F.State k → ℝ} {μ : ℝ} (hf : F.P k *ᵥ f = μ • f) (hμ : μ ≠ 1) (hb : ∀ z, |f z| ≤ 1)
    (i : ℕ) (z : F.State k) : |μ| ^ i * |f z| ≤ 2 * F.tv k i z := by
  have hsum : ∑ w, f w = 0 := by
    have h1 : ∑ z, (F.P k *ᵥ f) z = ∑ w, f w := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul, Profile.sum_P_col, one_mul]
    rw [hf] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
    have h2 : (μ - 1) * ∑ w, f w = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hμ)
  have hpow : ∀ i : ℕ, (F.P k ^ i) *ᵥ f = μ ^ i • f := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mulVec_mulVec, hf, mulVec_smul, ih, smul_smul, pow_succ']
  have e : μ ^ i * f z = ∑ w, ((F.P k ^ i) z w - (F.card k : ℝ)⁻¹) * f w := by
    have h2 := congrFun (hpow i) z
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero, h2]
  rw [← abs_pow, ← abs_mul, e, FiberFamily.tv, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb w)

/-! ### The spectral gap -/

/-- The first Dirichlet mode of the increments. -/
noncomputable def bump (k : ℕ) (i : ℤ) : ℝ := Real.sin (Real.pi * i / (k + 2))

theorem bump_step (k : ℕ) (i : ℤ) :
    1 / 2 * bump k i + 1 / 4 * (bump k (i + 1) + bump k (i - 1)) = lam k * bump k i := by
  have e1 : bump k (i + 1) = Real.sin (Real.pi * i / (k + 2) + Real.pi / (k + 2)) := by
    unfold bump; congr 1; push_cast; ring
  have e2 : bump k (i - 1) = Real.sin (Real.pi * i / (k + 2) - Real.pi / (k + 2)) := by
    unfold bump; congr 1; push_cast; ring
  rw [e1, e2, Real.sin_add, Real.sin_sub, lam]
  unfold bump
  ring

theorem bump_pos {k : ℕ} {i : ℤ} (h0 : 0 < i) (h1 : i < k + 2) : 0 < bump k i := by
  have h2 : (0 : ℝ) < i := by exact_mod_cast h0
  have h3 : (i : ℝ) < k + 2 := by exact_mod_cast h1
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left h3 Real.pi_pos

/-- **The second largest eigenvalue is at most that of the first cosine.** The increments of an
eigenfunction solve the walk killed at both ends. Compare them with its positive eigenfunction at
the point where the quotient is largest. -/
theorem theta_le_lam (k : ℕ) : Precision.theta segFamily k ≤ lam k := by
  have hcard : 1 < segFamily.card k := by rw [card_seg]; omega
  obtain ⟨-, -, ⟨f, hf, hsum, hne⟩, -⟩ := Precision.gap hcard
  set θ := Precision.theta segFamily k
  set V := ext f with hV
  -- the eigenvalue equation in coordinates
  have hstep : ∀ i : ℤ, 0 ≤ i → i ≤ k + 1 →
      θ * V i = 1 / 2 * V i + 1 / 4 * (V (i + 1) + V (i - 1)) := by
    intro i h0 h1
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hj : j ≤ k + 1 := by exact_mod_cast h1
    have h2 := P_mulVec (ext_left f) (ext_right f) (st k j hj)
    have h3 : (fun w => ext f (idx w)) = f := funext (ext_idx f)
    rw [h3, hf, Pi.smul_apply, smul_eq_mul, idx_st, ← ext_natCast f hj] at h2
    exact h2
  set g : ℤ → ℝ := fun i => V i - V (i - 1) with hg
  have hg0 : g 0 = 0 := sub_eq_zero.2 (ext_left f).symm
  have hg1 : g (k + 2) = 0 := by
    have h := ext_right f
    simp only [hg]
    rw [show (k : ℤ) + 2 - 1 = k + 1 by ring]
    exact sub_eq_zero.2 h
  have hgstep : ∀ i : ℤ, 0 < i → i < k + 2 →
      θ * g i = 1 / 2 * g i + 1 / 4 * (g (i + 1) + g (i - 1)) := by
    intro i h0 h1
    have h2 := hstep i h0.le (by omega)
    have h3 := hstep (i - 1) (by omega) (by omega)
    simp only [hg]
    rw [show i + 1 - 1 = i by ring]
    rw [show i - 1 + 1 = i by ring] at h3
    linarith
  -- the largest quotient
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc (1 : ℤ) (k + 1)).exists_max_image
    (fun i => |g i| / bump k i) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  obtain ⟨hj0, hj1⟩ := Finset.mem_Icc.1 hj
  set M := |g j| / bump k j with hM
  have hbj : 0 < bump k j := bump_pos (by omega) (by omega)
  have hM0 : 0 ≤ M := div_nonneg (abs_nonneg _) hbj.le
  have hle : ∀ i : ℤ, 0 ≤ i → i ≤ k + 2 → |g i| ≤ M * bump k i := by
    intro i h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp [hg0, bump]
    rcases h1.eq_or_lt with rfl | h1
    · have : bump k (k + 2) = 0 := by
        unfold bump
        push_cast
        rw [mul_div_cancel_right₀ _ (by positivity), Real.sin_pi]
      rw [hg1, this]
      simp
    · exact (div_le_iff₀ (bump_pos h0 h1)).1 (hmax i (Finset.mem_Icc.2 ⟨h0, by omega⟩))
  have hMpos : 0 < M := by
    refine hM0.lt_of_ne' fun h => hne ?_
    have hconst : ∀ i : ℕ, i ≤ k + 1 → V i = V 0 := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have h2 := hle ((i : ℤ) + 1) (by omega) (by omega)
        rw [h, zero_mul] at h2
        have h3 := abs_eq_zero.1 (h2.antisymm (abs_nonneg _))
        simp only [hg, add_sub_cancel_right] at h3
        push_cast
        rw [← ih (by omega)]
        linarith
    have h2 : ∀ z, f z = V 0 := fun z => by
      obtain ⟨i, hi, rfl⟩ := exists_st z
      rw [← hconst i hi, hV, ext_natCast f hi]
    have h3 : (segFamily.card k : ℝ) * V 0 = 0 := by
      rw [← hsum, Finset.sum_congr rfl fun z _ => h2 z, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rfl
    have h4 : V 0 = 0 := (mul_eq_zero.1 h3).resolve_left
      (Nat.cast_ne_zero.2 (segFamily.card_pos k).ne')
    funext z
    rw [h2 z, h4]
    rfl
  have hgj : |g j| = M * bump k j := (div_mul_cancel₀ _ hbj.ne').symm
  have hfin : θ * |g j| ≤ lam k * |g j| := by
    calc θ * |g j| ≤ |θ * g j| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_abs_self θ) (abs_nonneg _)
      _ ≤ 1 / 2 * |g j| + 1 / 4 * (|g (j + 1)| + |g (j - 1)|) := by
          rw [hgstep j (by omega) (by omega)]
          have h1 := abs_add_le (1 / 2 * g j) (1 / 4 * (g (j + 1) + g (j - 1)))
          have h2 := abs_add_le (g (j + 1)) (g (j - 1))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
          linarith
      _ ≤ 1 / 2 * (M * bump k j) + 1 / 4 * (M * bump k (j + 1) + M * bump k (j - 1)) := by
          have h1 := hle (j + 1) (by omega) (by omega)
          have h2 := hle (j - 1) (by omega) (by omega)
          rw [hgj]
          linarith
      _ = M * (1 / 2 * bump k j + 1 / 4 * (bump k (j + 1) + bump k (j - 1))) := by ring
      _ = lam k * |g j| := by rw [bump_step, hgj]; ring
  exact le_of_mul_le_mul_right hfin (by rw [hgj]; exact mul_pos hMpos hbj)

/-! ### Folding at the center -/

/-- The reflection of `0, …, 2 r + 3` onto `0, …, r + 1`, which sends both central points to `0`. -/
def fold (r : ℕ) (i : ℤ) : ℤ := if (r : ℤ) + 2 ≤ i then i - (r + 2) else r + 1 - i

/-- The folded walk is the walk on the half interval. -/
theorem P_mulVec_fold (r : ℕ) (h : segFamily.State r → ℝ) :
    segFamily.P (2 * r + 2) *ᵥ (fun w => ext h (fold r (idx w))) =
      fun w => ext (segFamily.P r *ᵥ h) (fold r (idx w)) := by
  have hl := ext_left h
  have hr := ext_right h
  funext z
  have hz0 := idx_nonneg z
  have hz1 := idx_le z
  push_cast at hz1
  rw [P_mulVec (G := fun i => ext h (fold r i))]
  · set i := idx z
    have hsmall : ∀ j : ℤ, 0 ≤ j → j ≤ r + 1 → ext (segFamily.P r *ᵥ h) j =
        1 / 2 * ext h j + 1 / 4 * (ext h (j + 1) + ext h (j - 1)) := by
      intro j h0 h1
      obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have ha : a ≤ r + 1 := by exact_mod_cast h1
      have h2 := P_mulVec hl hr (st r a ha)
      have h3 : (fun w => ext h (idx w)) = h := funext (ext_idx h)
      rw [h3, idx_st] at h2
      exact (ext_natCast _ ha).trans h2
    rcases lt_trichotomy i ((r : ℤ) + 1) with h1 | h1 | h1
    · have e0 : fold r i = r + 1 - i := ite_eq_right (by omega)
      have e1 : fold r (i + 1) = r + 1 - i - 1 := by
        rw [fold, ite_eq_right (by omega)]; ring
      have e2 : fold r (i - 1) = r + 1 - i + 1 := by
        rw [fold, ite_eq_right (by omega)]; ring
      simp only [e0, e1, e2]
      rw [hsmall _ (by omega) (by omega)]
      ring
    · have e0 : fold r i = 0 := by rw [fold, ite_eq_right (by omega)]; omega
      have e1 : fold r (i + 1) = 0 := by rw [fold, ite_eq_left (by omega)]; omega
      have e2 : fold r (i - 1) = 0 + 1 := by rw [fold, ite_eq_right (by omega)]; omega
      simp only [e0, e1, e2]
      rw [hsmall 0 le_rfl (by omega), zero_sub, hl]
      ring
    · have e0 : fold r i = i - (r + 2) := ite_eq_left (by omega)
      have e1 : fold r (i + 1) = i - (r + 2) + 1 := by
        rw [fold, ite_eq_left (by omega)]; ring
      simp only [e0, e1]
      rw [hsmall _ (by omega) (by omega)]
      rcases (show (r : ℤ) + 2 ≤ i by omega).eq_or_lt with h2 | h2
      · have e2 : fold r (i - 1) = 0 := by rw [fold, ite_eq_right (by omega)]; omega
        have e3 : i - (r + 2) - 1 = -1 := by omega
        rw [e2, e3, hl]
      · have e2 : fold r (i - 1) = i - (r + 2) - 1 := by
          rw [fold, ite_eq_left (by omega)]; ring
        rw [e2]
  · have e1 : fold r (-1) = r + 2 := by rw [fold, ite_eq_right (by omega)]; ring
    have e2 : fold r 0 = r + 1 := by rw [fold, ite_eq_right (by omega)]; ring
    simp only [e1, e2, hr]
  · have e1 : fold r (((2 * r + 2 : ℕ) : ℤ) + 2) = r + 2 := by
      rw [fold, ite_eq_left (by push_cast; omega)]; push_cast; ring
    have e2 : fold r (((2 * r + 2 : ℕ) : ℤ) + 1) = r + 1 := by
      rw [fold, ite_eq_left (by push_cast; omega)]; push_cast; ring
    simp only [e1, e2, hr]

theorem pow_mulVec_fold (r m : ℕ) (h : segFamily.State r → ℝ) :
    segFamily.P (2 * r + 2) ^ m *ᵥ (fun w => ext h (fold r (idx w))) =
      fun w => ext (segFamily.P r ^ m *ᵥ h) (fold r (idx w)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, P_mulVec_fold, mulVec_mulVec, ← pow_succ']

theorem pow_comm' {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k i : ℕ) (z w : F.State k) :
    (F.P k ^ i) z w = (F.P k ^ i) w z := by
  have h := (D.P_isHermitian (F.rhs k)).pow i
  exact (h.apply w z).symm.trans (by simp) |>.symm

/-- The two central states together. -/
theorem center_pow (r m : ℕ) (w : segFamily.State (2 * r + 2)) :
    (segFamily.P (2 * r + 2) ^ m) (st (2 * r + 2) (r + 1) (by omega)) w +
      (segFamily.P (2 * r + 2) ^ m) (st (2 * r + 2) (r + 2) (by omega)) w =
      ext (fun y => (segFamily.P r ^ m) (st r 0 (Nat.zero_le _)) y) (fold r (idx w)) := by
  classical
  have h := congrFun (pow_mulVec_fold r m (Pi.single (st r 0 (Nat.zero_le _)) 1)) w
  have e1 : (fun w : segFamily.State (2 * r + 2) =>
      ext (Pi.single (st r 0 (Nat.zero_le _)) (1 : ℝ)) (fold r (idx w))) =
      Pi.single (st (2 * r + 2) (r + 1) (by omega)) 1 +
        Pi.single (st (2 * r + 2) (r + 2) (by omega)) 1 := by
    have inj : ∀ {k i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1), st k i hi = st k j hj ↔ i = j :=
      fun hi hj => ⟨fun h => by simpa using congrArg idx h, fun h => by subst h; rfl⟩
    funext w
    obtain ⟨i, hi, rfl⟩ := exists_st w
    simp only [Pi.add_apply, Pi.single_apply, ext, inj, idx_st, fold]
    split_ifs <;> first | omega | norm_num
  rw [e1, mulVec_add, Pi.add_apply, mulVec_single_one, mulVec_single_one, mulVec_single_one] at h
  simp only [Matrix.col_apply] at h
  rw [pow_comm' segFamily _ m _ w, pow_comm' segFamily _ m _ w, h]
  congr 1
  funext y
  exact pow_comm' segFamily _ m _ _

/-- **Folding.** The average of the laws from the two central states of `0, …, 2 r + 3` has the
distance of the walk on `0, …, r + 1` from an endpoint, after the same number of steps. -/
theorem center_tv (r m : ℕ) :
    1 / 2 * ((segFamily.card (2 * r + 2) : ℝ)⁻¹ * ∑ w,
      |1 / 2 * (segFamily.density (2 * r + 2) m (st (2 * r + 2) (r + 1) (by omega)) w +
        segFamily.density (2 * r + 2) m (st (2 * r + 2) (r + 2) (by omega)) w) - 1|) =
      segFamily.tv r m (st r 0 (Nat.zero_le _)) := by
  set h : segFamily.State r → ℝ := fun y => (segFamily.P r ^ m) (st r 0 (Nat.zero_le _)) y with hh
  set H : ℤ → ℝ := fun j => |((r : ℝ) + 2) * ext h j - 1| with hH
  have e1 : ∀ w : segFamily.State (2 * r + 2),
      |1 / 2 * (segFamily.density (2 * r + 2) m (st (2 * r + 2) (r + 1) (by omega)) w +
        segFamily.density (2 * r + 2) m (st (2 * r + 2) (r + 2) (by omega)) w) - 1| =
      H (fold r (idx w)) := fun w => by
    simp only [FiberFamily.density, ← mul_add, center_pow, card_seg, hH]
    congr 1
    push_cast
    ring
  have e2 : ∀ y : segFamily.State r, |segFamily.density r m (st r 0 (Nat.zero_le _)) y - 1| =
      H (idx y) := fun y => by
    simp only [FiberFamily.density, card_seg, hH, ext_idx, hh]
    push_cast
    rfl
  have e3 : ∑ i ∈ Finset.range (2 * r + 2 + 2), H (fold r i) =
      2 * ∑ i ∈ Finset.range (r + 2), H i := by
    rw [show 2 * r + 2 + 2 = (r + 2) + (r + 2) by ring, Finset.sum_range_add, two_mul]
    congr 1
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      congr 1
      rw [fold, ite_eq_right (by omega)]
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [fold, ite_eq_left (by push_cast; omega)]
      push_cast
      ring
  rw [Profile.tv_eq, Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl fun y _ => e2 y,
    sum_state fun i => H (fold r i), sum_state H, e3, card_seg, card_seg]
  push_cast
  field_simp
  ring

end ReflectedFiber.Prescribed
