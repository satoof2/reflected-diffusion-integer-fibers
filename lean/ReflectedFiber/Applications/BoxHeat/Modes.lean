import ReflectedFiber.Applications.BoxHeat.Model
import ReflectedFiber.Applications.Interval

/-!
# The exact cosine expansion of the walk on a box

One step attempts a transfer in a single coordinate, so the transition matrix is the *average* of the
one-dimensional matrices and its powers are not products. The products of cosines are nevertheless
eigenfunctions, with eigenvalue `rate n m = 1 - (1 / d) ∑ i, gap (n i) (m i)`, and give the exact
density `density_eq`. No simultaneous update of the coordinates occurs.

The one-dimensional basis is `Interval.cosine_basis`.
-/

namespace ReflectedFiber.Applications.BoxHeat

open Finset Matrix
open scoped Real

/-! ### One coordinate -/

/-- The cosine of frequency `m` on `0, …, N`. -/
noncomputable def wave (N m : ℕ) (j : ℤ) : ℝ := Real.cos ((j + 1 / 2) * (m * π / (N + 1)))

/-- `(1 - cos θ) / 2` for the angle `θ = m π / (N + 1)`. -/
noncomputable def gap (N m : ℕ) : ℝ := (1 - Real.cos (m * π / (N + 1))) / 2

/-- The weights `1, 2, 2, …` of the frequencies. -/
def wt (m : ℕ) : ℝ := if m = 0 then 1 else 2

@[simp] theorem wave_zero (N : ℕ) (j : ℤ) : wave N 0 j = 1 := by simp [wave]

@[simp] theorem gap_zero (N : ℕ) : gap N 0 = 0 := by simp [gap]

theorem abs_wave_le (N m : ℕ) (j : ℤ) : |wave N m j| ≤ 1 := Real.abs_cos_le_one _

/-- The rejected step at the left end. -/
theorem wave_left (N m : ℕ) : wave N m (-1) = wave N m 0 := by
  unfold wave
  rw [← Real.cos_neg]
  congr 1
  push_cast
  ring

/-- The rejected step at the right end. -/
theorem wave_right (N m : ℕ) : wave N m (N + 1) = wave N m N := by
  unfold wave
  have h : (((N : ℤ) + 1 : ℤ) + 1 / 2 : ℝ) * (m * π / (N + 1)) =
      -((((N : ℤ) : ℝ) + 1 / 2) * (m * π / (N + 1))) + m * (2 * π) := by
    push_cast
    field_simp
    ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

theorem wave_step (N m : ℕ) (j : ℤ) :
    wave N m (j + 1) + wave N m (j - 1) = 2 * (1 - 2 * gap N m) * wave N m j := by
  unfold wave gap
  push_cast
  rw [show ((j : ℝ) + 1 + 1 / 2) * (m * π / (N + 1)) =
      (j + 1 / 2) * (m * π / (N + 1)) + m * π / (N + 1) by ring,
    show ((j : ℝ) - 1 + 1 / 2) * (m * π / (N + 1)) =
      (j + 1 / 2) * (m * π / (N + 1)) - m * π / (N + 1) by ring, Real.cos_add, Real.cos_sub]
  ring

/-- Completeness of the cosines on `0, …, N`. -/
theorem sum_wave (N : ℕ) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ∑ m ∈ range (N + 1), wt m * (wave N m a * wave N m b) = if a = b then (N : ℝ) + 1 else 0 := by
  rcases N with _ | k
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [wt]
  have h := congrFun (congrFun (Interval.cosine_basis k).2 (Prescribed.st k a ha))
    (Prescribed.st k b hb)
  have hab : (Prescribed.st k a ha = Prescribed.st k b hb) ↔ a = b := by
    constructor
    · intro e
      have := congrArg Prescribed.idx e
      simpa using this
    · rintro rfl
      rfl
  have hw (m j : ℕ) (hj : j ≤ k + 1) :
      Interval.wave k m (Prescribed.st k j hj) = wave (k + 1) m j := by
    simp only [Interval.wave, Interval.cosine, wave, Prescribed.idx_st]
    push_cast
    congr 3
    ring
  simp only [Matrix.mul_apply, Interval.synthesis, Interval.analysisMatrix, Matrix.of_apply,
    Matrix.one_apply, hab, hw] at h
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [Finset.sum_range]
  calc
    _ = ((k : ℝ) + 2) * ∑ m : Fin (k + 2), wave (k + 1) m a *
        ((if m.val = 0 then 1 else 2) / ((k : ℝ) + 2) * wave (k + 1) m b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold wt
      field_simp
    _ = _ := by
      rw [h]
      split_ifs
      · push_cast; ring
      · simp

/-! ### The box -/

variable {d : ℕ} [NeZero d] (B : Boxes d)

/-- The index set of the frequencies. -/
def freqs (n : Fin d → ℕ) : Finset (Fin d → ℕ) := Fintype.piFinset fun i => range (n i + 1)

omit [NeZero d] in
theorem mem_freqs {n m : Fin d → ℕ} : m ∈ freqs n ↔ ∀ i, m i ≤ n i := by
  simp [freqs, Fintype.mem_piFinset]

/-- The states of the family as points of the box. -/
def state (k : ℕ) : Box (B.width k) ≃ B.family.State k := encode (B.width k)

@[simp] theorem state_lo (k : ℕ) (p : Box (B.width k)) (i : Fin d) :
    (state B k p).1 (lo i) = (p i).val := encode_lo _ p i

theorem state_le {k : ℕ} (z : B.family.State k) (i : Fin d) :
    0 ≤ z.1 (lo i) ∧ z.1 (lo i) ≤ B.width k i := by
  have := mem_iff.1 z.2 i
  omega

/-- The product of cosines. -/
noncomputable def mode (k : ℕ) (m : Fin d → ℕ) (z : B.family.State k) : ℝ :=
  ∏ i, wave (B.width k i) (m i) (z.1 (lo i))

/-- The eigenvalue of a product of cosines: the average over the coordinates. -/
noncomputable def rate (n m : Fin d → ℕ) : ℝ := 1 - 1 / d * ∑ i, gap (n i) (m i)

theorem prod_step {n : Fin d → ℕ} {c : Fin d → ℤ → ℝ} (h0 : ∀ i, c i (-1) = c i 0)
    (h1 : ∀ i, c i (n i + 1) = c i (n i)) (z : (data d).fiber (sums n)) (i : Fin d) :
    ∏ j, c j (((data d).step z (move i)).1 (lo j)) =
        c i (z.1 (lo i) + 1) * ∏ j ∈ univ.erase i, c j (z.1 (lo j)) ∧
      ∏ j, c j (((data d).step z (-move i)).1 (lo j)) =
        c i (z.1 (lo i) - 1) * ∏ j ∈ univ.erase i, c j (z.1 (lo j)) := by
  have hz := mem_iff.1 z.2
  have split (f : Fin d → ℝ) : ∏ j, f j = f i * ∏ j ∈ univ.erase i, f j :=
    (mul_prod_erase univ f (mem_univ i)).symm
  constructor
  · unfold MoveData.step
    split_ifs with h
    · rw [split]
      congr 1
      · simp
      · refine prod_congr rfl fun j hj => ?_
        simp [ne_of_mem_erase hj]
    · rw [split]
      have : z.1 (lo i) = n i := by
        by_contra hne
        refine h (mem_iff.2 fun j => ?_)
        have hj := hz j
        have hi := hz i
        rcases eq_or_ne j i with rfl | hji
        · simp only [Pi.add_apply, move_lo, move_hi, Pi.single_eq_same]
          omega
        · simp only [Pi.add_apply, move_lo, move_hi, Pi.single_eq_of_ne hji]
          omega
      rw [this, h1]
  · unfold MoveData.step
    split_ifs with h
    · rw [split]
      congr 1
      · simp [sub_eq_add_neg]
      · refine prod_congr rfl fun j hj => ?_
        simp [ne_of_mem_erase hj]
    · rw [split]
      have : z.1 (lo i) = 0 := by
        by_contra hne
        refine h (mem_iff.2 fun j => ?_)
        have hj := hz j
        have hi := hz i
        rcases eq_or_ne j i with rfl | hji
        · simp only [Pi.add_apply, Pi.neg_apply, move_lo, move_hi, Pi.single_eq_same]
          omega
        · simp only [Pi.add_apply, Pi.neg_apply, move_lo, move_hi, Pi.single_eq_of_ne hji]
          omega
      rw [this, zero_sub, h0]

theorem P_mulVec (k : ℕ) (f : B.family.State k → ℝ) (z : B.family.State k) :
    (B.family.P k *ᵥ f) z = 1 / 2 * f z + 1 / (4 * d) *
      ∑ i, (f ((data d).step z (move i)) + f ((data d).step z (-move i))) := by
  simp only [mulVec, dotProduct, FiberFamily.P, MoveData.P, sum_moves, prob_eq, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]

/-- **Products of cosines are eigenfunctions** of the walk that moves one coordinate per step. -/
theorem P_mode (k : ℕ) (m : Fin d → ℕ) :
    B.family.P k *ᵥ mode B k m = rate (B.width k) m • mode B k m := by
  funext z
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h (i : Fin d) : mode B k m ((data d).step z (move i)) +
      mode B k m ((data d).step z (-move i)) =
      2 * (1 - 2 * gap (B.width k i) (m i)) * mode B k m z := by
    obtain ⟨h1, h2⟩ := prod_step (c := fun i => wave (B.width k i) (m i))
      (fun i => wave_left _ _) (fun i => wave_right _ _) z i
    refine (congrArg₂ (· + ·) h1 h2).trans ?_
    rw [← add_mul, wave_step, mul_assoc]
    congr 1
    exact mul_prod_erase univ (fun j => wave (B.width k j) (m j) (z.1 (lo j))) (mem_univ i)
  rw [P_mulVec]
  simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul, rate]
  field_simp
  ring

theorem card_eq (k : ℕ) : (B.family.card k : ℝ) = ∏ i, ((B.width k i : ℝ) + 1) := by
  have h : B.family.card k = Fintype.card (Box (B.width k)) := by
    rw [FiberFamily.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (encode (B.width k))).symm
  rw [h]
  simp

/-- Completeness of the products of cosines. -/
theorem sum_mode (k : ℕ) (z w : B.family.State k) :
    ∑ m ∈ freqs (B.width k), (∏ i, wt (m i)) * (mode B k m z * mode B k m w) =
      if z = w then (B.family.card k : ℝ) else 0 := by
  obtain ⟨p, rfl⟩ := (state B k).surjective z
  obtain ⟨q, rfl⟩ := (state B k).surjective w
  simp only [mode, ← prod_mul_distrib, state_lo, (state B k).injective.eq_iff]
  rw [freqs, ← Finset.prod_univ_sum (fun i => range (B.width k i + 1)) fun i m =>
    wt m * (wave (B.width k i) m (p i).val * wave (B.width k i) m (q i).val)]
  simp only [sum_wave _ (Nat.le_of_lt_succ (p _).isLt) (Nat.le_of_lt_succ (q _).isLt), card_eq]
  by_cases h : p = q
  · subst h
    rw [ite_eq_left rfl]
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right fun e => hi (Fin.ext e))

/-- **The exact density after `l` steps.** The multiplier is a power of an average, not a product. -/
theorem density_eq (k l : ℕ) (z w : B.family.State k) :
    B.family.density k l z w = ∑ m ∈ freqs (B.width k),
      (∏ i, wt (m i)) * rate (B.width k) m ^ l * (mode B k m z * mode B k m w) := by
  unfold FiberFamily.density
  induction l generalizing z with
  | zero =>
    simp only [pow_zero, mul_one, sum_mode, Matrix.one_apply, mul_ite, mul_zero]
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    calc
      _ = ∑ y, B.family.P k z y * ∑ m ∈ freqs (B.width k),
          (∏ i, wt (m i)) * rate (B.width k) m ^ l * (mode B k m y * mode B k m w) :=
        Finset.sum_congr rfl fun y _ => by rw [← ih y]; ring
      _ = ∑ m ∈ freqs (B.width k), (∏ i, wt (m i)) * rate (B.width k) m ^ l *
          ((B.family.P k *ᵥ mode B k m) z * mode B k m w) := by
        simp only [Finset.mul_sum, mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := Finset.sum_congr rfl fun m _ => by
        rw [P_mode, Pi.smul_apply, smul_eq_mul, pow_succ]; ring

end ReflectedFiber.Applications.BoxHeat
