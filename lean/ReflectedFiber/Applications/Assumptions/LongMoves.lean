import ReflectedFiber.Applications.Clocks.Test
import ReflectedFiber.Applications.UniformOrder

/-!
# Changing the move list with the fiber

`paper/interval.tex`, "Changing the move list with the fiber". The states are those of the interval
`x + y = n`, but the list contains every multiple `j (1, -1)` with `1 ≤ j ≤ n`.

* Lost hypothesis: one fixed finite list. The longest move is `n` (`moveBound_longData`).
* Unchanged: the states, the width `n`, the uniform stationary law, one proposal per unit of time.
* Failing conclusion: `mix (1 / 4) ≥ c D ^ 2`. The exact distance is `worstTV_long`, and
  `mix (1 / 4) ≤ 5` for every `n` (`mixTime_long_le`).
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open ReflectedFiber.Test (segData segRhs segState segFiber exists_segState mem_seg)
open SingleFiber

/-- The move `j (1, -1)`. -/
def longMove (j : ℕ) : Fin 2 → ℤ := ![j, -j]

theorem longMove_injective : Function.Injective longMove := fun i j h => by
  simpa [longMove] using congrFun h 0

/-- The equation `x + y = b` with all moves `j (1, -1)`, `1 ≤ j ≤ n`. -/
def longData (n : ℕ) [NeZero n] : MoveData 1 2 where
  A := segData.A
  moves := (Icc 1 n).image longMove
  moves_nonempty := (nonempty_Icc.2 (NeZero.one_le (n := n))).image _
  ne_zero g hg h := by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hg
    have h0 : j = 0 := by simpa [longMove] using congrFun h 0
    have := (mem_Icc.1 hj).1
    omega
  mulVec_eq_zero g hg := by
    obtain ⟨j, -, rfl⟩ := mem_image.1 hg
    funext i
    simp [longMove, segData, mulVec, dotProduct, Fin.sum_univ_two]
  neg_notMem g hg h := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hg
    obtain ⟨j, hj, h⟩ := mem_image.1 h
    have h0 : (j : ℤ) = -i := by simpa [longMove] using congrFun h 0
    have := (mem_Icc.1 hi).1
    omega

variable (n : ℕ) [NeZero n]

/-- There are `n` moves, so a signed proposal has probability `1 / (4 n)`. -/
theorem s_longData : (longData n).s = n := by
  rw [MoveData.s, longData, card_image_of_injective _ longMove_injective, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- The moves are not bounded: the longest one has length `n`. -/
theorem moveBound_longData : Geometry.moveBound (longData n) = n := by
  have h (j : ℕ) : Geometry.supAbs (longMove j) = j := by
    refine le_antisymm (Geometry.supAbs_le_iff.2 fun i => ?_) ?_
    · fin_cases i <;> simp [longMove]
    · simpa [longMove] using Geometry.abs_le_supAbs (longMove j) 0
  refine le_antisymm (Finset.sup_le fun g hg => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hg
    exact (h j).trans_le (mem_Icc.1 hj).2
  · exact (h n).ge.trans (le_sup (f := Geometry.supAbs)
      (mem_image_of_mem _ (mem_Icc.2 ⟨NeZero.one_le, le_rfl⟩)))

/-- The states are exactly those of the interval. -/
theorem fiber_longData (b : Fin 1 → ℤ) : (longData n).fiber b = segData.fiber b := rfl

/-- Any two states are adjacent. -/
theorem long_adj {z w : (longData n).fiber (segRhs n)} (h : z ≠ w) :
    ((longData n).fiberGraph (segRhs n)).Adj z w := by
  obtain ⟨i, hi, rfl⟩ := exists_segState (L := n) z
  obtain ⟨j, hj, rfl⟩ := exists_segState (L := n) w
  have hij : i ≠ j := fun e => h (by subst e; rfl)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine .inl (mem_image.2 ⟨j - i, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
    funext k
    fin_cases k <;> simp [longMove, segState, Nat.cast_sub hlt.le]
  · refine .inr (mem_image.2 ⟨i - j, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩)
    funext k
    fin_cases k <;> simp [longMove, segState, Nat.cast_sub hlt.le]

/-- The interval with all moves. -/
def longFiber : SingleFiber (longData n) where
  rhs := segRhs n
  finite := (segFiber n).finite
  nonempty := (segFiber n).nonempty
  preconnected z w := by
    by_cases h : z = w
    · exact h ▸ .refl _
    · exact (long_adj n h).reachable

/-- The width is `n`, as for the interval with unit moves. -/
theorem width_long : (longFiber n).width = n := Test.segFiber_width n

omit [NeZero n] in
theorem card_seg : (segFiber n).card = n + 1 := by
  let e : Fin (n + 1) → (segFiber n).State := fun i => segState n i (Nat.lt_succ_iff.1 i.2)
  have he : Function.Bijective e := by
    refine ⟨fun i j h => Fin.ext ?_, fun z => ?_⟩
    · simpa [e, segState] using congrFun (congrArg Subtype.val h) 0
    · obtain ⟨i, hi, rfl⟩ := exists_segState z
      exact ⟨⟨i, Nat.lt_succ_iff.2 hi⟩, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective e he)).symm.trans (Fintype.card_fin _)

theorem card_long : (longFiber n).card = n + 1 := card_seg n

/-- Every pair of distinct states has transition probability `1 / (4 n)`. -/
theorem long_P_of_ne {z w : (longFiber n).State} (h : z ≠ w) :
    (longFiber n).P z w = 1 / (4 * (n : ℝ)) :=
  (MoveData.P_of_adj (long_adj n h)).trans (by rw [s_longData])

/-- The rate `M / (4 n)` with `M = n + 1`. -/
def longRate : ℝ := (n + 1) / (4 * n)

theorem longRate_mem : 1 / 4 < longRate n ∧ longRate n ≤ 1 / 2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le (n := n)
  unfold longRate
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- Uniform averaging. -/
def averaging {m' n' : ℕ} {D : MoveData m' n'} (S : SingleFiber D) : Matrix S.State S.State ℝ :=
  fun _ _ => (S.card : ℝ)⁻¹

/-- `P = (1 - M / (4 n)) I + M / (4 n) Π`. -/
theorem long_P_eq : (longFiber n).P =
    (1 - longRate n) • (1 : Matrix _ _ ℝ) + longRate n • averaging (longFiber n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hM : (n : ℝ) + 1 ≠ 0 := by positivity
  have hoff (z w : (longFiber n).State) (h : z ≠ w) : (longFiber n).P z w =
      longRate n * (n + 1 : ℝ)⁻¹ := by
    rw [long_P_of_ne n h, longRate]
    field_simp
  ext z w
  simp only [Matrix.add_apply, Matrix.smul_apply, averaging, card_long, Matrix.one_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  split_ifs with h
  · subst h
    have h1 := (longFiber n).kernelP.row_sum z
    have h2 : ∑ w ∈ univ.erase z, (longFiber n).P z w = n * (longRate n * (n + 1 : ℝ)⁻¹) := by
      rw [sum_congr rfl fun w hw => hoff z w (ne_of_mem_erase hw).symm, sum_const,
        card_erase_of_mem (mem_univ _), nsmul_eq_mul]
      congr 2
      exact congrArg (· - 1) (card_long n)
    have h3 := add_sum_erase univ ((longFiber n).P z) (mem_univ z)
    rw [h2] at h3
    have h4 := h3.trans h1
    rw [eq_sub_of_add_eq h4]
    field_simp
    ring
  · rw [hoff z w h]
    ring

theorem long_P_pow (t : ℕ) : (longFiber n).P ^ t =
    ((1 - longRate n) ^ t) • (1 : Matrix _ _ ℝ) +
      (1 - (1 - longRate n) ^ t) • averaging (longFiber n) := by
  have hc : ((longFiber n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (longFiber n).card_pos.ne'
  have hi : averaging (longFiber n) * averaging (longFiber n) = averaging (longFiber n) := by
    ext z w
    simp only [Matrix.mul_apply, averaging, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel_left₀ hc _
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, long_P_eq, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one, hi]
    rw [add_assoc, ← add_smul, ← add_smul, ← pow_succ]
    congr 2
    ring

/-- The exact distance from every start. -/
theorem tv_long (t : ℕ) (z : (longFiber n).State) : (longFiber n).tv (longFiber n).P t z =
    (1 - 1 / ((n : ℝ) + 1)) * (1 - longRate n) ^ t := by
  have hr := longRate_mem n
  have hq : 0 ≤ (1 - longRate n) ^ t := pow_nonneg (by linarith) t
  have hM : (0 : ℝ) < n + 1 := by positivity
  have hM1 : 0 ≤ 1 - ((n : ℝ) + 1)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have e (w : (longFiber n).State) : |((longFiber n).P ^ t) z w - ((longFiber n).card : ℝ)⁻¹| =
      (1 - longRate n) ^ t * |(if z = w then 1 else 0) - ((n : ℝ) + 1)⁻¹| := by
    rw [long_P_pow, ← abs_of_nonneg hq, ← abs_mul, abs_of_nonneg hq]
    simp only [Matrix.add_apply, Matrix.smul_apply, averaging, card_long, Matrix.one_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have h2 : ∑ w ∈ univ.erase z, |(if z = w then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹| =
      n * ((n : ℝ) + 1)⁻¹ := by
    rw [sum_congr rfl fun w hw => by
      rw [ite_eq_right (ne_of_mem_erase hw).symm, zero_sub, abs_neg, abs_of_pos (inv_pos.2 hM)],
      sum_const, card_erase_of_mem (mem_univ _), nsmul_eq_mul]
    congr 2
    exact congrArg (· - 1) (card_long n)
  rw [tv, sum_congr rfl fun w _ => e w, ← mul_sum, ← add_sum_erase _ _ (mem_univ z), h2,
    ite_eq_left rfl, abs_of_nonneg hM1]
  field_simp
  ring

/-- `d(t) = (1 - 1 / M) (1 - M / (4 n)) ^ t`, with `M = n + 1`. -/
theorem worstTV_long (t : ℕ) : (longFiber n).worstTV (longFiber n).P t =
    (1 - 1 / ((n : ℝ) + 1)) * (1 - ((n : ℝ) + 1) / (4 * n)) ^ t := by
  simp only [worstTV, tv_long, ciSup_const, longRate]

/-- At most five proposals are needed, for every width. -/
theorem mixTime_long_le : (longFiber n).mixTime (longFiber n).P (1 / 4) ≤ 5 := by
  have hr := longRate_mem n
  rw [mixTime_P_le_iff _ (by norm_num), worstTV_long]
  have h1 : (1 - longRate n) ^ 5 ≤ (3 / 4 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  have h2 : 1 - 1 / ((n : ℝ) + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  calc _ ≤ 1 * (1 - longRate n) ^ 5 :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) 5)
    _ ≤ 1 / 4 := by linarith [h1, show (3 / 4 : ℝ) ^ 5 ≤ 1 / 4 by norm_num]

/-- **The lower bound `c D ^ 2` fails if the list grows with the fiber.** -/
theorem no_lower_bound_long :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n],
      c * ((longFiber n).width : ℝ) ^ 2 ≤ (longFiber n).mixTime (longFiber n).P (1 / 4) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / c)
  have h1 := h (n + 1)
  have h2 : ((longFiber (n + 1)).mixTime (longFiber (n + 1)).P (1 / 4) : ℝ) ≤ 5 := by
    exact_mod_cast mixTime_long_le (n + 1)
  rw [width_long] at h1
  rw [div_lt_iff₀ hc] at hn
  push_cast at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg hc.le (mul_self_nonneg (n : ℝ))]

/-- With the unit move alone the same states need order `n ^ 2` proposals. -/
theorem unit_moves : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
    FiberMix.Between c C ((segFiber n).mixTime (segFiber n).P (1 / 4) : ℝ) ((n : ℝ) ^ 2) := by
  obtain ⟨c, C, _, hc, hC, _, h⟩ := UniformOrder.uniform_order segData
  refine ⟨c, C, hc, hC, fun n hn => ?_⟩
  have := (h (segFiber n) (Test.segFiber_one_lt_card.2 hn)).2.1
  rwa [Test.segFiber_width] at this

end ReflectedFiber.Assumptions
