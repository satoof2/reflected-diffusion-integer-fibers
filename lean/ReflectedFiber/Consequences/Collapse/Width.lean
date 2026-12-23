import ReflectedFiber.GaussianHeat
import ReflectedFiber.Profile

/-!
# The mixing time in terms of the largest coordinate range

`exists_mixTime_le` is the upper bound `T(ε) ≤ C D² (1 + log (1 / ε))` for `0 < ε ≤ 1`, where
`D = width F k` is the largest coordinate range and `C` depends on the matrix and the moves only.
The scale of the family does not enter.

The lower Gaussian bound at the time `R²`, with `R` a bound for the diameter,
gives every state a fixed fraction of its equilibrium mass (`exists_minorization`). Hence each block
of `R²` steps contracts the distance by a fixed factor (`sum_abs_le`).
-/

open Filter Finset Matrix Topology
open ReflectedFiber.Contract (ball)

namespace ReflectedFiber.Collapse

variable {m n : ℕ} {D : MoveData m n}

/-- The largest coordinate range of the fiber `F_L`. -/
noncomputable def width (F : FiberFamily D) (k : ℕ) : ℕ :=
  univ.sup fun a : F.State k × F.State k => Geometry.supAbs (a.1.1 - a.2.1)

section Width

variable {F : FiberFamily D} {k : ℕ}

theorem supAbs_le_width (z w : F.State k) : Geometry.supAbs (z.1 - w.1) ≤ width F k :=
  le_sup (f := fun a : F.State k × F.State k => Geometry.supAbs (a.1.1 - a.2.1)) (mem_univ (z, w))

theorem width_le_iff {r : ℕ} : width F k ≤ r ↔ ∀ (z w : F.State k) (i : Fin n),
    |z.1 i - w.1 i| ≤ r := by
  simp only [width, Finset.sup_le_iff, mem_univ, true_imp_iff, Prod.forall, Geometry.supAbs_le_iff,
    Pi.sub_apply]

theorem width_eq_zero_iff : width F k = 0 ↔ Subsingleton (F.State k) := by
  rw [← Nat.le_zero, width_le_iff]
  constructor
  · refine fun h => ⟨fun z w => Subtype.ext (funext fun i => ?_)⟩
    have := h z w i
    rw [Nat.cast_zero, abs_nonpos_iff] at this
    omega
  · intro h z w i
    simp [Subsingleton.elim z w]

end Width

/-! ### Contraction in blocks -/

section Blocks

variable {F : FiberFamily D} {k : ℕ}

theorem sum_sub_inv_card (s : ℕ) (w : F.State k) :
    ∑ y, ((F.P k ^ s) y w - (F.card k : ℝ)⁻¹) = 0 := by
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  rw [sum_sub_distrib, sum_congr rfl fun y _ => Gaussian.P_pow_comm s y w, Gaussian.sum_P_pow,
    sum_const, card_univ, nsmul_eq_mul]
  exact sub_eq_zero.2 (mul_inv_cancel₀ hM).symm

theorem tv_zero_le (z : F.State k) :
    ∑ w, |(F.P k ^ 0) z w - (F.card k : ℝ)⁻¹| ≤ 2 := by
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  calc ∑ w, |(F.P k ^ 0) z w - (F.card k : ℝ)⁻¹|
      ≤ ∑ w, ((F.P k ^ 0) z w + (F.card k : ℝ)⁻¹) := sum_le_sum fun w _ =>
        (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (Gaussian.P_pow_nonneg 0 z w), abs_of_nonneg (by positivity)])
    _ = 2 := by
        rw [sum_add_distrib, Gaussian.sum_P_pow, sum_const, card_univ, nsmul_eq_mul]
        change 1 + (F.card k : ℝ) * _ = 2
        rw [mul_inv_cancel₀ hM]
        norm_num

/-- If `s` steps give every state at least the fraction `a` of its equilibrium mass, then each
further block of `s` steps contracts the distance by the factor `1 - a`. -/
theorem sum_abs_le {s : ℕ} {a : ℝ}
    (h : ∀ z w : F.State k, a * (F.card k : ℝ)⁻¹ ≤ (F.P k ^ s) z w) (j : ℕ) (z : F.State k) :
    ∑ w, |(F.P k ^ (s * j)) z w - (F.card k : ℝ)⁻¹| ≤ 2 * (1 - a) ^ j := by
  have hM : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  induction j generalizing z with
  | zero => simpa using tv_zero_le z
  | succ j ih =>
    have e (w : F.State k) : (F.P k ^ (s * (j + 1))) z w - (F.card k : ℝ)⁻¹ =
        ∑ y, ((F.P k ^ s) z y - a * (F.card k : ℝ)⁻¹) *
          ((F.P k ^ (s * j)) y w - (F.card k : ℝ)⁻¹) := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum]
      rw [← sum_sub_distrib, sum_sub_inv_card, mul_zero, sub_zero]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, Gaussian.sum_P_pow, one_mul]
      rw [Nat.mul_succ, Nat.add_comm, pow_add, Matrix.mul_apply]
    calc ∑ w, |(F.P k ^ (s * (j + 1))) z w - (F.card k : ℝ)⁻¹|
        ≤ ∑ w, ∑ y, ((F.P k ^ s) z y - a * (F.card k : ℝ)⁻¹) *
            |(F.P k ^ (s * j)) y w - (F.card k : ℝ)⁻¹| := sum_le_sum fun w _ => by
          rw [e]
          refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (h z y))]
      _ = ∑ y, ((F.P k ^ s) z y - a * (F.card k : ℝ)⁻¹) *
            ∑ w, |(F.P k ^ (s * j)) y w - (F.card k : ℝ)⁻¹| := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ y, ((F.P k ^ s) z y - a * (F.card k : ℝ)⁻¹) * (2 * (1 - a) ^ j) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (sub_nonneg.2 (h z y))
      _ = 2 * (1 - a) ^ (j + 1) := by
          rw [← sum_mul, sum_sub_distrib, Gaussian.sum_P_pow, sum_const, card_univ, nsmul_eq_mul]
          change (1 - (F.card k : ℝ) * (a * _)) * _ = _
          rw [show (F.card k : ℝ) * (a * (F.card k : ℝ)⁻¹) = a by field_simp]
          ring

end Blocks

/-- A state at time `R²` has a fixed fraction of its equilibrium mass once `R` bounds the diameter. -/
theorem exists_minorization (D : MoveData m n) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ (F : FiberFamily D) (k R : ℕ), 1 ≤ R → (∀ z w : F.State k, (F.graph k).dist z w ≤ R) →
      ∀ z w : F.State k, a * (F.card k : ℝ)⁻¹ ≤ (F.P k ^ R ^ 2) z w := by
  obtain ⟨c, C, hc, hC, h⟩ := Gaussian.gaussianBounds D
  refine ⟨min 1 (c * Real.exp (-C)), lt_min one_pos (by positivity), min_le_left _ _,
    fun F k R hR hd z w => ?_⟩
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hs : √((R ^ 2 : ℕ) : ℝ) = R := by
    rw [Nat.cast_pow, Real.sqrt_sq hR0.le]
  have hball : ball D z √((R ^ 2 : ℕ) : ℝ) = univ :=
    eq_univ_of_forall fun y => Gaussian.mem_ball.2 (by rw [hs]; exact_mod_cast hd z y)
  have h1 := (h F k z w (R ^ 2) (max_le (Nat.one_le_pow _ _ hR)
    ((hd z w).trans (Nat.le_self_pow two_ne_zero R)))).1
  rw [hball, card_univ] at h1
  have h2 : Real.exp (-C) ≤ Real.exp (-C * ((F.graph k).dist z w : ℝ) ^ 2 / (R ^ 2 : ℕ)) := by
    refine Real.exp_le_exp.2 ?_
    have h3 : ((F.graph k).dist z w : ℝ) ^ 2 / (R ^ 2 : ℕ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.pow_le_pow_left (hd z w) 2
    rw [mul_div_assoc]
    nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ hM, mul_comm _ (F.card k : ℝ)]
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left h2 hc.le).trans h1)

/-- A one-point fiber is in equilibrium at time zero. -/
theorem worstTV_le_of_subsingleton {F : FiberFamily D} {k : ℕ} (h : Subsingleton (F.State k))
    {ε : ℝ} (hε : 0 ≤ ε) : F.worstTV k 0 ≤ ε := by
  refine ciSup_le fun z => ?_
  have hc : F.card k = 1 := Fintype.card_eq_one_iff.2 ⟨z, fun y => Subsingleton.elim y z⟩
  rw [FiberFamily.tv, Fintype.sum_subsingleton _ z, hc]
  simpa using hε

/-- The mixing time vanishes on a one-point fiber. -/
theorem mixTime_eq_zero_of_subsingleton {F : FiberFamily D} {k : ℕ} (h : Subsingleton (F.State k))
    {ε : ℝ} (hε : 0 ≤ ε) : F.mixTime k ε = 0 :=
  Nat.le_zero.1 (Profile.mixTime_le F (worstTV_le_of_subsingleton h hε))

/-- **The upper bound in terms of the width**, for every fiber and every accuracy: the distance falls
below `ε` after at most `C D² (1 + log (1 / ε))` steps. No scale enters. -/
theorem exists_worstTV_le (D : MoveData m n) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : FiberFamily D) (k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ t : ℕ, F.worstTV k t ≤ ε ∧
      (t : ℝ) ≤ C * (width F k : ℝ) ^ 2 * (1 + Real.log (1 / ε)) := by
  obtain ⟨a, ha, ha1, h⟩ := exists_minorization D
  obtain ⟨H, hH, hd⟩ := Geometry.family_dist D
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.2 hH
  refine ⟨H ^ 2 * a⁻¹, by positivity, fun F k ε h0 h1 => ?_⟩
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div h0 h1)
  rcases Nat.eq_zero_or_pos (width F k) with hw | hw
  · exact ⟨0, worstTV_le_of_subsingleton (width_eq_zero_iff.1 hw) h0.le, by simp [hw]⟩
  set R := H * width F k with hR
  have hR1 : 1 ≤ R := Nat.mul_pos hH hw
  have hmin := h F k R hR1 fun z w =>
    (hd F k z w).2.trans (Nat.mul_le_mul_left H (supAbs_le_width z w))
  set j := ⌈Real.log (1 / ε) / a⌉₊ with hj
  refine ⟨R ^ 2 * j, ciSup_le fun z => ?_, ?_⟩
  · have h2 := sum_abs_le hmin j z
    have h3 : (1 - a) ^ j ≤ ε := by
      calc (1 - a) ^ j ≤ Real.exp (-a) ^ j :=
            pow_le_pow_left₀ (sub_nonneg.2 ha1) (by linarith [Real.add_one_le_exp (-a)]) j
        _ = Real.exp (-(j * a)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (1 / ε)) :=
            Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀ ha).1 (Nat.le_ceil _)))
        _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log h0]
    rw [FiberFamily.tv]
    linarith
  · have hj1 : (j : ℝ) ≤ a⁻¹ * (1 + Real.log (1 / ε)) := by
      refine (Nat.ceil_lt_add_one (div_nonneg hlog ha.le)).le.trans ?_
      have := (one_le_inv₀ ha).2 ha1
      rw [div_eq_mul_inv]
      linarith
    calc ((R ^ 2 * j : ℕ) : ℝ) = (R : ℝ) ^ 2 * j := by push_cast; ring
      _ ≤ (R : ℝ) ^ 2 * (a⁻¹ * (1 + Real.log (1 / ε))) := by gcongr
      _ = _ := by rw [hR]; push_cast; ring

theorem exists_mixTime_le (D : MoveData m n) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : FiberFamily D) (k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (F.mixTime k ε : ℝ) ≤ C * (width F k : ℝ) ^ 2 * (1 + Real.log (1 / ε)) := by
  obtain ⟨C, hC, h⟩ := exists_worstTV_le D
  refine ⟨C, hC, fun F k ε h0 h1 => ?_⟩
  obtain ⟨t, ht, ht'⟩ := h F k ε h0 h1
  exact (Nat.cast_le.2 (Profile.mixTime_le F ht)).trans ht'

/-- At the mixing time the distance is at most `ε`: the infimum is over a nonempty set. -/
theorem worstTV_mixTime_le (F : FiberFamily D) (k : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    F.worstTV k (F.mixTime k ε) ≤ ε := by
  obtain ⟨_, _, h⟩ := exists_worstTV_le D
  obtain ⟨t, ht, -⟩ := h F k ε h0 h1
  exact Nat.sInf_mem (s := {t | F.worstTV k t ≤ ε}) ⟨t, ht⟩

end ReflectedFiber.Collapse
