import ReflectedFiber.Profile
import ReflectedFiber.Test.Core
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The intervals of width `⌊√L⌋`

The first cosine of the chapter "An interval benchmark" (`paper/interval.tex`) is an eigenfunction of
the half-lazy walk on `0, …, N` (`sum_P_cosine`). For `N = ⌊√L⌋` it bounds the worst distance after
`t` steps from below by `exp (-10 t / L) / 4` (`exp_le_worstTV`).
-/

open Filter Finset Matrix Topology

namespace ReflectedFiber.Collapse

open Test

/-- The intervals `x + y = ⌊√L⌋`, with `L = k + 1` at the index `k`. -/
noncomputable def sqrtFamily : FiberFamily segData where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs k := segRhs (Nat.sqrt (k + 1))
  finite k := by
    refine (Set.finite_range fun i : Fin (Nat.sqrt (k + 1) + 1) =>
      (segState (Nat.sqrt (k + 1)) i (by omega)).1).subset fun z hz => ?_
    obtain ⟨i, h, hi⟩ := exists_segState ⟨z, hz⟩
    exact ⟨⟨i, by omega⟩, (congrArg Subtype.val hi).symm⟩
  nonempty k := ⟨_, (segState (Nat.sqrt (k + 1)) 0 (Nat.zero_le _)).2⟩
  preconnected k z w := by
    obtain ⟨i, hi, rfl⟩ := exists_segState z
    obtain ⟨j, hj, rfl⟩ := exists_segState w
    exact (seg_reachable _ i hi).symm.trans (seg_reachable _ j hj)

theorem scale_sqrtFamily (k : ℕ) : sqrtFamily.scale k = k + 1 := rfl

/-- The first cosine `cos ((j + 1/2) θ)` with `θ = π / (N + 1)`. -/
noncomputable def cosine (N : ℕ) (j : ℤ) : ℝ := Real.cos ((j + 1 / 2) * (Real.pi / (N + 1)))

theorem cosine_left (N : ℕ) : cosine N (0 - 1) = cosine N 0 := by
  unfold cosine
  rw [← Real.cos_neg]
  congr 1
  push_cast
  ring

theorem cosine_right (N : ℕ) : cosine N (N + 1) = cosine N N := by
  unfold cosine
  rw [← Real.cos_neg, ← Real.cos_add_two_pi]
  congr 1
  push_cast
  field_simp
  ring

theorem cosine_step (N : ℕ) (j : ℤ) :
    1 / 2 * cosine N j + 1 / 4 * (cosine N (j + 1) + cosine N (j - 1)) =
      (1 + Real.cos (Real.pi / (N + 1))) / 2 * cosine N j := by
  have e1 : cosine N (j + 1) =
      Real.cos ((j + 1 / 2) * (Real.pi / (N + 1)) + Real.pi / (N + 1)) := by
    unfold cosine; congr 1; push_cast; ring
  have e2 : cosine N (j - 1) =
      Real.cos ((j + 1 / 2) * (Real.pi / (N + 1)) - Real.pi / (N + 1)) := by
    unfold cosine; congr 1; push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]
  unfold cosine
  ring

/-- The first cosine is an eigenfunction of the walk on `0, …, N`. The reflected values at `-1` and
`N + 1` account for the rejected proposals. -/
theorem sum_P_cosine (N : ℕ) [Fintype (segData.fiber (segRhs N))]
    (z : segData.fiber (segRhs N)) :
    ∑ w, segData.P (segRhs N) z w * cosine N (w.1 0) =
      (1 + Real.cos (Real.pi / (N + 1))) / 2 * cosine N (z.1 0) := by
  have hz := mem_seg.1 z.2
  have e1 : cosine N ((segData.step z ![1, -1]).1 0) = cosine N (z.1 0 + 1) := by
    unfold MoveData.step
    split_ifs with h
    · simp
    · have h2 : z.1 0 = N := by
        by_contra hne
        refine h (mem_seg.2 ?_)
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      rw [h2, cosine_right]
  have e2 : cosine N ((segData.step z (-![1, -1])).1 0) = cosine N (z.1 0 - 1) := by
    unfold MoveData.step
    split_ifs with h
    · simp [sub_eq_add_neg]
    · have h2 : z.1 0 = 0 := by
        by_contra hne
        refine h (mem_seg.2 ?_)
        simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      rw [h2, cosine_left]
  have hm : segData.moves = {![1, -1]} := rfl
  have hp : segData.prob = 1 / 4 := by simp [MoveData.prob, MoveData.s, segData]
  rw [← cosine_step, ← e1, ← e2]
  simp only [MoveData.P, hm, Finset.sum_singleton, hp, add_mul, mul_add, Finset.sum_add_distrib,
    ite_mul, mul_ite, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem P_mulVec_cosine (k : ℕ) :
    sqrtFamily.P k *ᵥ (fun w => cosine (Nat.sqrt (k + 1)) (w.1 0)) =
      ((1 + Real.cos (Real.pi / ((Nat.sqrt (k + 1) : ℕ) + 1))) / 2) •
        fun w => cosine (Nat.sqrt (k + 1)) (w.1 0) :=
  funext fun w => @sum_P_cosine (Nat.sqrt (k + 1)) (FiberFamily.instFintypeState sqrtFamily k) w

/-- Testing the distance with a bounded eigenfunction of mean zero. -/
theorem pow_mul_le_tv {F : FiberFamily D} {k : ℕ} {f : F.State k → ℝ} {μ : ℝ}
    (hf : F.P k *ᵥ f = μ • f) (hμ : μ ≠ 1) (hb : ∀ z, |f z| ≤ 1) (t : ℕ) (z : F.State k) :
    μ ^ t * f z ≤ 2 * F.tv k t z := by
  have hsum : ∑ w, f w = 0 := by
    have h1 : ∑ z, (F.P k *ᵥ f) z = ∑ w, f w := by
      simp only [mulVec, dotProduct]
      rw [sum_comm]
      exact sum_congr rfl fun w _ => by rw [← sum_mul, Profile.sum_P_col, one_mul]
    rw [hf] at h1
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h1
    exact (mul_eq_zero.1 (show (μ - 1) * ∑ w, f w = 0 by linarith)).resolve_left (sub_ne_zero.2 hμ)
  have hpow : ∀ t : ℕ, (F.P k ^ t) *ᵥ f = μ ^ t • f := fun t => by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← mulVec_mulVec, hf, mulVec_smul, ih, smul_smul, pow_succ']
  have e : μ ^ t * f z = ∑ w, ((F.P k ^ t) z w - (F.card k : ℝ)⁻¹) * f w := by
    have h2 := congrFun (hpow t) z
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_zero, sub_zero, h2]
  rw [e, FiberFamily.tv, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  refine sum_le_sum fun w _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb w)

/-- The distance on the interval of width `⌊√L⌋` is at least `exp (-10 t / L) / 4` after `t` steps. -/
theorem exp_le_worstTV (k t : ℕ) :
    Real.exp (-(10 * t / (sqrtFamily.scale k : ℝ))) / 4 ≤ sqrtFamily.worstTV k t := by
  set N := Nat.sqrt (k + 1) with hN
  have hN1 : 1 ≤ N := Nat.sqrt_pos.2 k.succ_pos
  have hNL : ((k + 1 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
    have := (Nat.lt_succ_sqrt' (k + 1)).le
    exact_mod_cast this
  have hL : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  set θ := Real.pi / ((N : ℝ) + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hθ2 : θ ^ 2 ≤ 5 / 2 := by
    rw [hθ, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hθL : θ ^ 2 ≤ 10 / (k + 1 : ℕ) := by
    rw [hθ, div_pow]
    exact div_le_div₀ (by norm_num) hpi.le hL hNL
  set μ := (1 + Real.cos θ) / 2 with hμ
  have hμ1 : μ ≠ 1 := by
    have h : Real.cos θ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self Real.pi_pos.le (by linarith)) hθ0
    rw [Real.cos_zero] at h
    exact ne_of_lt (by linarith)
  have hexp : Real.exp (-θ ^ 2) ≤ μ := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 := Real.add_one_le_exp (θ ^ 2)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h3 : 1 - θ ^ 2 / 4 ≤ μ := by linarith
    have h4 : 0 ≤ 1 - θ ^ 2 / 4 := by linarith
    nlinarith [mul_le_mul h3 h2 (by positivity) (h4.trans h3), sq_nonneg θ]
  let z : sqrtFamily.State k := segState N 0 (Nat.zero_le _)
  have h0 : 1 / 2 ≤ cosine N (z.1 0) := by
    have e : cosine N (z.1 0) = Real.cos (θ / 2) := by
      change cosine N ((0 : ℕ) : ℤ) = _
      unfold cosine
      congr 1
      push_cast
      ring
    rw [e]
    have := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
    nlinarith
  have hf := P_mulVec_cosine k
  have h1 := pow_mul_le_tv hf hμ1 (fun w => Real.abs_cos_le_one _) t z
  have h2 := Profile.tv_le_worstTV' sqrtFamily k t z
  have h3 : Real.exp (-(10 * t / ((k + 1 : ℕ) : ℝ))) ≤ μ ^ t := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_nonneg _) hexp t)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hθL (Nat.cast_nonneg (α := ℝ) t)
    have e : (10 : ℝ) * t / (k + 1 : ℕ) = t * (10 / (k + 1 : ℕ)) := by ring
    rw [e]
    linarith
  rw [scale_sqrtFamily]
  have h4 := mul_le_mul h3 h0 (by norm_num) ((Real.exp_nonneg _).trans h3)
  linarith

end ReflectedFiber.Collapse
