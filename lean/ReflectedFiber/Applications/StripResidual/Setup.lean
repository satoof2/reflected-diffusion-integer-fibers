import ReflectedFiber.Applications.StripSpeed.TableTime
import ReflectedFiber.Applications.StripSpeed.Effective
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Setup for the strip corrector and dual energy norm (Chapter 52)

Defines the strip parameters (`h`, `N`, `η`, `δ`, `p`, `D`), the corrected cosine test functions
`u_k`, the walk transition matrix `P_box` transported from `StripSpeed.D` / `Walk.transition`,
the scaled generator `A_op = N^2 (I - P_box)`, the uniform probability inner product, the energy
norm `‖·‖_+`, the dual norm `‖·‖_-`, and their eigenbasis weights.
-/

namespace ReflectedFiber.Applications.StripResidual

open Finset Matrix
open ReflectedFiber.Applications.StripSpeed

noncomputable section

/-! ### Strip parameters and test functions -/

/-- Number of transverse layers `h = m + 1`. -/
def h (m : ℕ) : ℝ := (m : ℝ) + 1

/-- Number of longitudinal positions `N = n + 1`. -/
def N (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Aspect ratio `η = h / N`. -/
def eta (m n : ℕ) : ℝ := h m / N n

/-- Target error scale `δ = N⁻¹ + η^(3/2)`. -/
def delta (m n : ℕ) : ℝ := (N n)⁻¹ + (eta m n) ^ ((3 : ℝ) / 2)

/-- Signed proposal probability `p = 1/12`. -/
def p : ℝ := 1 / 12

/-- Transverse centering `b_a = (a - m / 2) / 2`. -/
def b (m a : ℕ) : ℝ := ((a : ℝ) - (m : ℝ) / 2) / 2

/-- Corrected longitudinal coordinate `x_{a,j} = (j + 1/2 + b_a) / N`. -/
def coord (m n a j : ℕ) : ℝ := ((j : ℝ) + 1 / 2 + b m a) / N n

/-- Normalized cosine mode `f_0 = 1`, `f_k(x) = √2 cos(k π x)` for `k > 0`. -/
def modeFn (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2 * Real.cos ((k : ℝ) * Real.pi * x)

/-- Corrected test function `u_k(a, j) = f_k(x_{a,j})` on `Box m n`. -/
def testFn (m n k : ℕ) (z : Box m n) : ℝ :=
  modeFn k (coord m n z.1.val z.2.val)

/-- Target eigenvalue `ν_k = D π^2 k^2`, where `D = StripSpeed.speed m`. -/
def nu (m k : ℕ) : ℝ := speed m * Real.pi ^ 2 * (k : ℝ) ^ 2

theorem h_pos (m : ℕ) : 0 < h m := by unfold h; positivity

theorem h_ge_one (m : ℕ) : 1 ≤ h m := by unfold h; linarith [Nat.cast_nonneg (α := ℝ) m]

theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem N_ge_one (n : ℕ) : 1 ≤ N n := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]

theorem eta_pos (m n : ℕ) : 0 < eta m n := div_pos (h_pos m) (N_pos n)

theorem eta_le_one {m n : ℕ} (hmn : m ≤ n) : eta m n ≤ 1 := by
  unfold eta h N
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.add_le_add_right hmn 1

theorem eta_rpow_three_halves (m n : ℕ) :
    (eta m n) ^ ((3 : ℝ) / 2) = eta m n * Real.sqrt (eta m n) := by
  have hη : 0 ≤ eta m n := le_of_lt (eta_pos m n)
  rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (eta_pos m n),
    Real.rpow_one, Real.sqrt_eq_rpow]

theorem delta_pos (m n : ℕ) : 0 < delta m n := by
  unfold delta
  have h1 : 0 < (N n)⁻¹ := inv_pos.mpr (N_pos n)
  have h2 : 0 < (eta m n) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (eta_pos m n) _
  linarith

theorem speed_eq_p (m : ℕ) :
    speed m = p * (1 + (m : ℝ) / (2 * h m)) := by
  unfold speed p h
  have hh : (m : ℝ) + 1 ≠ 0 := ne_of_gt (h_pos m)
  field_simp
  ring

/-! ### Transition matrix and scaled generator on `Box m n` -/

/-- The half-lazy transition matrix on `Box m n`, matching `StripSpeed.D` and `Walk.transition`. -/
def P_box (m n : ℕ) : Matrix (Box m n) (Box m n) ℝ := fun z w =>
  Walk.transition StripSpeed.D ![(m : ℤ), (n : ℤ)] (encode m n z) (encode m n w)

/-- Compatibility with `StripSpeed.tableP` under `StripSpeed.rectangle`. -/
theorem P_box_eq_tableP {m n : ℕ} (hmn : m ≤ n) (x y : Table m n) :
    P_box m n (rectangle hmn x) (rectangle hmn y) = tableP hmn x y := by
  unfold P_box tableP
  exact probability hmn x y

theorem P_box_symm (m n : ℕ) (z w : Box m n) : P_box m n z w = P_box m n w z := by
  unfold P_box
  exact Walk.transition_comm (D := StripSpeed.D) (b := ![(m : ℤ), (n : ℤ)])
    (encode m n z) (encode m n w)

theorem P_box_nonneg (m n : ℕ) (z w : Box m n) : 0 ≤ P_box m n z w := by
  unfold P_box
  exact Walk.transition_nonneg (encode m n z) (encode m n w)

theorem P_box_sum_row (m n : ℕ) (z : Box m n) : ∑ w : Box m n, P_box m n z w = 1 := by
  unfold P_box
  letI : Fintype (X m n) := Fintype.ofEquiv (Box m n) (encode m n)
  rw [Equiv.sum_comp (encode m n) (fun w => Walk.transition StripSpeed.D ![(m : ℤ), (n : ℤ)] (encode m n z) w)]
  exact Walk.sum_transition (encode m n z)

/-- Adjacency predicate on `Box m n`: one of the six signed steps `(±1,0),(0,±1),(±1,∓1)`. -/
def boxAdj {m n : ℕ} (z w : Box m n) : Prop :=
  step ((w.1.val : ℤ) - z.1.val) ((w.2.val : ℤ) - z.2.val) ∨
  step ((z.1.val : ℤ) - w.1.val) ((z.2.val : ℤ) - w.2.val)

instance {m n : ℕ} : DecidableRel (@boxAdj m n) := fun z w => by
  unfold boxAdj step; infer_instance

theorem boxAdj_iff_graph {m n : ℕ} (z w : Box m n) :
    boxAdj z w ↔ (StripSpeed.D.fiberGraph ![(m : ℤ), (n : ℤ)]).Adj (encode m n z) (encode m n w) := by
  rw [MoveData.fiberGraph_adj, forward, forward]
  rfl

theorem P_box_of_ne {m n : ℕ} {z w : Box m n} (hzw : z ≠ w) :
    P_box m n z w = if boxAdj z w then p else 0 := by
  unfold P_box p
  rw [Walk.transition_of_ne ((encode m n).injective.ne hzw), ← boxAdj_iff_graph]
  have hs : StripSpeed.D.s = 3 := by decide
  rw [hs]
  norm_num

/-- Scaled positive operator `A = N^2 (I - P)` on `Box m n`. -/
def A_op (m n : ℕ) (v : Box m n → ℝ) (z : Box m n) : ℝ :=
  (N n) ^ 2 * (v z - ∑ w : Box m n, P_box m n z w * v w)

theorem A_op_eq_sum_diff (m n : ℕ) (v : Box m n → ℝ) (z : Box m n) :
    A_op m n v z = (N n) ^ 2 * ∑ w : Box m n, P_box m n z w * (v z - v w) := by
  unfold A_op
  congr 1
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, P_box_sum_row, one_mul]

theorem A_op_eq_adj_sum (m n : ℕ) (v : Box m n → ℝ) (z : Box m n) :
    A_op m n v z = p * (N n) ^ 2 * ∑ w : Box m n, if boxAdj z w then v z - v w else 0 := by
  rw [A_op_eq_sum_diff, mul_comm p ((N n) ^ 2), mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hzw : z = w
  · subst hzw
    have hna : ¬ boxAdj z z := by simp [boxAdj, step]
    simp [hna]
  · rw [P_box_of_ne hzw]
    split_ifs <;> ring

/-- Explicit neighbor formula for `A_op v (a, j)` separating horizontal, vertical, and diagonal
edges. -/
theorem A_op_explicit (m n : ℕ) (v : Box m n → ℝ) (a : Fin (m + 1)) (j : Fin (n + 1)) :
    A_op m n v (a, j) = p * (N n) ^ 2 * (
      (if hj : j.val + 1 < n + 1 then v (a, j) - v (a, ⟨j.val + 1, hj⟩) else 0) +
      (if hj : 0 < j.val then v (a, j) - v (a, ⟨j.val - 1, by omega⟩) else 0) +
      (if ha : a.val + 1 < m + 1 then v (a, j) - v (⟨a.val + 1, ha⟩, j) else 0) +
      (if ha : 0 < a.val then v (a, j) - v (⟨a.val - 1, by omega⟩, j) else 0) +
      (if h : a.val + 1 < m + 1 ∧ 0 < j.val then
        v (a, j) - v (⟨a.val + 1, h.1⟩, ⟨j.val - 1, by omega⟩) else 0) +
      (if h : 0 < a.val ∧ j.val + 1 < n + 1 then
        v (a, j) - v (⟨a.val - 1, by omega⟩, ⟨j.val + 1, h.2⟩) else 0)) := by
  rw [A_op_eq_adj_sum]
  congr 1
  let d1 (w : Box m n) : Prop := w.1.val = a.val ∧ w.2.val = j.val + 1
  let d2 (w : Box m n) : Prop := w.1.val = a.val ∧ w.2.val + 1 = j.val
  let d3 (w : Box m n) : Prop := w.1.val = a.val + 1 ∧ w.2.val = j.val
  let d4 (w : Box m n) : Prop := w.1.val + 1 = a.val ∧ w.2.val = j.val
  let d5 (w : Box m n) : Prop := w.1.val = a.val + 1 ∧ w.2.val + 1 = j.val
  let d6 (w : Box m n) : Prop := w.1.val + 1 = a.val ∧ w.2.val = j.val + 1
  have hsplit : ∀ w : Box m n,
      (if boxAdj (a, j) w then v (a, j) - v w else 0) =
      (if d1 w then v (a, j) - v w else 0) +
      (if d2 w then v (a, j) - v w else 0) +
      (if d3 w then v (a, j) - v w else 0) +
      (if d4 w then v (a, j) - v w else 0) +
      (if d5 w then v (a, j) - v w else 0) +
      (if d6 w then v (a, j) - v w else 0) := by
    intro w
    have hiff : boxAdj (a, j) w ↔ d1 w ∨ d2 w ∨ d3 w ∨ d4 w ∨ d5 w ∨ d6 w := by
      simp only [boxAdj, step, d1, d2, d3, d4, d5, d6]
      omega
    by_cases h1 : d1 w <;> by_cases h2 : d2 w <;> by_cases h3 : d3 w <;>
      by_cases h4 : d4 w <;> by_cases h5 : d5 w <;> by_cases h6 : d6 w
    all_goals
      try (simp only [d1, d2, d3, d4, d5, d6] at *; omega)
    all_goals
      simp [hiff, h1, h2, h3, h4, h5, h6]
  simp_rw [hsplit, sum_add_distrib]
  have s1 : (∑ w : Box m n, if d1 w then v (a, j) - v w else 0) =
      if hj : j.val + 1 < n + 1 then v (a, j) - v (a, ⟨j.val + 1, hj⟩) else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single (a, ⟨j.val + 1, hj⟩)]
      · simp [d1]
      · intro w _ hw
        have : ¬ d1 w := fun hd => hw (Prod.ext (Fin.ext hd.1) (Fin.ext hd.2))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d1 w := fun hd => hj (hd.2 ▸ w.2.isLt)
      simp [this]
  have s2 : (∑ w : Box m n, if d2 w then v (a, j) - v w else 0) =
      if hj : 0 < j.val then v (a, j) - v (a, ⟨j.val - 1, by omega⟩) else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single (a, ⟨j.val - 1, by omega⟩)]
      · simp [d2]; omega
      · intro w _ hw
        have : ¬ d2 w := fun hd => by
          simp only [d2] at hd
          exact hw (Prod.ext (Fin.ext hd.1) (Fin.ext (by simp; omega)))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d2 w := fun hd => by simp only [d2] at hd; omega
      simp [this]
  have s3 : (∑ w : Box m n, if d3 w then v (a, j) - v w else 0) =
      if ha : a.val + 1 < m + 1 then v (a, j) - v (⟨a.val + 1, ha⟩, j) else 0 := by
    split_ifs with ha
    · rw [Finset.sum_eq_single (⟨a.val + 1, ha⟩, j)]
      · simp [d3]
      · intro w _ hw
        have : ¬ d3 w := fun hd => hw (Prod.ext (Fin.ext hd.1) (Fin.ext hd.2))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d3 w := fun hd => ha (hd.1 ▸ w.1.isLt)
      simp [this]
  have s4 : (∑ w : Box m n, if d4 w then v (a, j) - v w else 0) =
      if ha : 0 < a.val then v (a, j) - v (⟨a.val - 1, by omega⟩, j) else 0 := by
    split_ifs with ha
    · rw [Finset.sum_eq_single (⟨a.val - 1, by omega⟩, j)]
      · simp [d4]; omega
      · intro w _ hw
        have : ¬ d4 w := fun hd => by
          simp only [d4] at hd
          exact hw (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext hd.2))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d4 w := fun hd => by simp only [d4] at hd; omega
      simp [this]
  have s5 : (∑ w : Box m n, if d5 w then v (a, j) - v w else 0) =
      if h : a.val + 1 < m + 1 ∧ 0 < j.val then
        v (a, j) - v (⟨a.val + 1, h.1⟩, ⟨j.val - 1, by omega⟩) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨a.val + 1, h.1⟩, ⟨j.val - 1, by omega⟩)]
      · simp [d5]; omega
      · intro w _ hw
        have : ¬ d5 w := fun hd => by
          simp only [d5] at hd
          exact hw (Prod.ext (Fin.ext hd.1) (Fin.ext (by simp; omega)))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d5 w := fun hd => h ⟨hd.1 ▸ w.1.isLt, by simp only [d5] at hd; omega⟩
      simp [this]
  have s6 : (∑ w : Box m n, if d6 w then v (a, j) - v w else 0) =
      if h : 0 < a.val ∧ j.val + 1 < n + 1 then
        v (a, j) - v (⟨a.val - 1, by omega⟩, ⟨j.val + 1, h.2⟩) else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨a.val - 1, by omega⟩, ⟨j.val + 1, h.2⟩)]
      · simp [d6]; omega
      · intro w _ hw
        have : ¬ d6 w := fun hd => by
          simp only [d6] at hd
          exact hw (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext hd.2))
        simp [this]
      · simp
    · refine sum_eq_zero fun w _ => ?_
      have : ¬ d6 w := fun hd => h ⟨by simp only [d6] at hd; omega, hd.2 ▸ w.2.isLt⟩
      simp [this]
  rw [s1, s2, s3, s4, s5, s6]

/-! ### Inner product, energy norm, and dual norm -/

/-- Uniform probability inner product on `Box m n`. -/
def uinner {m n : ℕ} (u v : Box m n → ℝ) : ℝ :=
  (h m * N n)⁻¹ * ∑ z : Box m n, u z * v z

/-- Squared `L^2` norm under the uniform probability measure. -/
def L2NormSq {m n : ℕ} (v : Box m n → ℝ) : ℝ := uinner v v

/-- `L^2` norm under the uniform probability measure. -/
def L2Norm {m n : ℕ} (v : Box m n → ℝ) : ℝ := Real.sqrt (L2NormSq v)

/-- Dirichlet energy `⟪A v, v⟫ = (p N / h) ∑_{{z,w}} (v_z - v_w)^2`. -/
def energy {m n : ℕ} (v : Box m n → ℝ) : ℝ :=
  (p * N n / h m) * (
    (∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2) +
    (∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2) +
    (∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2))

/-- Squared energy norm `‖v‖_+^2 = ‖v‖_2^2 + ⟪A v, v⟫`. -/
def plusNormSq {m n : ℕ} (v : Box m n → ℝ) : ℝ :=
  L2NormSq v + energy v

/-- Energy norm `‖v‖_+ = √(‖v‖_+^2)`. -/
def plusNorm {m n : ℕ} (v : Box m n → ℝ) : ℝ :=
  Real.sqrt (plusNormSq v)

/-- Dual energy norm `‖r‖_- = sup_{‖v‖_+ ≤ 1} |⟪r, v⟫|`. -/
def dualNorm {m n : ℕ} (r : Box m n → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ v : Box m n → ℝ, plusNorm v ≤ 1 ∧ t = |uinner r v|}

theorem uinner_comm {m n : ℕ} (u v : Box m n → ℝ) : uinner u v = uinner v u := by
  unfold uinner
  congr 1
  exact sum_congr rfl fun z _ => mul_comm _ _

theorem uinner_add_left {m n : ℕ} (u₁ u₂ v : Box m n → ℝ) :
    uinner (fun z => u₁ z + u₂ z) v = uinner u₁ v + uinner u₂ v := by
  unfold uinner
  simp_rw [add_mul, sum_add_distrib, mul_add]

theorem uinner_sub_left {m n : ℕ} (u₁ u₂ v : Box m n → ℝ) :
    uinner (fun z => u₁ z - u₂ z) v = uinner u₁ v - uinner u₂ v := by
  unfold uinner
  simp_rw [sub_mul, sum_sub_distrib, mul_sub]

theorem uinner_neg_left {m n : ℕ} (u v : Box m n → ℝ) :
    uinner (fun z => -u z) v = -uinner u v := by
  unfold uinner
  simp_rw [neg_mul, sum_neg_distrib, mul_neg]

theorem uinner_smul_left {m n : ℕ} (c : ℝ) (u v : Box m n → ℝ) :
    uinner (fun z => c * u z) v = c * uinner u v := by
  unfold uinner
  simp_rw [mul_assoc, ← mul_sum]
  ring

theorem uinner_smul_right {m n : ℕ} (c : ℝ) (u v : Box m n → ℝ) :
    uinner u (fun z => c * v z) = c * uinner u v := by
  rw [uinner_comm, uinner_smul_left, uinner_comm]

theorem uinner_zero_left {m n : ℕ} (v : Box m n → ℝ) :
    uinner (fun _ => 0) v = 0 := by
  simp [uinner]

theorem L2NormSq_nonneg {m n : ℕ} (v : Box m n → ℝ) : 0 ≤ L2NormSq v := by
  unfold L2NormSq uinner
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (le_of_lt (h_pos m)) (le_of_lt (N_pos n)))) ?_
  exact sum_nonneg fun z _ => mul_self_nonneg (v z)

theorem energy_nonneg {m n : ℕ} (v : Box m n → ℝ) : 0 ≤ energy v := by
  unfold energy p
  have hh : 0 < h m := h_pos m
  have hN : 0 < N n := N_pos n
  refine mul_nonneg (by positivity) ?_
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem plusNormSq_nonneg {m n : ℕ} (v : Box m n → ℝ) : 0 ≤ plusNormSq v :=
  add_nonneg (L2NormSq_nonneg v) (energy_nonneg v)

theorem plusNorm_nonneg {m n : ℕ} (v : Box m n → ℝ) : 0 ≤ plusNorm v :=
  Real.sqrt_nonneg _

theorem L2NormSq_le_plusNormSq {m n : ℕ} (v : Box m n → ℝ) :
    L2NormSq v ≤ plusNormSq v :=
  le_add_of_nonneg_right (energy_nonneg v)

theorem energy_le_plusNormSq {m n : ℕ} (v : Box m n → ℝ) :
    energy v ≤ plusNormSq v :=
  le_add_of_nonneg_left (L2NormSq_nonneg v)

theorem plusNormSq_smul {m n : ℕ} (c : ℝ) (v : Box m n → ℝ) :
    plusNormSq (fun z => c * v z) = c ^ 2 * plusNormSq v := by
  unfold plusNormSq L2NormSq uinner energy
  have h1 : (∑ z : Box m n, (c * v z) * (c * v z)) = c ^ 2 * ∑ z : Box m n, v z * v z := by
    rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
  have h2 : (∑ a : Fin (m + 1), ∑ j : Fin n, (c * v (a, j.succ) - c * v (a, j.castSucc)) ^ 2) =
      c ^ 2 * ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  have h3 : (∑ j : Fin (n + 1), ∑ a : Fin m, (c * v (a.succ, j) - c * v (a.castSucc, j)) ^ 2) =
      c ^ 2 * ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
  have h4 : (∑ a : Fin m, ∑ j : Fin n,
      (c * v (a.succ, j.castSucc) - c * v (a.castSucc, j.succ)) ^ 2) =
      c ^ 2 * ∑ a : Fin m, ∑ j : Fin n,
        (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3, h4]
  ring

theorem plusNorm_smul {m n : ℕ} (c : ℝ) (v : Box m n → ℝ) :
    plusNorm (fun z => c * v z) = |c| * plusNorm v := by
  unfold plusNorm
  rw [plusNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem plusNorm_eq_zero_iff {m n : ℕ} (v : Box m n → ℝ) :
    plusNorm v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hsq : plusNormSq v = 0 := by
      have := congrArg (· ^ 2) hv
      simpa [plusNorm, Real.sq_sqrt (plusNormSq_nonneg v)] using this
    have hl2 : L2NormSq v = 0 := by
      unfold plusNormSq at hsq
      exact le_antisymm (by linarith [energy_nonneg v]) (L2NormSq_nonneg v)
    unfold L2NormSq uinner at hl2
    have hinv : (h m * N n)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (ne_of_gt (h_pos m)) (ne_of_gt (N_pos n)))
    have hsum : ∑ z : Box m n, v z * v z = 0 := (mul_eq_zero.mp hl2).resolve_left hinv
    funext z
    have hz := (sum_eq_zero_iff_of_nonneg (fun w _ => mul_self_nonneg (v w))).mp hsum z (mem_univ z)
    exact mul_self_eq_zero.mp hz
  · rintro rfl
    have h1 : L2NormSq (0 : Box m n → ℝ) = 0 := by simp [L2NormSq, uinner]
    have h2 : energy (0 : Box m n → ℝ) = 0 := by simp [energy]
    unfold plusNorm plusNormSq
    rw [h1, h2]
    simp

/-- Symmetry of `A_op` with respect to `uinner`. -/
theorem uinner_A_op_symm (m n : ℕ) (u v : Box m n → ℝ) :
    uinner (A_op m n u) v = uinner u (A_op m n v) := by
  unfold uinner A_op
  congr 1
  simp_rw [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun z _ => by ring
  · calc ∑ z : Box m n, (N n) ^ 2 * (∑ w : Box m n, P_box m n z w * u w) * v z
        = ∑ z : Box m n, ∑ w : Box m n, (N n) ^ 2 * P_box m n z w * u w * v z := by
          refine sum_congr rfl fun z _ => ?_
          rw [mul_sum, sum_mul]; refine sum_congr rfl fun w _ => by ring
      _ = ∑ w : Box m n, ∑ z : Box m n, (N n) ^ 2 * P_box m n w z * u w * v z := by
          rw [sum_comm]
          refine sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [P_box_symm]
      _ = ∑ w : Box m n, u w * ((N n) ^ 2 * ∑ z : Box m n, P_box m n w z * v z) := by
          refine sum_congr rfl fun w _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun z _ => by ring

/-- Exact identity `⟪A v, v⟫ = energy v`. -/
theorem uinner_A_op_self (m n : ℕ) (v : Box m n → ℝ) :
    uinner (A_op m n v) v = energy v := by
  have h1 : uinner (A_op m n v) v =
      (h m * N n)⁻¹ * (p * (N n) ^ 2) *
        ((1 / 2 : ℝ) * ∑ z : Box m n, ∑ w : Box m n,
          if boxAdj z w then (v z - v w) ^ 2 else 0) := by
    unfold uinner
    simp_rw [A_op_eq_adj_sum, mul_assoc (p * (N n) ^ 2), ← mul_sum]
    rw [← mul_assoc]
    congr 1
    have hsym : (∑ z : Box m n, (∑ w : Box m n, if boxAdj z w then v z - v w else 0) * v z) =
        ∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) * v z else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun w _ => by split_ifs <;> ring
    have hswap : (∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) * v z else 0) =
        ∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v w - v z) * v w else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      have : boxAdj w z ↔ boxAdj z w := by unfold boxAdj; exact or_comm
      simp [this]
    have hadd : 2 * (∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) * v z else 0) =
        ∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) ^ 2 else 0 := by
      calc 2 * (∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) * v z else 0)
          = (∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) * v z else 0) +
            (∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v w - v z) * v w else 0) := by
            rw [two_mul, ← hswap]
        _ = ∑ z : Box m n, ∑ w : Box m n, if boxAdj z w then (v z - v w) ^ 2 else 0 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun z _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [hsym]
    linarith
  rw [h1]
  have hcoeff : (h m * N n)⁻¹ * (p * (N n) ^ 2) = p * N n / h m := by
    have hh : h m ≠ 0 := ne_of_gt (h_pos m)
    have hN : N n ≠ 0 := ne_of_gt (N_pos n)
    field_simp
  rw [hcoeff]
  unfold energy
  congr 1
  -- Decompose the ordered adjacency sum into the 6 directed edge families
  have hsplit : ∀ z w : Box m n,
      (if boxAdj z w then (v z - v w) ^ 2 else 0) =
      (if w.1 = z.1 ∧ w.2.val = z.2.val + 1 then (v z - v w) ^ 2 else 0) +
      (if w.1 = z.1 ∧ z.2.val = w.2.val + 1 then (v z - v w) ^ 2 else 0) +
      (if w.1.val = z.1.val + 1 ∧ w.2 = z.2 then (v z - v w) ^ 2 else 0) +
      (if z.1.val = w.1.val + 1 ∧ w.2 = z.2 then (v z - v w) ^ 2 else 0) +
      (if w.1.val = z.1.val + 1 ∧ z.2.val = w.2.val + 1 then (v z - v w) ^ 2 else 0) +
      (if z.1.val = w.1.val + 1 ∧ w.2.val = z.2.val + 1 then (v z - v w) ^ 2 else 0) := by
    intro z w
    have hiff : boxAdj z w ↔
        (w.1 = z.1 ∧ w.2.val = z.2.val + 1) ∨
        (w.1 = z.1 ∧ z.2.val = w.2.val + 1) ∨
        (w.1.val = z.1.val + 1 ∧ w.2 = z.2) ∨
        (z.1.val = w.1.val + 1 ∧ w.2 = z.2) ∨
        (w.1.val = z.1.val + 1 ∧ z.2.val = w.2.val + 1) ∨
        (z.1.val = w.1.val + 1 ∧ w.2.val = z.2.val + 1) := by
      simp only [boxAdj, step, Fin.ext_iff]
      omega
    have hsplit_aux : ∀ (P1 P2 P3 P4 P5 P6 : Prop) [Decidable P1] [Decidable P2] [Decidable P3]
        [Decidable P4] [Decidable P5] [Decidable P6] (x : ℝ),
        (P1 → ¬P2 ∧ ¬P3 ∧ ¬P4 ∧ ¬P5 ∧ ¬P6) →
        (P2 → ¬P3 ∧ ¬P4 ∧ ¬P5 ∧ ¬P6) →
        (P3 → ¬P4 ∧ ¬P5 ∧ ¬P6) →
        (P4 → ¬P5 ∧ ¬P6) →
        (P5 → ¬P6) →
        (if P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5 ∨ P6 then x else 0) =
        (if P1 then x else 0) + (if P2 then x else 0) + (if P3 then x else 0) +
        (if P4 then x else 0) + (if P5 then x else 0) + (if P6 then x else 0) := by
      intro P1 P2 P3 P4 P5 P6 _ _ _ _ _ _ x hp1 hp2 hp3 hp4 hp5
      by_cases p1 : P1
      · obtain ⟨n2, n3, n4, n5, n6⟩ := hp1 p1; simp [p1, n2, n3, n4, n5, n6]
      · by_cases p2 : P2
        · obtain ⟨n3, n4, n5, n6⟩ := hp2 p2; simp [p1, p2, n3, n4, n5, n6]
        · by_cases p3 : P3
          · obtain ⟨n4, n5, n6⟩ := hp3 p3; simp [p1, p2, p3, n4, n5, n6]
          · by_cases p4 : P4
            · obtain ⟨n5, n6⟩ := hp4 p4; simp [p1, p2, p3, p4, n5, n6]
            · by_cases p5 : P5
              · have n6 := hp5 p5; simp [p1, p2, p3, p4, p5, n6]
              · by_cases p6 : P6 <;> simp [p1, p2, p3, p4, p5, p6]
    rw [if_congr hiff rfl rfl]
    refine hsplit_aux _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · intro h; simp only [Fin.ext_iff] at h ⊢; omega
    · intro h; simp only [Fin.ext_iff] at h ⊢; omega
    · intro h; simp only [Fin.ext_iff] at h ⊢; omega
    · intro h; simp only [Fin.ext_iff] at h ⊢; omega
    · intro h; omega
  simp_rw [hsplit, sum_add_distrib]
  -- Pair each forward family with its reverse
  have hpair1 : (∑ z : Box m n, ∑ w : Box m n,
        if w.1 = z.1 ∧ z.2.val = w.2.val + 1 then (v z - v w) ^ 2 else 0) =
      ∑ z : Box m n, ∑ w : Box m n,
        if w.1 = z.1 ∧ w.2.val = z.2.val + 1 then (v z - v w) ^ 2 else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    by_cases h : w.1 = z.1 ∧ w.2.val = z.2.val + 1
    · have h' : z.1 = w.1 ∧ w.2.val = z.2.val + 1 := ⟨h.1.symm, h.2⟩
      rw [if_pos h', if_pos h]; ring
    · have h' : ¬ (z.1 = w.1 ∧ w.2.val = z.2.val + 1) := fun hx => h ⟨hx.1.symm, hx.2⟩
      rw [if_neg h', if_neg h]
  have hpair2 : (∑ z : Box m n, ∑ w : Box m n,
        if z.1.val = w.1.val + 1 ∧ w.2 = z.2 then (v z - v w) ^ 2 else 0) =
      ∑ z : Box m n, ∑ w : Box m n,
        if w.1.val = z.1.val + 1 ∧ w.2 = z.2 then (v z - v w) ^ 2 else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    by_cases h : w.1.val = z.1.val + 1 ∧ w.2 = z.2
    · have h' : w.1.val = z.1.val + 1 ∧ z.2 = w.2 := ⟨h.1, h.2.symm⟩
      rw [if_pos h', if_pos h]; ring
    · have h' : ¬ (w.1.val = z.1.val + 1 ∧ z.2 = w.2) := fun hx => h ⟨hx.1, hx.2.symm⟩
      rw [if_neg h', if_neg h]
  have hpair3 : (∑ z : Box m n, ∑ w : Box m n,
        if z.1.val = w.1.val + 1 ∧ w.2.val = z.2.val + 1 then (v z - v w) ^ 2 else 0) =
      ∑ z : Box m n, ∑ w : Box m n,
        if w.1.val = z.1.val + 1 ∧ z.2.val = w.2.val + 1 then (v z - v w) ^ 2 else 0 := by
    rw [sum_comm]; refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    by_cases h : w.1.val = z.1.val + 1 ∧ z.2.val = w.2.val + 1
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]
  rw [hpair1, hpair2, hpair3]
  -- Evaluate each of the 3 canonical edge sums
  have he1 : (∑ z : Box m n, ∑ w : Box m n,
        if w.1 = z.1 ∧ w.2.val = z.2.val + 1 then (v z - v w) ^ 2 else 0) =
      ∑ a : Fin (m + 1), ∑ j : Fin n, (v (a, j.succ) - v (a, j.castSucc)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ w : Box m n,
        if w.1 = a ∧ w.2.val = (Fin.last n).val + 1 then (v (a, Fin.last n) - v w) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun w _ => ?_
      have hne : ¬ (w.1 = a ∧ w.2.val = (Fin.last n).val + 1) := fun h => by
        have := w.2.isLt; simp [Fin.last] at h; omega
      exact if_neg hne
    rw [hlast, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (a, j.succ)]
    · rw [if_pos ⟨rfl, rfl⟩]; ring
    · intro w _ hw
      have hne : ¬ (w.1 = a ∧ w.2.val = j.castSucc.val + 1) := fun h =>
        hw (Prod.ext h.1 (Fin.ext (by simp [h.2])))
      exact if_neg hne
    · intro hmem; exact absurd (mem_univ _) hmem
  have he2 : (∑ z : Box m n, ∑ w : Box m n,
        if w.1.val = z.1.val + 1 ∧ w.2 = z.2 then (v z - v w) ^ 2 else 0) =
      ∑ j : Fin (n + 1), ∑ a : Fin m, (v (a.succ, j) - v (a.castSucc, j)) ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ w : Box m n,
        if w.1.val = (Fin.last m).val + 1 ∧ w.2 = j then (v (Fin.last m, j) - v w) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun w _ => ?_
      have hne : ¬ (w.1.val = (Fin.last m).val + 1 ∧ w.2 = j) := fun h => by
        have := w.1.isLt; simp [Fin.last] at h; omega
      exact if_neg hne
    rw [hlast, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (a.succ, j)]
    · rw [if_pos ⟨rfl, rfl⟩]; ring
    · intro w _ hw
      have hne : ¬ (w.1.val = a.castSucc.val + 1 ∧ w.2 = j) := fun h =>
        hw (Prod.ext (Fin.ext (by simp [h.1])) h.2)
      exact if_neg hne
    · intro hmem; exact absurd (mem_univ _) hmem
  have he3 : (∑ z : Box m n, ∑ w : Box m n,
        if w.1.val = z.1.val + 1 ∧ z.2.val = w.2.val + 1 then (v z - v w) ^ 2 else 0) =
      ∑ a : Fin m, ∑ j : Fin n, (v (a.succ, j.castSucc) - v (a.castSucc, j.succ)) ^ 2 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlasta : (∑ j : Fin (n + 1), ∑ w : Box m n,
        if w.1.val = (Fin.last m).val + 1 ∧ j.val = w.2.val + 1 then
          (v (Fin.last m, j) - v w) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun j _ => sum_eq_zero fun w _ => ?_
      have hne : ¬ (w.1.val = (Fin.last m).val + 1 ∧ j.val = w.2.val + 1) := fun h => by
        have := w.1.isLt; simp [Fin.last] at h; omega
      exact if_neg hne
    rw [hlasta, add_zero]
    refine sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succ]
    have h0 : (∑ w : Box m n,
        if w.1.val = a.castSucc.val + 1 ∧ (0 : Fin (n + 1)).val = w.2.val + 1 then
          (v (a.castSucc, 0) - v w) ^ 2 else 0) = 0 := by
      refine sum_eq_zero fun w _ => ?_
      have hne : ¬ (w.1.val = a.castSucc.val + 1 ∧ (0 : Fin (n + 1)).val = w.2.val + 1) := by
        simp
      exact if_neg hne
    rw [h0, zero_add]
    refine sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (a.succ, j.castSucc)]
    · rw [if_pos ⟨rfl, rfl⟩]; ring
    · intro w _ hw
      have hne : ¬ (w.1.val = a.castSucc.val + 1 ∧ j.succ.val = w.2.val + 1) := fun h => by
        have h1 : w.1.val = a.val + 1 := h.1
        have h2 : j.val + 1 = w.2.val + 1 := h.2
        exact hw (Prod.ext (Fin.ext (by simp [h1])) (Fin.ext (by simp; omega)))
      exact if_neg hne
    · intro hmem; exact absurd (mem_univ _) hmem
  rw [he1, he2, he3]
  ring

theorem plusNormSq_eq_inner (m n : ℕ) (v : Box m n → ℝ) :
    plusNormSq v = uinner v v + uinner (A_op m n v) v := by
  rw [plusNormSq, L2NormSq, uinner_A_op_self]

/-! ### Cauchy-Schwarz and dual norm properties -/

theorem abs_uinner_le_L2 {m n : ℕ} (u v : Box m n → ℝ) :
    |uinner u v| ≤ L2Norm u * L2Norm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Box m n)) u v
  have hc : 0 < (h m * N n)⁻¹ := inv_pos.mpr (mul_pos (h_pos m) (N_pos n))
  have hsq : (uinner u v) ^ 2 ≤ L2NormSq u * L2NormSq v := by
    unfold uinner L2NormSq
    calc ((h m * N n)⁻¹ * ∑ z : Box m n, u z * v z) ^ 2
        = ((h m * N n)⁻¹) ^ 2 * (∑ z : Box m n, u z * v z) ^ 2 := by ring
      _ ≤ ((h m * N n)⁻¹) ^ 2 * ((∑ z : Box m n, u z ^ 2) * (∑ z : Box m n, v z ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((h m * N n)⁻¹ * ∑ z : Box m n, u z * u z) *
            ((h m * N n)⁻¹ * ∑ z : Box m n, v z * v z) := by
          simp_rw [sq]; ring
  rw [← Real.sqrt_sq_eq_abs, L2Norm, L2Norm, ← Real.sqrt_mul (L2NormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

private theorem dualSet_bddAbove {m n : ℕ} (r : Box m n → ℝ) :
    BddAbove {t : ℝ | ∃ v : Box m n → ℝ, plusNorm v ≤ 1 ∧ t = |uinner r v|} := by
  refine ⟨L2Norm r, ?_⟩
  rintro t ⟨v, hv, rfl⟩
  calc |uinner r v| ≤ L2Norm r * L2Norm v := abs_uinner_le_L2 r v
    _ ≤ L2Norm r * plusNorm v :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (L2NormSq_le_plusNormSq v)) (Real.sqrt_nonneg _)
    _ ≤ L2Norm r * 1 := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
    _ = L2Norm r := mul_one _

private theorem dualSet_nonempty {m n : ℕ} (r : Box m n → ℝ) :
    ({t : ℝ | ∃ v : Box m n → ℝ, plusNorm v ≤ 1 ∧ t = |uinner r v|}).Nonempty :=
  ⟨0, 0, by simp [plusNorm, plusNormSq, L2NormSq, uinner, energy], by simp [uinner]⟩

theorem dualNorm_nonneg {m n : ℕ} (r : Box m n → ℝ) : 0 ≤ dualNorm r := by
  unfold dualNorm
  exact le_csSup (dualSet_bddAbove r) ⟨0, by simp [plusNorm, plusNormSq, L2NormSq, uinner, energy],
    by simp [uinner]⟩

theorem abs_uinner_le_dualNorm {m n : ℕ} (r v : Box m n → ℝ) :
    |uinner r v| ≤ dualNorm r * plusNorm v := by
  by_cases hv : plusNorm v = 0
  · have hv0 : v = 0 := (plusNorm_eq_zero_iff v).mp hv
    subst hv0
    simp [uinner, hv]
  · have hvpos : 0 < plusNorm v := lt_of_le_of_ne (plusNorm_nonneg v) (Ne.symm hv)
    let w : Box m n → ℝ := fun z => (plusNorm v)⁻¹ * v z
    have hw : plusNorm w ≤ 1 := by
      rw [plusNorm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hv]
    have hmem : |uinner r w| ≤ dualNorm r :=
      le_csSup (dualSet_bddAbove r) ⟨w, hw, rfl⟩
    have hu : |uinner r w| = (plusNorm v)⁻¹ * |uinner r v| := by
      rw [uinner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hvpos)]
    rw [hu] at hmem
    have := mul_le_mul_of_nonneg_right hmem (le_of_lt hvpos)
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hv] at this

theorem dualNorm_le_of_bound {m n : ℕ} {r : Box m n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : Box m n → ℝ, |uinner r v| ≤ M * plusNorm v) :
    dualNorm r ≤ M := by
  unfold dualNorm
  refine csSup_le (dualSet_nonempty r) ?_
  rintro t ⟨v, hv, rfl⟩
  exact (h v).trans (by nlinarith)

theorem dualNorm_le_L2Norm {m n : ℕ} (r : Box m n → ℝ) :
    dualNorm r ≤ L2Norm r := by
  refine dualNorm_le_of_bound (Real.sqrt_nonneg _) fun v => ?_
  calc |uinner r v| ≤ L2Norm r * L2Norm v := abs_uinner_le_L2 r v
    _ ≤ L2Norm r * plusNorm v :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (L2NormSq_le_plusNormSq v)) (Real.sqrt_nonneg _)

theorem dualNorm_add_le {m n : ℕ} (r₁ r₂ : Box m n → ℝ) :
    dualNorm (fun z => r₁ z + r₂ z) ≤ dualNorm r₁ + dualNorm r₂ := by
  refine dualNorm_le_of_bound (add_nonneg (dualNorm_nonneg r₁) (dualNorm_nonneg r₂)) fun v => ?_
  rw [uinner_add_left]
  calc |uinner r₁ v + uinner r₂ v|
      ≤ |uinner r₁ v| + |uinner r₂ v| := abs_add_le _ _
    _ ≤ dualNorm r₁ * plusNorm v + dualNorm r₂ * plusNorm v :=
        add_le_add (abs_uinner_le_dualNorm r₁ v) (abs_uinner_le_dualNorm r₂ v)
    _ = (dualNorm r₁ + dualNorm r₂) * plusNorm v := by ring

theorem dualNorm_sub_le {m n : ℕ} (r₁ r₂ : Box m n → ℝ) :
    dualNorm (fun z => r₁ z - r₂ z) ≤ dualNorm r₁ + dualNorm r₂ := by
  refine dualNorm_le_of_bound (add_nonneg (dualNorm_nonneg r₁) (dualNorm_nonneg r₂)) fun v => ?_
  rw [uinner_sub_left]
  calc |uinner r₁ v - uinner r₂ v|
      ≤ |uinner r₁ v| + |uinner r₂ v| := abs_sub _ _
    _ ≤ dualNorm r₁ * plusNorm v + dualNorm r₂ * plusNorm v :=
        add_le_add (abs_uinner_le_dualNorm r₁ v) (abs_uinner_le_dualNorm r₂ v)
    _ = (dualNorm r₁ + dualNorm r₂) * plusNorm v := by ring

theorem dualNorm_neg {m n : ℕ} (r : Box m n → ℝ) :
    dualNorm (fun z => -r z) = dualNorm r := by
  unfold dualNorm
  congr 1; ext t; simp [uinner_neg_left]

/-! ### Eigenbasis weights for `‖·‖_+` and `‖·‖_-` (for Chapter 53) -/

/-- Orthonormal eigenbasis of `A_op` with respect to `uinner`. -/
structure Eigenbasis (m n : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  e : ι → (Box m n → ℝ)
  lam : ι → ℝ
  orthonormal : ∀ i j, uinner (e i) (e j) = if i = j then 1 else 0
  eigen : ∀ i z, A_op m n (e i) z = lam i * e i z
  complete : ∀ v z, v z = ∑ i, uinner v (e i) * e i z

attribute [instance] Eigenbasis.fintype Eigenbasis.decEq

theorem Eigenbasis.lam_nonneg {m n : ℕ} (B : Eigenbasis m n) (i : B.ι) : 0 ≤ B.lam i := by
  have h1 : uinner (A_op m n (B.e i)) (B.e i) = B.lam i := by
    have : A_op m n (B.e i) = fun z => B.lam i * B.e i z := funext (B.eigen i)
    rw [this, uinner_smul_left, B.orthonormal i i, if_pos rfl, mul_one]
  rw [← h1, uinner_A_op_self]
  exact energy_nonneg _

theorem Eigenbasis.uinner_expand {m n : ℕ} (B : Eigenbasis m n) (u v : Box m n → ℝ) :
    uinner u v = ∑ i, uinner u (B.e i) * uinner v (B.e i) := by
  have hv : v = fun z => ∑ i, uinner v (B.e i) * B.e i z := funext (B.complete v)
  conv_lhs => rw [hv]
  unfold uinner
  calc (h m * N n)⁻¹ * ∑ z : Box m n, u z * ∑ i, uinner v (B.e i) * B.e i z
      = (h m * N n)⁻¹ * ∑ i, uinner v (B.e i) * ∑ z : Box m n, u z * B.e i z := by
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        refine sum_congr rfl fun z _ => by ring
    _ = ∑ i, ((h m * N n)⁻¹ * ∑ z : Box m n, u z * B.e i z) * uinner v (B.e i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => by ring

theorem Eigenbasis.plusNormSq_eq {m n : ℕ} (B : Eigenbasis m n) (v : Box m n → ℝ) :
    plusNormSq v = ∑ i, (1 + B.lam i) * (uinner v (B.e i)) ^ 2 := by
  rw [plusNormSq_eq_inner, B.uinner_expand v v, B.uinner_expand (A_op m n v) v, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hAi : uinner (A_op m n v) (B.e i) = B.lam i * uinner v (B.e i) := by
    rw [uinner_A_op_symm]
    have : A_op m n (B.e i) = fun z => B.lam i * B.e i z := funext (B.eigen i)
    rw [this, uinner_smul_right]
  rw [hAi]; ring

theorem Eigenbasis.dualNorm_sq_eq {m n : ℕ} (B : Eigenbasis m n) (r : Box m n → ℝ) :
    (dualNorm r) ^ 2 = ∑ i, (1 + B.lam i)⁻¹ * (uinner r (B.e i)) ^ 2 := by
  set S : ℝ := ∑ i, (1 + B.lam i)⁻¹ * (uinner r (B.e i)) ^ 2
  have hS_nonneg : 0 ≤ S := sum_nonneg fun i _ =>
    mul_nonneg (inv_nonneg.mpr (by linarith [B.lam_nonneg i])) (sq_nonneg _)
  have hle : dualNorm r ≤ Real.sqrt S := by
    refine dualNorm_le_of_bound (Real.sqrt_nonneg S) fun v => ?_
    rw [B.uinner_expand r v]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset B.ι)
      (fun i => (Real.sqrt (1 + B.lam i))⁻¹ * uinner r (B.e i))
      (fun i => Real.sqrt (1 + B.lam i) * uinner v (B.e i))
    have h1 : (∑ i, ((Real.sqrt (1 + B.lam i))⁻¹ * uinner r (B.e i)) *
        (Real.sqrt (1 + B.lam i) * uinner v (B.e i))) =
        ∑ i, uinner r (B.e i) * uinner v (B.e i) := by
      refine sum_congr rfl fun i _ => ?_
      have hpos : 0 < 1 + B.lam i := by linarith [B.lam_nonneg i]
      have hne : Real.sqrt (1 + B.lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hne]
    have h2 : (∑ i, ((Real.sqrt (1 + B.lam i))⁻¹ * uinner r (B.e i)) ^ 2) = S := by
      refine sum_congr rfl fun i _ => ?_
      have hpos : 0 ≤ 1 + B.lam i := by linarith [B.lam_nonneg i]
      rw [mul_pow, inv_pow, Real.sq_sqrt hpos]
    have h3 : (∑ i, (Real.sqrt (1 + B.lam i) * uinner v (B.e i)) ^ 2) = plusNormSq v := by
      rw [B.plusNormSq_eq]
      refine sum_congr rfl fun i _ => ?_
      have hpos : 0 ≤ 1 + B.lam i := by linarith [B.lam_nonneg i]
      rw [mul_pow, Real.sq_sqrt hpos]
    rw [h1, h2, h3] at hcs
    rw [← Real.sqrt_sq_eq_abs, plusNorm, ← Real.sqrt_mul hS_nonneg]
    exact Real.sqrt_le_sqrt hcs
  have hge : Real.sqrt S ≤ dualNorm r := by
    by_cases hS0 : S = 0
    · rw [hS0, Real.sqrt_zero]; exact dualNorm_nonneg r
    · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      let w : Box m n → ℝ := fun z => ∑ i, ((1 + B.lam i)⁻¹ * uinner r (B.e i)) * B.e i z
      have hw_coeff : ∀ i, uinner w (B.e i) = (1 + B.lam i)⁻¹ * uinner r (B.e i) := by
        intro i
        have hw' : uinner w (B.e i) =
            ∑ j, ((1 + B.lam j)⁻¹ * uinner r (B.e j)) * uinner (B.e j) (B.e i) := by
          unfold uinner w
          calc (h m * N n)⁻¹ * ∑ z : Box m n,
                (∑ j, (1 + B.lam j)⁻¹ * uinner r (B.e j) * B.e j z) * B.e i z
              = (h m * N n)⁻¹ * ∑ j, ((1 + B.lam j)⁻¹ * uinner r (B.e j)) *
                  ∑ z : Box m n, B.e j z * B.e i z := by
                congr 1; simp_rw [sum_mul]; rw [sum_comm]
                refine sum_congr rfl fun j _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
            _ = ∑ j, ((1 + B.lam j)⁻¹ * uinner r (B.e j)) *
                  ((h m * N n)⁻¹ * ∑ z : Box m n, B.e j z * B.e i z) := by
                rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
        rw [hw']
        simp_rw [B.orthonormal]
        simp
      have hw_normSq : plusNormSq w = S := by
        rw [B.plusNormSq_eq]
        refine sum_congr rfl fun i _ => ?_
        rw [hw_coeff]
        have hpos : 1 + B.lam i ≠ 0 := by linarith [B.lam_nonneg i]
        field_simp [hpos]
      have hw_inner : uinner r w = S := by
        rw [B.uinner_expand r w]
        refine sum_congr rfl fun i _ => ?_
        rw [hw_coeff]; ring
      have hbound := abs_uinner_le_dualNorm r w
      rw [hw_inner, abs_of_pos hSpos, plusNorm, hw_normSq] at hbound
      have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
      have hmul : Real.sqrt S * Real.sqrt S ≤ dualNorm r * Real.sqrt S := by
        rwa [Real.mul_self_sqrt hS_nonneg]
      exact le_of_mul_le_mul_right hmul hsqrt_pos
  have heq : dualNorm r = Real.sqrt S := le_antisymm hle hge
  rw [heq, Real.sq_sqrt hS_nonneg]

/-! ### Central reflection automorphism of `Box m n` -/

/-- Central reflection `(a, j) ↦ (m - a, n - j)` on `Box m n`. -/
def revBox {m n : ℕ} (z : Box m n) : Box m n := (Fin.rev z.1, Fin.rev z.2)

theorem revBox_involutive {m n : ℕ} (z : Box m n) : revBox (revBox z) = z := by
  simp [revBox]

/-- Equivalence version of `revBox`. -/
def revBoxEquiv (m n : ℕ) : Box m n ≃ Box m n where
  toFun := revBox
  invFun := revBox
  left_inv := revBox_involutive
  right_inv := revBox_involutive

theorem boxAdj_revBox {m n : ℕ} (z w : Box m n) :
    boxAdj (revBox z) (revBox w) ↔ boxAdj z w := by
  simp only [boxAdj, step, revBox, Fin.val_rev]
  have hz1 := z.1.isLt; have hz2 := z.2.isLt
  have hw1 := w.1.isLt; have hw2 := w.2.isLt
  omega

theorem plusNormSq_revBox {m n : ℕ} (v : Box m n → ℝ) :
    plusNormSq (fun z => v (revBox z)) = plusNormSq v := by
  have hl2 : L2NormSq (fun z => v (revBox z)) = L2NormSq v := by
    unfold L2NormSq uinner
    congr 1
    exact Equiv.sum_comp (revBoxEquiv m n) (fun z => v z * v z)
  have hen : energy (fun z => v (revBox z)) = energy v := by
    rw [← uinner_A_op_self, ← uinner_A_op_self]
    unfold uinner
    congr 1
    have hA : ∀ z : Box m n,
        A_op m n (fun w => v (revBox w)) z = A_op m n v (revBox z) := by
      intro z
      rw [A_op_eq_adj_sum, A_op_eq_adj_sum]
      congr 1
      calc ∑ w : Box m n, (if boxAdj z w then v (revBox z) - v (revBox w) else 0)
          = ∑ w : Box m n, (if boxAdj (revBox z) (revBox w) then v (revBox z) - v (revBox w) else 0) := by
            refine sum_congr rfl fun w _ => by simp [boxAdj_revBox]
        _ = ∑ w : Box m n, (if boxAdj (revBox z) w then v (revBox z) - v w else 0) :=
            Equiv.sum_comp (revBoxEquiv m n) (fun w => if boxAdj (revBox z) w then v (revBox z) - v w else 0)
    simp_rw [hA]
    exact Equiv.sum_comp (revBoxEquiv m n) (fun z => A_op m n v z * v z)
  unfold plusNormSq
  rw [hl2, hen]

end
end ReflectedFiber.Applications.StripResidual
