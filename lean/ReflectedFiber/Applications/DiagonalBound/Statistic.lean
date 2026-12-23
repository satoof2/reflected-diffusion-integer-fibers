module

public import ReflectedFiber.Applications.DiagonalBound.Table
public import ReflectedFiber.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The diagonal statistic

The proof in `paper/diagonal.tex`. `Diagonal k B r c` says that `k` rows and `k` columns have sum
`k` and that the other margins have total `B` on each side; nothing is assumed on the individual
remaining margins, and they may vanish. `trace` is the statistic `F` and `loss` is `W = k² - F`.

* `sum_positive_le`: at most `k + B + W` entries are positive.
* `drift_le`: `E[W_{j+1} - W_j | X_j] ≤ p k (k + B + W_j)`. The pairs of a distinguished cell and a
  positive cell are counted in both orders, so a proposal that loses two is paid for twice.
* `expected_loss_le`: `E W_j ≤ (k + B) ((1 + p k)^j - 1)`.
* `sum_trace_le`: `E_π F ≤ k`, by exchanging the distinguished columns.
* `tv_lower_aux`: the distance bound, for every start with a full diagonal.
* `Diagonal.exists_start`: such a start exists.
-/

@[expose] public section

open Finset Matrix

namespace ReflectedFiber.DiagonalBound

variable {R S k B : ℕ} {r : Fin R → ℕ} {c : Fin S → ℕ} {hR : 2 ≤ R} {hS : 2 ≤ S}

/-- `k` distinguished rows and columns of sum `k`; on each side the remaining margins have total
`B`. -/
structure Diagonal (k B : ℕ) {R S : ℕ} (r : Fin R → ℕ) (c : Fin S → ℕ) where
  /-- The distinguished rows. -/
  row : Fin k ↪ Fin R
  /-- The distinguished columns. -/
  col : Fin k ↪ Fin S
  row_eq : ∀ i, r (row i) = k
  col_eq : ∀ i, c (col i) = k
  row_rest : ∑ a ∈ (univ.map row)ᶜ, r a = B
  col_rest : ∑ b ∈ (univ.map col)ᶜ, c b = B

namespace Diagonal

variable (h : Diagonal k B r c)
include h

theorem sum_r : ∑ a, r a = k ^ 2 + B := by
  rw [← sum_add_sum_compl (univ.map h.row), h.row_rest, sum_map]
  simp [h.row_eq, sq]

theorem sum_c : ∑ b, c b = k ^ 2 + B := by
  rw [← sum_add_sum_compl (univ.map h.col), h.col_rest, sum_map]
  simp [h.col_eq, sq]

/-- The indicator of the distinguished diagonal cells. -/
def cell (a : Fin R) (b : Fin S) : ℝ := ∑ i, if a = h.row i then if b = h.col i then 1 else 0 else 0

theorem cell_nonneg (a : Fin R) (b : Fin S) : 0 ≤ h.cell a b :=
  sum_nonneg fun i _ => by split_ifs <;> norm_num

theorem cell_le_one (a : Fin R) (b : Fin S) : h.cell a b ≤ 1 := by
  unfold cell
  by_cases ha : ∃ i, a = h.row i
  · obtain ⟨i, rfl⟩ := ha
    simp only [h.row.injective.eq_iff, sum_ite_eq, mem_univ, ite_true]
    split_ifs <;> norm_num
  · push Not at ha
    simp [ha]

/-- The sum `F` of the distinguished diagonal entries. -/
def trace (x : Fin (R * S) → ℤ) : ℝ := ∑ i, (entry x (h.row i) (h.col i) : ℝ)

/-- The deficit `W = k² - F`. -/
def loss (x : Fin (R * S) → ℤ) : ℝ := k ^ 2 - h.trace x

theorem sum_cell_mul (f : Fin R → Fin S → ℝ) :
    ∑ a, ∑ b, h.cell a b * f a b = ∑ i, f (h.row i) (h.col i) := by
  simp only [cell, sum_mul]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul, sum_ite_irrel]

theorem sum_cell : ∑ a, ∑ b, h.cell a b = k := by
  simpa using h.sum_cell_mul fun _ _ => 1

theorem trace_eq (x : Fin (R * S) → ℤ) : h.trace x = ∑ a, ∑ b, h.cell a b * entry x a b :=
  (h.sum_cell_mul fun a b => (entry x a b : ℝ)).symm

theorem trace_rect (i i' : Fin R) (l l' : Fin S) : h.trace (rect i i' l l') =
    h.cell i l + h.cell i' l' - h.cell i l' - h.cell i' l := by
  have e (a : Fin R) (b : Fin S) : h.cell a b * (entry (rect i i' l l') a b : ℝ) =
      (if a = i then if b = l then h.cell a b else 0 else 0) +
      (if a = i' then if b = l' then h.cell a b else 0 else 0) -
      (if a = i then if b = l' then h.cell a b else 0 else 0) -
      (if a = i' then if b = l then h.cell a b else 0 else 0) := by
    rw [entry_rect]
    unfold diff
    push_cast
    split_ifs <;> ring
  rw [trace_eq]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero,
    mem_univ, ite_true]

section State

variable (x : State hR hS r c)

theorem trace_nonneg : 0 ≤ h.trace x.1 :=
  sum_nonneg fun _ _ => Int.cast_nonneg (entry_nonneg x _ _)

theorem trace_le : h.trace x.1 ≤ k ^ 2 := by
  have h1 (i : Fin k) : (entry x.1 (h.row i) (h.col i) : ℝ) ≤ k := by
    have := entry_le_row x (h.row i) (h.col i)
    rw [h.row_eq] at this
    exact_mod_cast this
  calc h.trace x.1 ≤ ∑ _i : Fin k, (k : ℝ) := sum_le_sum fun i _ => h1 i
    _ = k ^ 2 := by simp [sq]

theorem loss_nonneg : 0 ≤ h.loss x.1 := sub_nonneg.2 (h.trace_le x)

/-- The indicator of the positive entries. -/
def _root_.ReflectedFiber.DiagonalBound.positive (x : Fin (R * S) → ℤ) (a : Fin R) (b : Fin S) : ℝ :=
  if 0 < entry x a b then 1 else 0

omit h in
theorem _root_.ReflectedFiber.DiagonalBound.positive_nonneg (x : Fin (R * S) → ℤ) (a : Fin R)
    (b : Fin S) : 0 ≤ positive x a b := by unfold positive; split_ifs <;> norm_num

/-- At most `k + B + W` entries are positive. -/
theorem sum_positive_le : ∑ a, ∑ b, positive x.1 a b ≤ k + B + h.loss x.1 := by
  have h1 (a : Fin R) (b : Fin S) :
      positive x.1 a b ≤ h.cell a b + (entry x.1 a b - h.cell a b * entry x.1 a b) := by
    have h0 := h.cell_nonneg a b
    have h1 := h.cell_le_one a b
    unfold positive
    split_ifs with hp
    · have : (1 : ℝ) ≤ entry x.1 a b := by exact_mod_cast hp
      nlinarith
    · have : entry x.1 a b = 0 := le_antisymm (not_lt.1 hp) (entry_nonneg x a b)
      simpa [this] using h0
  have h2 : ∑ a, ∑ b, (entry x.1 a b : ℝ) = k ^ 2 + B := by
    have := h.sum_r
    have h3 : ∑ a, ∑ b, entry x.1 a b = ((∑ a, r a : ℕ) : ℤ) := by
      push_cast
      exact sum_congr rfl fun a _ => sum_row x a
    rw [this] at h3
    exact_mod_cast h3
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => h1 a b).trans_eq ?_
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [h.sum_cell, h2, ← h.trace_eq, loss]
  ring

/-- One proposal: a loss is charged to pairs of a distinguished and a positive decreasing cell. -/
theorem loss_step_le {i i' : Fin R} {l l' : Fin S} (hi : i ≠ i') (hl : l ≠ l') :
    h.loss ((rectangles R S hR hS).step x (rect i i' l l')).1 - h.loss x.1 ≤
      h.cell i l' * positive x.1 i' l + h.cell i' l * positive x.1 i l' := by
  unfold MoveData.step
  split_ifs with hf
  · have h1 := entry_nonneg ⟨_, hf⟩ i l'
    have h2 := entry_nonneg ⟨_, hf⟩ i' l
    simp only [entry_add, entry_rect, diff, hi, hi.symm, hl, hl.symm, ite_true, ite_false] at h1 h2
    have e1 : positive x.1 i l' = 1 := ite_eq_left (by omega)
    have e2 : positive x.1 i' l = 1 := ite_eq_left (by omega)
    have e3 : h.trace (x.1 + rect i i' l l') = h.trace x.1 + h.trace (rect i i' l l') := by
      simp [trace, sum_add_distrib]
    rw [e1, e2, loss, loss, e3, trace_rect]
    have := h.cell_nonneg i l
    have := h.cell_nonneg i' l'
    linarith
  · rw [sub_self]
    have := h.cell_nonneg i l'
    have := h.cell_nonneg i' l
    have := positive_nonneg x.1 i l'
    have := positive_nonneg x.1 i' l
    positivity

end State

end Diagonal

/-! ### One step of the walk -/

section Step

variable {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ} [Fintype (D.fiber b)]

/-- The expected change in one step is the sum over the signed proposals. -/
theorem sum_P_mul (f : D.fiber b → ℝ) (z : D.fiber b) : ∑ w, D.P b z w * f w =
    f z + D.prob * ∑ g ∈ D.moves, ((f (D.step z g) - f z) + (f (D.step z (-g)) - f z)) := by
  have hs : (D.s : ℝ) ≠ 0 := (Walk.s_cast_pos D).ne'
  have h1 : ∑ w, D.P b z w * f w =
      1 / 2 * f z + ∑ g ∈ D.moves, D.prob * (f (D.step z g) + f (D.step z (-g))) := by
    simp only [MoveData.P, add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ite_true]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    simp [mul_assoc, ← mul_sum, add_mul, sum_add_distrib]
  have h2 : D.prob * ((#D.moves : ℝ) * (2 * f z)) = 1 / 2 * f z := by
    change 1 / (4 * (D.s : ℝ)) * ((D.s : ℝ) * (2 * f z)) = _
    field_simp
    ring
  rw [h1, ← mul_sum]
  have h3 : ∑ g ∈ D.moves, ((f (D.step z g) - f z) + (f (D.step z (-g)) - f z)) =
      ∑ g ∈ D.moves, (f (D.step z g) + f (D.step z (-g))) - #D.moves * (2 * f z) := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by ring
  rw [h3, mul_sub, h2]
  ring

theorem P_eq_transition : D.P b = Walk.transition D b :=
  Walk.eq_transition (fun _ _ h => D.P_apply_of_ne h) D.sum_P

variable [DecidableEq (D.fiber b)]

theorem P_pow_nonneg (j : ℕ) (z w : D.fiber b) : 0 ≤ (D.P b ^ j) z w := by
  rw [P_eq_transition]
  exact nonneg_of_mem_doublyStochastic (Walk.transition_pow_mem_doublyStochastic j)

theorem sum_P_pow (j : ℕ) (z : D.fiber b) : ∑ w, (D.P b ^ j) z w = 1 := by
  rw [P_eq_transition]
  exact sum_row_of_mem_doublyStochastic (Walk.transition_pow_mem_doublyStochastic j) z

/-- Conditioning on the state after `j` steps. -/
theorem sum_P_pow_succ_mul (j : ℕ) (f : D.fiber b → ℝ) (z : D.fiber b) :
    ∑ w, (D.P b ^ (j + 1)) z w * f w = ∑ y, (D.P b ^ j) z y * ∑ w, D.P b y w * f w := by
  simp only [pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun w _ => by ring

end Step

/-- Summation over `i < i'` of both orders is bounded by summation over all ordered pairs. -/
theorem sum_pairs_le {N : ℕ} {G : Fin N → Fin N → ℝ} (hG : ∀ i i', 0 ≤ G i i') :
    ∑ q ∈ pairs N, (G q.1 q.2 + G q.2 q.1) ≤ ∑ i, ∑ i', G i i' := by
  have h1 : ∑ q ∈ pairs N, G q.2 q.1 = ∑ q : Fin N × Fin N with q.2 < q.1, G q.1 q.2 := by
    refine sum_equiv (Equiv.prodComm _ _) (fun q => ?_) fun q _ => rfl
    simp [mem_pairs]
  have h2 : Disjoint (pairs N) ({q | q.2 < q.1} : Finset (Fin N × Fin N)) :=
    disjoint_left.2 fun q hq hq' => (mem_pairs.1 hq).asymm (mem_filter.1 hq').2
  rw [sum_add_distrib, h1, ← sum_union h2, ← Fintype.sum_prod_type']
  exact sum_le_univ_sum_of_nonneg fun q => hG _ _

namespace Diagonal

variable (h : Diagonal k B r c) [Fintype (State hR hS r c)]
include h

/-- `E[W_{j+1} | X_j = x] ≤ W_j + p k (k + B + W_j)`. -/
theorem drift_le (x : State hR hS r c) :
    ∑ y, (rectangles R S hR hS).P (margins r c) x y * h.loss y.1 ≤
      h.loss x.1 + (rectangles R S hR hS).prob * k * (k + B + h.loss x.1) := by
  rw [sum_P_mul (fun y : State hR hS r c => h.loss y.1) x, mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (rectangles R S hR hS).prob_pos.le) _
  rw [sum_moves (fun g => (h.loss ((rectangles R S hR hS).step x g).1 - h.loss x.1) +
    (h.loss ((rectangles R S hR hS).step x (-g)).1 - h.loss x.1))]
  -- the pairs of a distinguished cell `(i, l)` and a positive cell `(i', l')`
  set H : Fin R → Fin R → Fin S → Fin S → ℝ := fun i i' l l' => h.cell i l * positive x.1 i' l'
    with hH
  have hH0 (i i' l l') : 0 ≤ H i i' l l' := mul_nonneg (h.cell_nonneg _ _) (positive_nonneg _ _ _)
  calc _ ≤ ∑ q ∈ pairs R, ∑ u ∈ pairs S, ((H q.1 q.2 u.1 u.2 + H q.1 q.2 u.2 u.1) +
          (H q.2 q.1 u.1 u.2 + H q.2 q.1 u.2 u.1)) := by
        refine sum_le_sum fun q hq => sum_le_sum fun u hu => ?_
        have hq := (mem_pairs.1 hq).ne
        have hu := (mem_pairs.1 hu).ne
        rw [neg_rect]
        have h1 := h.loss_step_le x hq hu
        have h2 := h.loss_step_le x hq hu.symm
        simp only [hH]
        linarith
    _ ≤ ∑ q ∈ pairs R, (∑ l, ∑ l', H q.1 q.2 l l' + ∑ l, ∑ l', H q.2 q.1 l l') := by
        refine sum_le_sum fun q _ => ?_
        rw [sum_add_distrib]
        exact add_le_add (sum_pairs_le fun l l' => hH0 _ _ l l') (sum_pairs_le fun l l' => hH0 _ _ l l')
    _ ≤ ∑ i, ∑ i', ∑ l, ∑ l', H i i' l l' :=
        sum_pairs_le fun i i' => sum_nonneg fun l _ => sum_nonneg fun l' _ => hH0 i i' l l'
    _ = (∑ i, ∑ l, h.cell i l) * ∑ i', ∑ l', positive x.1 i' l' := by
        simp only [hH, ← mul_sum, ← sum_mul]
    _ ≤ k * (k + B + h.loss x.1) := by
        rw [h.sum_cell]
        exact mul_le_mul_of_nonneg_left (h.sum_positive_le x) (Nat.cast_nonneg k)

/-- `E W_j ≤ (k + B) ((1 + p k)^j - 1)` from a start with `W_0 = 0`. -/
theorem expected_loss_le [DecidableEq (State hR hS r c)] {x : State hR hS r c}
    (hx : h.loss x.1 = 0) (j : ℕ) :
    ∑ y, ((rectangles R S hR hS).P (margins r c) ^ j) x y * h.loss y.1 ≤
      (k + B) * ((1 + (rectangles R S hR hS).prob * k) ^ j - 1) := by
  induction j with
  | zero => simp [Matrix.one_apply, hx]
  | succ j ih =>
    set p := (rectangles R S hR hS).prob with hp
    have hp0 : 0 ≤ p * k := mul_nonneg (rectangles R S hR hS).prob_pos.le (Nat.cast_nonneg k)
    rw [sum_P_pow_succ_mul]
    calc _ ≤ ∑ y, ((rectangles R S hR hS).P (margins r c) ^ j) x y *
            (h.loss y.1 + p * k * (k + B + h.loss y.1)) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h.drift_le y) (P_pow_nonneg j x y)
      _ = (1 + p * k) * ∑ y, ((rectangles R S hR hS).P (margins r c) ^ j) x y * h.loss y.1 +
            p * k * (k + B) * ∑ y, ((rectangles R S hR hS).P (margins r c) ^ j) x y := by
          simp only [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ (1 + p * k) * ((k + B) * ((1 + p * k) ^ j - 1)) + p * k * (k + B) * 1 := by
          rw [sum_P_pow]
          have : 0 ≤ 1 + p * k := by linarith
          gcongr
      _ = _ := by ring

/-! ### Stationarity -/

omit h [Fintype (State hR hS r c)] in
/-- Exchanging two columns with the same sum. -/
def _root_.ReflectedFiber.DiagonalBound.swapCol {b b' : Fin S} (hb : c b = c b')
    (x : State hR hS r c) : State hR hS r c :=
  ⟨ofEntries fun a d => entry x.1 a (Equiv.swap b b' d), by
    refine mem_fiber.2 ⟨fun a d => ?_, fun a => ?_, fun d => ?_⟩
    · rw [entry_ofEntries]; exact entry_nonneg x _ _
    · simp only [entry_ofEntries]
      rw [Equiv.sum_comp (Equiv.swap b b') fun d => entry x.1 a d, sum_row]
    · simp only [entry_ofEntries]
      rw [sum_col]
      congr 1
      rcases eq_or_ne d b with rfl | h1
      · simp [hb]
      rcases eq_or_ne d b' with rfl | h2
      · simp [hb]
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]⟩

omit h [Fintype (State hR hS r c)] in
theorem _root_.ReflectedFiber.DiagonalBound.swapCol_involutive {b b' : Fin S} (hb : c b = c b') :
    Function.Involutive (swapCol (hR := hR) (hS := hS) (r := r) hb) := fun x =>
  Subtype.ext (ext_entry fun a d => by simp [swapCol])

/-- At stationarity the expected trace is at most `k`. -/
theorem sum_trace_le (hk : 0 < k) :
    ∑ x : State hR hS r c, h.trace x.1 ≤ Fintype.card (State hR hS r c) * k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have key (i : Fin k) : ∑ x : State hR hS r c, (entry x.1 (h.row i) (h.col i) : ℝ) ≤
      Fintype.card (State hR hS r c) := by
    have h1 (j : Fin k) : ∑ x : State hR hS r c, (entry x.1 (h.row i) (h.col j) : ℝ) =
        ∑ x : State hR hS r c, (entry x.1 (h.row i) (h.col i) : ℝ) := by
      have hc : c (h.col i) = c (h.col j) := by rw [h.col_eq, h.col_eq]
      rw [← Equiv.sum_comp (swapCol_involutive (hR := hR) (hS := hS) (r := r) hc).toPerm]
      refine sum_congr rfl fun x _ => ?_
      simp [swapCol]
    have h2 (x : State hR hS r c) : ∑ j, (entry x.1 (h.row i) (h.col j) : ℝ) ≤ k := by
      have h3 : ∑ j, entry x.1 (h.row i) (h.col j) ≤ (r (h.row i) : ℤ) := by
        rw [← sum_row x, ← sum_map univ h.col fun b => entry x.1 (h.row i) b]
        exact sum_le_univ_sum_of_nonneg fun b => entry_nonneg x _ b
      rw [h.row_eq] at h3
      exact_mod_cast h3
    have h4 : (k : ℝ) * ∑ x : State hR hS r c, (entry x.1 (h.row i) (h.col i) : ℝ) ≤
        k * Fintype.card (State hR hS r c) := by
      calc _ = ∑ j : Fin k, ∑ x : State hR hS r c, (entry x.1 (h.row i) (h.col j) : ℝ) := by
            simp [h1]
        _ = ∑ x : State hR hS r c, ∑ j, (entry x.1 (h.row i) (h.col j) : ℝ) := sum_comm
        _ ≤ ∑ _x : State hR hS r c, (k : ℝ) := sum_le_sum fun x _ => h2 x
        _ = _ := by simp [mul_comm]
    exact le_of_mul_le_mul_left h4 hk0
  unfold trace
  rw [sum_comm]
  refine (sum_le_sum fun i _ => key i).trans_eq ?_
  simp [mul_comm]

omit h [Fintype (State hR hS r c)] in
/-- The difference of the expectations of a function with values in `[0, 1]` is at most the total
variation distance. -/
theorem _root_.ReflectedFiber.DiagonalBound.sub_le_tv {ι : Type*} [Fintype ι] {μ ν φ : ι → ℝ}
    (h : ∑ a, μ a = ∑ a, ν a) (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, φ a ≤ 1) :
    ∑ a, μ a * φ a - ∑ a, ν a * φ a ≤ 1 / 2 * ∑ a, |μ a - ν a| := by
  have e : ∑ a, μ a * φ a - ∑ a, ν a * φ a = ∑ a, (μ a - ν a) * (φ a - 1 / 2) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, h]
    ring
  rw [e, mul_sum]
  refine sum_le_sum fun a _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [h0 a], by linarith [h1 a]⟩) (abs_nonneg _)

/-- **The finite-size bound** for one start with a full diagonal. -/
theorem tv_lower_aux [DecidableEq (State hR hS r c)] (hk : 0 < k) {x : State hR hS r c}
    (hx : h.loss x.1 = 0) (j : ℕ) :
    1 - 2 / (k : ℝ) - 2 * (k + B) / k ^ 2 * ((1 + (rectangles R S hR hS).prob * k) ^ j - 1) ≤
      1 / 2 * ∑ y, |((rectangles R S hR hS).P (margins r c) ^ j) x y -
        (Fintype.card (State hR hS r c) : ℝ)⁻¹| := by
  classical
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hM : (0 : ℝ) < Fintype.card (State hR hS r c) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  set M : ℝ := (Fintype.card (State hR hS r c) : ℝ) with hMdef
  set Q := (rectangles R S hR hS).P (margins r c) ^ j with hQ
  -- the event `F > k² / 2`
  set φ : State hR hS r c → ℝ := fun y => if (k : ℝ) ^ 2 / 2 < h.trace y.1 then 1 else 0 with hφ
  have hsum : ∑ y, Q x y = ∑ _y : State hR hS r c, M⁻¹ := by
    rw [hQ, sum_P_pow, sum_const, card_univ, nsmul_eq_mul, ← hMdef, mul_inv_cancel₀ hM.ne']
  have h1 := sub_le_tv (φ := φ) hsum (fun y => by simp only [hφ]; split_ifs <;> norm_num)
    fun y => by simp only [hφ]; split_ifs <;> norm_num
  -- Markov's inequality for `W_j`
  have h2 : 1 - 2 / (k : ℝ) ^ 2 * ∑ y, Q x y * h.loss y.1 ≤ ∑ y, Q x y * φ y := by
    have h3 (y : State hR hS r c) : 1 - 2 / (k : ℝ) ^ 2 * h.loss y.1 ≤ φ y := by
      have := h.loss_nonneg y
      simp only [hφ]
      split_ifs with hc
      · have : 0 ≤ 2 / (k : ℝ) ^ 2 * h.loss y.1 := by positivity
        linarith
      · have : (k : ℝ) ^ 2 / 2 ≤ h.loss y.1 := by unfold loss; linarith
        have h4 := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 / (k : ℝ) ^ 2 by positivity)
        have h5 : 2 / (k : ℝ) ^ 2 * (k ^ 2 / 2) = 1 := by field_simp
        linarith
    calc _ = ∑ y, Q x y * (1 - 2 / (k : ℝ) ^ 2 * h.loss y.1) := by
          rw [mul_sum]
          simp only [mul_sub, mul_one, sum_sub_distrib]
          rw [hQ, sum_P_pow]
          congr 1
          exact sum_congr rfl fun y _ => by ring
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h3 y) (P_pow_nonneg j x y)
  -- Markov's inequality for the stationary `F`
  have h6 : ∑ y : State hR hS r c, M⁻¹ * φ y ≤ 2 / k := by
    have h7 (y : State hR hS r c) : φ y ≤ 2 / (k : ℝ) ^ 2 * h.trace y.1 := by
      have := h.trace_nonneg y
      simp only [hφ]
      split_ifs with hc
      · have h4 := mul_le_mul_of_nonneg_left hc.le (show 0 ≤ 2 / (k : ℝ) ^ 2 by positivity)
        have h5 : 2 / (k : ℝ) ^ 2 * (k ^ 2 / 2) = 1 := by field_simp
        linarith
      · positivity
    calc _ ≤ ∑ y : State hR hS r c, M⁻¹ * (2 / (k : ℝ) ^ 2 * h.trace y.1) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h7 y) (by positivity)
      _ = M⁻¹ * (2 / (k : ℝ) ^ 2 * ∑ y : State hR hS r c, h.trace y.1) := by
          simp only [mul_sum]
      _ ≤ M⁻¹ * (2 / (k : ℝ) ^ 2 * (M * k)) := by
          have := h.sum_trace_le (hR := hR) (hS := hS) hk
          gcongr
      _ = 2 / k := by field_simp
  have h8 : 2 / (k : ℝ) ^ 2 * ∑ y, Q x y * h.loss y.1 ≤
      2 * (k + B) / k ^ 2 * ((1 + (rectangles R S hR hS).prob * k) ^ j - 1) := by
    refine (mul_le_mul_of_nonneg_left (h.expected_loss_le hx j) (by positivity)).trans_eq ?_
    ring
  linarith

/-! ### The initial table -/

omit [Fintype (State hR hS r c)] in
theorem loss_eq_zero {x : State hR hS r c} (hx : ∀ i, entry x.1 (h.row i) (h.col i) = k) :
    h.loss x.1 = 0 := by simp [loss, trace, hx, sq]

omit [Fintype (State hR hS r c)] in
/-- The initial table of the paper: `k I_k` in the distinguished block, zero elsewhere in the
distinguished rows and columns, and the remaining mass in the opposite block. -/
theorem exists_start : ∃ x : State hR hS r c, (∀ i i', entry x.1 (h.row i) (h.col i') =
    if i = i' then (k : ℤ) else 0) ∧ (∀ i, ∀ b ∉ Set.range h.col, entry x.1 (h.row i) b = 0) ∧
      ∀ i, ∀ a ∉ Set.range h.row, entry x.1 a (h.col i) = 0 := by
  classical
  obtain ⟨u, hu, hv⟩ := exists_table B (fun a => if a ∈ univ.map h.row then 0 else r a)
    (fun b => if b ∈ univ.map h.col then 0 else c b)
    (by rw [sum_ite, sum_const_zero, zero_add]; refine Eq.trans ?_ h.row_rest; congr 1; ext; simp)
    (by rw [sum_ite, sum_const_zero, zero_add]; refine Eq.trans ?_ h.col_rest; congr 1; ext; simp)
  have hu0 (i : Fin k) (b : Fin S) : u (h.row i) b = 0 := by
    have := hu (h.row i)
    rw [ite_eq_left (mem_map_of_mem _ (mem_univ i))] at this
    exact sum_eq_zero_iff.1 this b (mem_univ b)
  have hv0 (i : Fin k) (a : Fin R) : u a (h.col i) = 0 := by
    have := hv (h.col i)
    rw [ite_eq_left (mem_map_of_mem _ (mem_univ i))] at this
    exact sum_eq_zero_iff.1 this a (mem_univ a)
  let d : Fin R → Fin S → ℤ := fun a b => ∑ i, if a = h.row i then if b = h.col i then (k : ℤ) else 0 else 0
  have hd (a : Fin R) (b : Fin S) : 0 ≤ d a b := sum_nonneg fun i _ => by split_ifs <;> simp
  have hmem : ofEntries (fun a b => (u a b : ℤ) + d a b) ∈
      (rectangles R S hR hS).fiber (margins r c) := by
    refine mem_fiber.2 ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · rw [entry_ofEntries]
      exact add_nonneg (Nat.cast_nonneg _) (hd a b)
    · simp only [entry_ofEntries, sum_add_distrib, d]
      rw [sum_comm, ← Nat.cast_sum, hu a]
      simp only [sum_ite_irrel, sum_ite_eq', mem_univ, ite_true, sum_const_zero]
      by_cases ha : ∃ i, h.row i = a
      · obtain ⟨i, rfl⟩ := ha
        simp [h.row_eq]
      · have : ∀ i, a ≠ h.row i := fun i e => ha ⟨i, e.symm⟩
        simp [this, ha]
    · simp only [entry_ofEntries, sum_add_distrib, d]
      rw [sum_comm, ← Nat.cast_sum, hv b]
      simp only [sum_ite_eq', mem_univ, ite_true]
      by_cases hb : ∃ i, h.col i = b
      · obtain ⟨i, rfl⟩ := hb
        simp [h.col_eq]
      · have : ∀ i, b ≠ h.col i := fun i e => hb ⟨i, e.symm⟩
        simp [this, hb]
  refine ⟨⟨_, hmem⟩, fun i i' => ?_, fun i b hb => ?_, fun i a ha => ?_⟩
  · simp [hu0, d, eq_comm]
  · have : ∀ i, b ≠ h.col i := fun i e => hb ⟨i, e.symm⟩
    simp [hu0, d, this]
  · have : ∀ i, a ≠ h.row i := fun i e => ha ⟨i, e.symm⟩
    simp [hv0, d, this]

end Diagonal

end ReflectedFiber.DiagonalBound
