module

public import ReflectedFiber.Contracts
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The unit rectangle walk on `R × S` tables

Tables are written as vectors indexed by `Fin (R * S)`, so that `MoveData` applies.

* `rectangles R S`: row and column sums, and one listed move for each unordered pair of rows and
  unordered pair of columns.
* `prob_rectangles`: a signed proposal has probability `1 / (R (R - 1) S (S - 1))`.
* `mem_fiber`: the fiber of `margins r c` consists of the nonnegative tables with these margins.
* `preconnected`: the rectangles connect any two tables with the same margins.
* `exists_table`: nonnegative integer margins with a common total are the margins of a table.
* `family`: the walk for one pair of margins, as a constant `FiberFamily`. Its distances and mixing
  times are those of `Contracts` at any index.
-/

@[expose] public section

open Finset Matrix

namespace ReflectedFiber.DiagonalBound

/-! ### Rectangles -/

/-- `e_i - e_{i'}`. -/
def diff {N : ℕ} (i i' a : Fin N) : ℤ := (if a = i then 1 else 0) - if a = i' then 1 else 0

theorem diff_swap {N : ℕ} (i i' a : Fin N) : diff i' i a = -diff i i' a := by simp [diff]

theorem sum_diff {N : ℕ} (i i' : Fin N) : ∑ a, diff i i' a = 0 := by simp [diff]

variable {R S : ℕ}

/-- The entry of a table in row `i` and column `j`. -/
def entry (x : Fin (R * S) → ℤ) (i : Fin R) (j : Fin S) : ℤ := x (finProdFinEquiv (i, j))

@[simp] theorem entry_add (x y : Fin (R * S) → ℤ) (i : Fin R) (j : Fin S) :
    entry (x + y) i j = entry x i j + entry y i j := rfl

@[simp] theorem entry_neg (x : Fin (R * S) → ℤ) (i : Fin R) (j : Fin S) :
    entry (-x) i j = -entry x i j := rfl

theorem forall_entry {q : ℤ → Prop} {x : Fin (R * S) → ℤ} :
    (∀ t, q (x t)) ↔ ∀ i j, q (entry x i j) :=
  ⟨fun h _ _ => h _, fun h t => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    exact h i j⟩

theorem ext_entry {x y : Fin (R * S) → ℤ} (h : ∀ i j, entry x i j = entry y i j) : x = y := by
  funext t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  exact h i j

/-- The table with given entries. -/
def ofEntries (u : Fin R → Fin S → ℤ) : Fin (R * S) → ℤ := fun t =>
  u (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

@[simp] theorem entry_ofEntries (u : Fin R → Fin S → ℤ) (i : Fin R) (j : Fin S) :
    entry (ofEntries u) i j = u i j := by simp [entry, ofEntries]

/-- The signed rectangle `(e_i - e_{i'}) (e_l - e_{l'})ᵀ`. -/
def rect (i i' : Fin R) (l l' : Fin S) : Fin (R * S) → ℤ :=
  ofEntries fun a b => diff i i' a * diff l l' b

@[simp] theorem entry_rect (i i' : Fin R) (l l' : Fin S) (a : Fin R) (b : Fin S) :
    entry (rect i i' l l') a b = diff i i' a * diff l l' b := entry_ofEntries _ a b

theorem neg_rect (i i' : Fin R) (l l' : Fin S) : -rect i i' l l' = rect i i' l' l :=
  ext_entry fun a b => by simp [diff_swap l l']

/-- The pairs `i < i'`. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := {q | q.1 < q.2}

theorem mem_pairs {N : ℕ} {q : Fin N × Fin N} : q ∈ pairs N ↔ q.1 < q.2 := by simp [pairs]

theorem card_pairs (N : ℕ) : #(pairs N) * 2 = N * (N - 1) := by
  rw [← Finset.sum_range_id_mul_two, pairs, card_filter, Fintype.sum_prod_type_right]
  simp only [← card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i => i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.card_Iio i]
  congr 1
  ext a
  simp

/-- A rectangle written with increasing rows and columns determines its rows, columns and sign. -/
theorem rect_unique {i i' j j' : Fin R} {l l' m m' : Fin S} (hi : i < i') (hl : l < l')
    (hj : j < j') (hm : m < m') {a : ℤ} (h : rect i i' l l' = a • rect j j' m m') :
    a = 1 ∧ i = j ∧ i' = j' ∧ l = m ∧ l' = m' := by
  have h1 := congrArg (fun x => entry x i l) h
  have h2 := congrArg (fun x => entry x i' l') h
  have e (x : Fin (R * S) → ℤ) (u v) : entry (a • x) u v = a * entry x u v := rfl
  simp only [e, entry_rect, diff, hi.ne, hi.ne', hl.ne, hl.ne', ite_true, ite_false] at h1 h2
  have k1 : i = j ∨ i = j' := by
    by_contra! hc; simp [hc.1, hc.2] at h1
  have k2 : l = m ∨ l = m' := by
    by_contra! hc; simp [hc.1, hc.2] at h1
  have k3 : i' = j ∨ i' = j' := by
    by_contra! hc; simp [hc.1, hc.2] at h2
  have k4 : l' = m ∨ l' = m' := by
    by_contra! hc; simp [hc.1, hc.2] at h2
  have e1 : i = j ∧ i' = j' := by
    simp only [Fin.ext_iff, Fin.lt_def] at *; omega
  have e2 : l = m ∧ l' = m' := by
    simp only [Fin.ext_iff, Fin.lt_def] at *; omega
  refine ⟨?_, e1.1, e1.2, e2.1, e2.2⟩
  simp [e1.1, e2.1, hj.ne, hm.ne] at h1
  exact h1.symm

/-- Row and column sums with the unit rectangle moves. -/
def rectangles (R S : ℕ) (hR : 2 ≤ R) (hS : 2 ≤ S) : MoveData (R + S) (R * S) where
  A := fun s t => Sum.elim (fun i => if (finProdFinEquiv.symm t).1 = i then 1 else 0)
    (fun j => if (finProdFinEquiv.symm t).2 = j then 1 else 0) (finSumFinEquiv.symm s)
  moves := (pairs R ×ˢ pairs S).image fun q => rect q.1.1 q.1.2 q.2.1 q.2.2
  moves_nonempty := by
    refine Finset.Nonempty.image ⟨((⟨0, by omega⟩, ⟨1, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩)), ?_⟩ _
    simp [mem_pairs, Fin.lt_def]
  ne_zero g hg h0 := by
    obtain ⟨⟨⟨i, i'⟩, l, l'⟩, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨hi, hl⟩ := mem_product.1 hq
    have := rect_unique (mem_pairs.1 hi) (mem_pairs.1 hl) (mem_pairs.1 hi) (mem_pairs.1 hl)
      (a := 0) (by simpa using h0)
    exact zero_ne_one this.1
  mulVec_eq_zero g hg := by
    obtain ⟨⟨⟨i, i'⟩, l, l'⟩, -, rfl⟩ := mem_image.1 hg
    funext s
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    simp only [mulVec, dotProduct, Equiv.symm_apply_apply, Pi.zero_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rcases s with s | s
    · simp [rect, ofEntries, ← mul_sum, sum_diff]
    · rw [sum_comm]
      simp [rect, ofEntries, ← sum_mul, sum_diff]
  neg_notMem g hg hg' := by
    obtain ⟨⟨⟨i, i'⟩, l, l'⟩, hq, rfl⟩ := mem_image.1 hg
    obtain ⟨⟨⟨j, j'⟩, m, m'⟩, hq', h⟩ := mem_image.1 hg'
    obtain ⟨hi, hl⟩ := mem_product.1 hq
    obtain ⟨hj, hm⟩ := mem_product.1 hq'
    have := rect_unique (mem_pairs.1 hj) (mem_pairs.1 hm) (mem_pairs.1 hi) (mem_pairs.1 hl)
      (a := -1) (by simpa using h)
    exact absurd this.1 (by norm_num)

variable {hR : 2 ≤ R} {hS : 2 ≤ S}

theorem mem_moves {g : Fin (R * S) → ℤ} : g ∈ (rectangles R S hR hS).moves ↔
    ∃ i i' l l', i < i' ∧ l < l' ∧ rect i i' l l' = g := by
  simp [rectangles, mem_pairs, and_assoc]

/-- A sum over the listed moves is a sum over pairs of rows and pairs of columns. -/
theorem sum_moves (φ : (Fin (R * S) → ℤ) → ℝ) : ∑ g ∈ (rectangles R S hR hS).moves, φ g =
    ∑ q ∈ pairs R, ∑ u ∈ pairs S, φ (rect q.1 q.2 u.1 u.2) := by
  rw [← sum_product']
  refine sum_image ?_
  rintro ⟨⟨i, i'⟩, l, l'⟩ hq ⟨⟨j, j'⟩, m, m'⟩ hq' h
  obtain ⟨hi, hl⟩ := mem_product.1 (mem_coe.1 hq)
  obtain ⟨hj, hm⟩ := mem_product.1 (mem_coe.1 hq')
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := rect_unique (mem_pairs.1 hi) (mem_pairs.1 hl)
    (mem_pairs.1 hj) (mem_pairs.1 hm) (a := 1) (by simpa using h)
  rfl

/-- There are `C(R, 2) C(S, 2)` listed moves. -/
theorem four_mul_s : 4 * (rectangles R S hR hS).s = R * (R - 1) * (S * (S - 1)) := by
  have h : ((rectangles R S hR hS).s : ℝ) = (#(pairs R) * #(pairs S) : ℕ) := by
    have := sum_moves (hR := hR) (hS := hS) fun _ => 1
    simpa [MoveData.s] using this
  rw [Nat.cast_injective h, ← card_pairs, ← card_pairs]
  ring

/-- The probability of one signed proposal. -/
theorem prob_rectangles : (rectangles R S hR hS).prob =
    1 / ((R : ℝ) * (R - 1) * S * (S - 1)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (four_mul_s (hR := hR) (hS := hS))
  push_cast [Nat.cast_sub (show 1 ≤ R by omega), Nat.cast_sub (show 1 ≤ S by omega)] at h
  rw [MoveData.prob, h]
  ring

/-! ### Margins -/

/-- The right-hand side with row sums `r` and column sums `c`. -/
def margins (r : Fin R → ℕ) (c : Fin S → ℕ) : Fin (R + S) → ℤ := fun s =>
  Sum.elim (fun i => (r i : ℤ)) (fun j => (c j : ℤ)) (finSumFinEquiv.symm s)

variable {r : Fin R → ℕ} {c : Fin S → ℕ}

theorem mem_fiber {x : Fin (R * S) → ℤ} : x ∈ (rectangles R S hR hS).fiber (margins r c) ↔
    (∀ i j, 0 ≤ entry x i j) ∧ (∀ i, ∑ j, entry x i j = r i) ∧ ∀ j, ∑ i, entry x i j = c j := by
  rw [MoveData.mem_fiber, forall_entry (q := (0 ≤ ·)), funext_iff,
    ← finSumFinEquiv.forall_congr_right, Sum.forall]
  refine and_congr_right fun _ => and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · simp only [mulVec, dotProduct, rectangles, margins, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [entry]
  · simp only [mulVec, dotProduct, rectangles, margins, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp [entry]

/-- The state space: nonnegative tables with row sums `r` and column sums `c`. -/
abbrev State (hR : 2 ≤ R) (hS : 2 ≤ S) (r : Fin R → ℕ) (c : Fin S → ℕ) : Type :=
  (rectangles R S hR hS).fiber (margins r c)

section State

variable (x : State hR hS r c)

theorem entry_nonneg (i : Fin R) (j : Fin S) : 0 ≤ entry x.1 i j := (mem_fiber.1 x.2).1 i j
theorem sum_row (i : Fin R) : ∑ j, entry x.1 i j = r i := (mem_fiber.1 x.2).2.1 i
theorem sum_col (j : Fin S) : ∑ i, entry x.1 i j = c j := (mem_fiber.1 x.2).2.2 j

theorem entry_le_row (i : Fin R) (j : Fin S) : entry x.1 i j ≤ r i := by
  rw [← sum_row x i]
  exact single_le_sum (fun j _ => entry_nonneg x i j) (mem_univ j)

end State

theorem finite_fiber : ((rectangles R S hR hS).fiber (margins r c)).Finite := by
  refine (Set.finite_Icc (0 : Fin (R * S) → ℤ) fun _ => ((∑ i, r i : ℕ) : ℤ)).subset fun x hx => ?_
  refine ⟨hx.1, (forall_entry (q := (· ≤ ((∑ i, r i : ℕ) : ℤ)))).2 fun i j => ?_⟩
  exact (entry_le_row ⟨x, hx⟩ i j).trans
    (Nat.cast_le.2 (single_le_sum (fun i _ => Nat.zero_le (r i)) (mem_univ i)))

/-! ### Connectivity -/

/-- Any signed rectangle that keeps the entries nonnegative is an edge. -/
theorem adj_of_rect {i i' : Fin R} {l l' : Fin S} (hi : i ≠ i') (hl : l ≠ l')
    {x y : State hR hS r c} (h : y.1 = x.1 + rect i i' l l') :
    ((rectangles R S hR hS).fiberGraph (margins r c)).Adj x y := by
  have e1 : y.1 - x.1 = rect i i' l l' := by rw [h, add_sub_cancel_left]
  have e2 : x.1 - y.1 = rect i i' l' l := by rw [← neg_sub, e1, neg_rect]
  have e3 : rect i i' l l' = rect i' i l' l := ext_entry fun a b => by
    simp [diff_swap i i', diff_swap l l']
  have e4 : rect i i' l' l = rect i' i l l' := ext_entry fun a b => by
    simp [diff_swap i i', diff_swap l l']
  rw [MoveData.fiberGraph_adj, e1, e2]
  rcases hi.lt_or_gt with hi | hi <;> rcases hl.lt_or_gt with hl | hl
  · exact .inl (mem_moves.2 ⟨_, _, _, _, hi, hl, rfl⟩)
  · exact .inr (mem_moves.2 ⟨_, _, _, _, hi, hl, rfl⟩)
  · exact .inr (mem_moves.2 ⟨_, _, _, _, hi, hl, e4.symm⟩)
  · exact .inl (mem_moves.2 ⟨_, _, _, _, hi, hl, e3.symm⟩)

/-- The `ℓ¹` distance between two tables. -/
def dist1 (x y : Fin (R * S) → ℤ) : ℕ := ∑ i, ∑ j, (entry x i j - entry y i j).natAbs

/-- Two functions with equal sums: where one is larger somewhere, it is smaller elsewhere. -/
theorem exists_lt_of_sum_eq {ι : Type*} [Fintype ι] {f g : ι → ℤ} (h : ∑ a, f a = ∑ a, g a) {a : ι}
    (ha : g a < f a) : ∃ b, f b < g b := by
  by_contra! hc
  exact absurd h (sum_lt_sum (fun b _ => hc b) ⟨a, mem_univ a, ha⟩).ne'

/-- One rectangle reduces the distance between two different tables. -/
theorem exists_closer {x y : State hR hS r c} (h : x ≠ y) :
    ∃ x', ((rectangles R S hR hS).fiberGraph (margins r c)).Adj x x' ∧
      dist1 x'.1 y.1 < dist1 x.1 y.1 := by
  obtain ⟨i, l', h1⟩ : ∃ i j, entry y.1 i j < entry x.1 i j := by
    by_contra! hc
    refine h (Subtype.ext (ext_entry fun i j => (hc i j).antisymm ?_))
    by_contra! hlt
    obtain ⟨b, hb⟩ := exists_lt_of_sum_eq ((sum_row y i).trans (sum_row x i).symm) hlt
    exact absurd hb (not_lt.2 (hc i b))
  obtain ⟨i', h2⟩ := exists_lt_of_sum_eq ((sum_col x l').trans (sum_col y l').symm) h1
  obtain ⟨l, h3⟩ := exists_lt_of_sum_eq ((sum_row y i').trans (sum_row x i').symm) h2
  have hi : i ≠ i' := by rintro rfl; exact absurd h1 h2.asymm
  have hl : l ≠ l' := by rintro rfl; exact absurd h2 h3.asymm
  have y1 := entry_nonneg y i l'
  have y2 := entry_nonneg y i' l
  have hent (a : Fin R) (b : Fin S) : entry (x.1 + rect i i' l l') a b =
      entry x.1 a b + diff i i' a * diff l l' b := by simp
  have hmem : x.1 + rect i i' l l' ∈ (rectangles R S hR hS).fiber (margins r c) := by
    refine mem_fiber.2 ⟨fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · have := entry_nonneg x a b
      rw [hent]
      unfold diff
      split_ifs <;> subst_vars <;> omega
    · simp only [hent, sum_add_distrib, sum_row x, ← mul_sum, sum_diff, mul_zero, add_zero]
    · simp only [hent, sum_add_distrib, sum_col x, ← sum_mul, sum_diff, zero_mul, add_zero]
  refine ⟨⟨_, hmem⟩, adj_of_rect hi hl rfl, ?_⟩
  -- three of the four changes bring the entries closer
  have key (a : Fin R) (b : Fin S) :
      ((entry (x.1 + rect i i' l l') a b - entry y.1 a b).natAbs : ℤ) ≤
        (entry x.1 a b - entry y.1 a b).natAbs +
          ((if a = i then if b = l then 1 else 0 else 0) - (if a = i then if b = l' then 1 else 0 else 0) -
            (if a = i' then if b = l then 1 else 0 else 0) - if a = i' then if b = l' then 1 else 0 else 0) := by
    rw [hent]
    unfold diff
    split_ifs <;> subst_vars <;> omega
  have := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_irrel, sum_ite_eq', sum_const_zero, mem_univ,
    ite_true] at this
  simp only [Int.natCast_natAbs] at this
  unfold dist1
  zify
  linarith

/-- The unit rectangles connect all tables with given margins. -/
theorem preconnected : ((rectangles R S hR hS).fiberGraph (margins r c)).Preconnected := by
  intro x y
  induction h : dist1 x.1 y.1 using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨x', h1, h2⟩ := exists_closer hxy
      exact h1.reachable.trans (ih _ (h ▸ h2) x' rfl)

/-! ### Existence of tables -/

/-- Nonnegative integer margins with a common total are the margins of a nonnegative table. -/
theorem exists_table {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (N : ℕ) :
    ∀ (r : α → ℕ) (c : β → ℕ), ∑ i, r i = N → ∑ j, c j = N →
      ∃ x : α → β → ℕ, (∀ i, ∑ j, x i j = r i) ∧ ∀ j, ∑ i, x i j = c j := by
  induction N with
  | zero =>
    intro r c hr hc
    refine ⟨0, fun i => ?_, fun j => ?_⟩
    · simpa using ((sum_eq_zero_iff.1 hr) i (mem_univ i)).symm
    · simpa using ((sum_eq_zero_iff.1 hc) j (mem_univ j)).symm
  | succ N ih =>
    intro r c hr hc
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hr.trans_ne N.succ_ne_zero)
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hc.trans_ne N.succ_ne_zero)
    have er : r = (r - Pi.single i 1) + Pi.single i 1 := funext fun a => by
      by_cases h : a = i
      · subst h; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [h]
    have ec : c = (c - Pi.single j 1) + Pi.single j 1 := funext fun a => by
      by_cases h : a = j
      · subst h; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [h]
    rw [er] at hr
    rw [ec] at hc
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true] at hr hc
    obtain ⟨x, hx, hy⟩ := ih _ _ (Nat.succ_injective hr) (Nat.succ_injective hc)
    refine ⟨fun a b => x a b + if a = i then if b = j then 1 else 0 else 0, fun a => ?_, fun b => ?_⟩
    · rw [er, Pi.add_apply, ← hx a, sum_add_distrib]
      simp [Pi.single_apply]
    · rw [ec, Pi.add_apply, ← hy b, sum_add_distrib]
      simp [Pi.single_apply]

/-! ### The walk for one pair of margins -/

/-- The walk on the tables with margins `r`, `c`, as a constant family. The spatial scale is not
used. -/
def family (h : (rectangles R S hR hS).fiber (margins r c) |>.Nonempty) :
    FiberFamily (rectangles R S hR hS) :=
  .ofAllScales (fun _ => margins r c) (fun _ _ => finite_fiber) (fun _ _ => h) fun _ _ => preconnected

end ReflectedFiber.DiagonalBound
