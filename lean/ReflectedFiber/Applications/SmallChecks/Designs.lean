import FiberMix.OA

/-!
# The balanced design check of `check_small.py`: `designs`

`paper/interval.tex`, "A lattice check for balanced designs".

* `signs`: the vectors `u ∈ {-1, 1}⁵` with `∑ u ≡ 1 (mod 4)`; there are 16.
* `states lam`: the retained vectors `y` in the finite grid `{-lam, -lam + 2, …, lam}⁵`.
* `mem_states`: the grid loses nothing. Its retained points are all the points of the lattice coset
  described by `OA.Valid`, hence (`card_states_eq`) they correspond to the designs of index `lam`,
  each exactly once.
* `isLeast_cell`, `isGreatest_cell`: the all-positive cell has range `0, …, ⌊2 lam / 3⌋`.
* `reachable_eq_states`: the search from any retained vector visits exactly the retained vectors.
* `card_states_eq_gridCount`: the number of retained vectors as a nested count over the grid. It is
  evaluated in `DesignCounts` for `1 ≤ lam ≤ 8`.

Everything in this file holds for every `lam` (the range for `lam ≥ 2`). Only the evaluated state
counts are restricted to finitely many `lam`. They are not a formula in `lam`.
-/

open Finset

namespace ReflectedFiber.SmallChecks

open FiberMix

/-! ### The program -/

/-- The sign vectors `u` with `∑ u % 4 = 1`. -/
def signs : Finset (Fin 5 → ℤ) :=
  (Fintype.piFinset fun _ => {-1, 1}).filter fun u => (∑ i, u i) % 4 = 1

/-- The grid point with indices `a`, that is `y_i = 2 a_i - lam`. -/
def gridPoint (lam : ℕ) (a : Fin 5 → ℕ) : Fin 5 → ℤ := fun i => 2 * a i - lam

/-- The values `range(-lam, lam + 1, 2)` in each coordinate. -/
def grid (lam : ℕ) : Finset (Fin 5 → ℤ) :=
  Fintype.piFinset fun _ => (range (lam + 1)).image fun a : ℕ => 2 * (a : ℤ) - lam

/-- The retained vectors. -/
def states (lam : ℕ) : Finset (Fin 5 → ℤ) :=
  (grid lam).filter fun y => (lam + ∑ i, y i) % 4 = 0 ∧ ∀ u ∈ signs, 0 ≤ lam + ∑ i, y i * u i

/-- The all-positive cell `(lam + ∑ y) / 4`. -/
def cell (lam : ℕ) (y : Fin 5 → ℤ) : ℤ := (lam + ∑ i, y i) / 4

/-- One move of the search: `±2` in two coordinates `i < j`, ending in a retained vector. -/
def Move (lam : ℕ) (y z : Fin 5 → ℤ) : Prop :=
  z ∈ states lam ∧ ∃ i j : Fin 5, i < j ∧ ∃ a ∈ ({-2, 2} : Finset ℤ), ∃ b ∈ ({-2, 2} : Finset ℤ),
    z = OA.mv y i j a b

/-! ### Completeness of the grid -/

theorem card_signs : signs.card = 16 := by decide +kernel

/-- The 16 sign vectors are the rows with an even number of minus signs. -/
theorem signs_eq : signs = (univ.filter fun N : Finset (Fin 5) => Even N.card).image OA.row := by
  decide +kernel

theorem mem_grid {lam : ℕ} {y : Fin 5 → ℤ} :
    y ∈ grid lam ↔ ∀ i, |y i| ≤ lam ∧ y i ≡ lam [ZMOD 2] := by
  simp only [grid, Fintype.mem_piFinset, mem_image, mem_range]
  refine forall_congr' fun i => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨a, ha, h⟩
    rw [← h]
    exact ⟨abs_le.2 ⟨by omega, by omega⟩, by unfold Int.ModEq; omega⟩
  · rw [abs_le] at h1
    unfold Int.ModEq at h2
    exact ⟨((y i + lam) / 2).toNat, by omega, by omega⟩

/-- **Completeness.** Every vector satisfying the congruences and the boundary inequality is found. -/
theorem mem_states {lam : ℕ} {y : Fin 5 → ℤ} : y ∈ states lam ↔ OA.Valid lam y := by
  have h1 : (∀ u ∈ signs, 0 ≤ (lam : ℤ) + ∑ i, y i * u i) ↔ OA.h y ≤ lam := by
    rw [← OA.rows_nonneg_iff, signs_eq]
    simp only [mem_image, mem_filter, mem_univ, true_and, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, OA.dot, mul_comm]
  rw [states, mem_filter, mem_grid, h1]
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact ⟨fun i => (h2 i).2, Int.dvd_of_emod_eq_zero h3, h4⟩
  · rintro ⟨h2, h3, h4⟩
    exact ⟨fun i => ⟨(OA.abs_le_h y i).trans h4, h2 i⟩, Int.emod_eq_zero_of_dvd h3, h4⟩

/-- The retained vectors correspond to the balanced designs with counts in `16` cells. -/
noncomputable def statesEquiv (lam : ℕ) : Walsh.Design 4 lam ≃ states lam :=
  (oaValidEquiv lam).trans (Equiv.subtypeEquivRight fun _ => mem_states.symm)

/-- Each design is counted once. No quotient by relabelings is taken. -/
theorem card_states_eq (lam : ℕ) : (states lam).card = Nat.card (Walsh.Design 4 lam) := by
  rw [Nat.card_congr (statesEquiv lam), Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### Width -/

theorem isLeast_cell {lam : ℕ} (h : 2 ≤ lam) :
    IsLeast (cell lam '' (states lam : Set (Fin 5 → ℤ))) 0 := by
  obtain ⟨-, y, hy, he⟩ := OA.cell_extremes (lam := lam) (by exact_mod_cast h)
  refine ⟨⟨y, mem_coe.2 (mem_states.2 hy), by simpa [cell] using he⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [cell] using (OA.cell_bounds (mem_states.1 (mem_coe.1 hz)) (N := ∅) (by simp)).2.1

theorem isGreatest_cell {lam : ℕ} (h : 2 ≤ lam) :
    IsGreatest (cell lam '' (states lam : Set (Fin 5 → ℤ))) ((2 * lam / 3 : ℕ) : ℤ) := by
  obtain ⟨⟨y, hy, he⟩, -⟩ := OA.cell_extremes (lam := lam) (by exact_mod_cast h)
  rw [OA.natCast_two_mul_div_three]
  refine ⟨⟨y, mem_coe.2 (mem_states.2 hy), by simpa [cell] using he⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  simpa [cell] using (OA.cell_bounds (mem_states.1 (mem_coe.1 hz)) (N := ∅) (by simp)).2.2

/-! ### Connectivity -/

theorem move_of_step {lam : ℕ} {y z : Fin 5 → ℤ} (h : OA.Step lam y z) : Move lam y z := by
  refine ⟨mem_states.2 h.2.1, ?_⟩
  obtain ⟨i, j, σ, τ, hij, hσ, hτ, he⟩ := h.exists_lt_mv
  refine ⟨i, j, hij, 2 * σ, ?_, 2 * τ, ?_, he⟩
  · rcases hσ with rfl | rfl <;> simp
  · rcases hτ with rfl | rfl <;> simp

/-- **The search visits every retained vector and nothing else**, from any retained start. -/
theorem reachable_eq_states {lam : ℕ} {y : Fin 5 → ℤ} (hy : y ∈ states lam) :
    {z | Relation.ReflTransGen (Move lam) y z} = states lam := by
  ext z
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, -, h⟩
    · exact mem_coe.2 hy
    · exact mem_coe.2 h.1
  · intro h
    have h1 : Relation.ReflTransGen (OA.Step lam) y z :=
      OA.connected (mem_states.1 hy) (mem_states.1 (mem_coe.1 h))
    exact Relation.ReflTransGen.mono (fun _ _ => move_of_step) _ _ h1

/-! ### State counts

With `y_i = 2 a_i - lam` the conditions say that `∑ a` is even, and that `∑ a ≥ 2 lam` still holds
after `a_i` is replaced by `lam - a_i` in an even number of coordinates. -/

/-- The 16 inequalities. -/
def rowsTest (l a b c d e : ℕ) : Bool :=
  let q := Nat.ble (2 * l)
  q (a + b + c + d + e) &&
  (q ((l - a) + (l - b) + c + d + e) && (q ((l - a) + b + (l - c) + d + e) &&
  (q ((l - a) + b + c + (l - d) + e) && (q ((l - a) + b + c + d + (l - e)) &&
  (q (a + (l - b) + (l - c) + d + e) && (q (a + (l - b) + c + (l - d) + e) &&
  (q (a + (l - b) + c + d + (l - e)) && (q (a + b + (l - c) + (l - d) + e) &&
  (q (a + b + (l - c) + d + (l - e)) && (q (a + b + c + (l - d) + (l - e)) &&
  (q (a + (l - b) + (l - c) + (l - d) + (l - e)) &&
  (q ((l - a) + b + (l - c) + (l - d) + (l - e)) &&
  (q ((l - a) + (l - b) + c + (l - d) + (l - e)) &&
  (q ((l - a) + (l - b) + (l - c) + d + (l - e)) &&
  q ((l - a) + (l - b) + (l - c) + (l - d) + e)))))))))))))))

/-- All conditions on one grid point. -/
def gridTest (l a b c d e : ℕ) : Bool := Nat.beq ((a + b + c + d + e) % 2) 0 && rowsTest l a b c d e

/-- `∑ a ≤ l, f a`. -/
def sumUpTo (l : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun j s => s + f j) (l + 1)

/-- The number of grid points passing the test. -/
def gridCount (l : ℕ) : ℕ :=
  sumUpTo l fun a => sumUpTo l fun b => sumUpTo l fun c => sumUpTo l fun d => sumUpTo l fun e =>
    bif gridTest l a b c d e then 1 else 0

theorem sumUpTo_eq (l : ℕ) (f : ℕ → ℕ) : sumUpTo l f = ∑ j ∈ range (l + 1), f j := by
  have h : ∀ n, (Nat.rec 0 (fun j s => s + f j) n : ℕ) = ∑ j ∈ range n, f j := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ← ih]
  exact h (l + 1)

/-- The grid indices as a product of five ranges. -/
def indices (l : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  range (l + 1) ×ˢ range (l + 1) ×ˢ range (l + 1) ×ˢ range (l + 1) ×ˢ range (l + 1)

/-- The grid point of an index. -/
def pointOf (l : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Fin 5 → ℤ :=
  gridPoint l ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

theorem pointOf_injective (l : ℕ) : Function.Injective (pointOf l) := by
  rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp [pointOf, gridPoint] at h0 h1 h2 h3 h4
  simp [h0, h1, h2, h3, h4]

theorem forall_signs_iff {p : (Fin 5 → ℤ) → Prop} :
    (∀ u ∈ signs, p u) ↔
      p ![1, 1, 1, 1, 1] ∧ p ![-1, -1, 1, 1, 1] ∧ p ![-1, 1, -1, 1, 1] ∧ p ![-1, 1, 1, -1, 1] ∧
      p ![-1, 1, 1, 1, -1] ∧ p ![1, -1, -1, 1, 1] ∧ p ![1, -1, 1, -1, 1] ∧ p ![1, -1, 1, 1, -1] ∧
      p ![1, 1, -1, -1, 1] ∧ p ![1, 1, -1, 1, -1] ∧ p ![1, 1, 1, -1, -1] ∧
      p ![1, -1, -1, -1, -1] ∧ p ![-1, 1, -1, -1, -1] ∧ p ![-1, -1, 1, -1, -1] ∧
      p ![-1, -1, -1, 1, -1] ∧ p ![-1, -1, -1, -1, 1] := by
  have h : signs = {![1, 1, 1, 1, 1], ![-1, -1, 1, 1, 1], ![-1, 1, -1, 1, 1], ![-1, 1, 1, -1, 1],
      ![-1, 1, 1, 1, -1], ![1, -1, -1, 1, 1], ![1, -1, 1, -1, 1], ![1, -1, 1, 1, -1],
      ![1, 1, -1, -1, 1], ![1, 1, -1, 1, -1], ![1, 1, 1, -1, -1],
      ![1, -1, -1, -1, -1], ![-1, 1, -1, -1, -1], ![-1, -1, 1, -1, -1],
      ![-1, -1, -1, 1, -1], ![-1, -1, -1, -1, 1]} := by decide +kernel
  rw [h]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]

theorem pointOf_mem_states {l : ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ indices l) :
    pointOf l t ∈ states l ↔ gridTest l t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true := by
  obtain ⟨a, b, c, d, e⟩ := t
  simp only [indices, mem_product, mem_range] at ht
  obtain ⟨ha, hb, hc, hd, he⟩ := ht
  have hg : pointOf l (a, b, c, d, e) ∈ grid l := by
    refine Fintype.mem_piFinset.2 fun i => mem_image.2 ⟨![a, b, c, d, e] i, ?_, rfl⟩
    rw [mem_range]
    fin_cases i <;> assumption
  rw [states, mem_filter, and_iff_right hg, forall_signs_iff]
  have ble : ∀ x y, Nat.ble x y = true ↔ x ≤ y := fun x y => iff_of_eq Nat.ble_eq
  have beq : ∀ x y, Nat.beq x y = true ↔ x = y := fun x y => iff_of_eq Nat.beq_eq
  simp only [gridTest, rowsTest, Bool.and_eq_true, ble, beq]
  simp only [pointOf, gridPoint, Fin.sum_univ_five, Matrix.cons_val]
  omega

theorem card_states_eq_gridCount (l : ℕ) : (states l).card = gridCount l := by
  have h : states l = ((indices l).filter fun t =>
      gridTest l t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true).image (pointOf l) := by
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · intro hy
      have h1 := Fintype.mem_piFinset.1 (mem_filter.1 hy).1
      choose a ha he using fun i => mem_image.1 (h1 i)
      have hp : pointOf l (a 0, a 1, a 2, a 3, a 4) = y := by
        funext i
        rw [← he i]
        fin_cases i <;> rfl
      have hi : (a 0, a 1, a 2, a 3, a 4) ∈ indices l := by
        simp only [indices, mem_product]
        exact ⟨ha 0, ha 1, ha 2, ha 3, ha 4⟩
      exact ⟨_, ⟨hi, (pointOf_mem_states hi).1 (hp ▸ hy)⟩, hp⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact (pointOf_mem_states h1).2 h2
  rw [h, card_image_of_injective _ (pointOf_injective l), card_filter, indices, sum_product]
  simp only [sum_product, gridCount, sumUpTo_eq, Bool.cond_eq_ite]

end ReflectedFiber.SmallChecks
