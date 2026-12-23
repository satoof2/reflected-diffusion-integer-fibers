import ReflectedFiber.Applications.OrderCorollaries.Size
import ReflectedFiber.Applications.DesignHeat.Reindex
import FiberMix.Grids

/-!
# Boxes with one matrix and one move list

`paper/scale.tex`, "Sharpness with identical cardinality", and `paper/analysis.tex`, "The range of
exponents": the equations `x i + y i = a i - 1` for `q` independent pairs, with one unit exchanged
within one pair. The box is `FiberMix.Grids.gridSlice`; here it is relabelled as a `SingleFiber`.

* `gridData`, `grid`: the data, which do not depend on `a`, and the fiber.
* `kerDim_gridData`, `card_grid`, `width_grid`, `affDim_grid`: `q`, `∏ a i`, `max (a i - 1)`, `q`.
* `sharp`: one choice of the data realizes `M ^ (2 / q)` and `M ^ 2` at equal cardinality, and
  `M ^ (2 α)` for every `1 / q ≤ α < 1`.
-/

noncomputable section

namespace ReflectedFiber.OrderCorollaries

open Finset Module
open ReflectedFiber.DesignHeat (fiber mat vec moves states states_apply)
open FiberMix (Between Moves Slice)
open FiberMix.Grids (gridA gridMoves gridSlice gridRHS)

/-! ### Relabelling -/

section Relabel

variable {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ} {B : Moves A} {m n : ℕ}
  (e : Fin n ≃ X) (f : Fin m ≃ Y)

omit [Fintype Y] in
theorem card_fiber (T : Slice A B) : (fiber e f T).card = T.M := by
  have : Finite (FiberMix.State (mat e f A) (vec f T.b)) := (fiber e f T).finite
  exact (Fintype.card_congr (states (A := A) e f T.b)).symm

omit [Fintype Y] in
theorem width_fiber (T : Slice A B) : (fiber e f T).width = T.D := by
  let E := states (A := A) e f T.b
  have : Finite (FiberMix.State (mat e f A) (vec f T.b)) := (fiber e f T).finite
  change FiberMix.D (mat e f A) (vec f T.b) = _
  apply le_antisymm
  · refine (FiberMix.width_le_iff _ _ _).2 fun x _ y _ i => ?_
    obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨y, rfl⟩ := E.surjective y
    exact FiberMix.natAbs_le_D x y (e i)
  · refine (FiberMix.width_le_iff _ _ _).2 fun x _ y _ i => ?_
    obtain ⟨i, rfl⟩ := e.surjective i
    exact FiberMix.natAbs_le_D (E x) (E y) i

omit [Fintype Y] in
theorem affDim_fiber (T : Slice A B) : (fiber e f T).affDim = FiberMix.affDim A T.b := by
  have hs : {v : Fin n → ℝ | ∃ x y : FiberMix.State (mat e f A) (vec f T.b),
        v = fun i => ((x.val i - y.val i : ℤ) : ℝ)} = LinearEquiv.funCongrLeft ℝ ℝ e ''
      {v | ∃ x y : FiberMix.State A T.b, v = fun i => ((x.val i - y.val i : ℤ) : ℝ)} := by
    ext v
    constructor
    · rintro ⟨x, y, rfl⟩
      obtain ⟨x, rfl⟩ := (states (A := A) e f T.b).surjective x
      obtain ⟨y, rfl⟩ := (states (A := A) e f T.b).surjective y
      exact ⟨_, ⟨x, y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
      exact ⟨states e f T.b x, states e f T.b y, rfl⟩
  rw [affDim_eq]
  change finrank ℝ (FiberMix.diffSpan (mat e f A) (vec f T.b)) = finrank ℝ (FiberMix.diffSpan A T.b)
  rw [← LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft ℝ ℝ e) (FiberMix.diffSpan A T.b),
    FiberMix.diffSpan, FiberMix.diffSpan, Submodule.map_span, hs]
  rfl

end Relabel

/-! ### The boxes -/

variable {q : ℕ}

/-- The variable `2 i` is `x i` and the variable `2 i + 1` is `y i`. -/
def pairs (q : ℕ) : Fin (q * 2) ≃ Fin q × Bool :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv)

/-- The equations `x i + y i = b i` and the `q` exchanges. The side lengths do not occur. -/
def gridData (q : ℕ) (hq : 0 < q) : MoveData q (q * 2) :=
  MoveData.ofMoves (mat (pairs q) (Equiv.refl _) (gridA q))
    (moves (gridMoves q hq) (pairs q) (Equiv.refl _))

/-- The fiber `x i + y i = a i - 1`. -/
def grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) : SingleFiber (gridData q hq) :=
  fiber (pairs q) (Equiv.refl _) (gridSlice q hq a ha)

theorem kerDim_gridData (hq : 0 < q) : (gridData q hq).kerDim = q := by
  have h := FiberMix.Grids.finrank_kerReal_gridA q
  rw [finrank_kerReal, ← Matrix.rank_submatrix _ (Equiv.refl _) (pairs q),
    ← Fintype.card_congr (pairs q), Fintype.card_fin] at h
  exact h

theorem rhs_grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) (i : Fin q) :
    (grid hq a ha).rhs i = a i - 1 := rfl

theorem card_grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) :
    (grid hq a ha).card = ∏ i, a i :=
  (card_fiber _ _ _).trans (FiberMix.Grids.gridSlice_M q hq a ha)

theorem width_grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) :
    (grid hq a ha).width = univ.sup fun i => a i - 1 :=
  (width_fiber _ _ _).trans (FiberMix.Grids.gridSlice_D q hq a ha)

theorem width_grid_of_le (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) (k : Fin q)
    (hk : ∀ i, a i ≤ a k) : (grid hq a ha).width = a k - 1 := by
  rw [width_grid]
  exact le_antisymm (Finset.sup_le fun i _ => Nat.sub_le_sub_right (hk i) 1)
    (le_sup (f := fun i => a i - 1) (mem_univ k))

theorem affDim_grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) :
    (grid hq a ha).affDim = q :=
  (affDim_fiber _ _ _).trans (FiberMix.Grids.affDim_gridSlice q hq a ha)

theorem one_lt_card_grid (hq : 0 < q) (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) :
    1 < (grid hq a ha).card :=
  (SingleFiber.width_pos_iff _).1 <| by
    rw [width_grid]
    exact (Nat.sub_pos_of_lt (ha ⟨0, hq⟩)).trans_le
      (le_sup (f := fun i => a i - 1) (mem_univ (⟨0, hq⟩ : Fin q)))

/-! ### Exponents -/

/-- `mix (1 / 4)` is between `c Y` and `C Y` for both kernels. -/
def Quarter {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) (c C Y : ℝ) : Prop :=
  Between c C (S.mixTime S.P (1 / 4) : ℝ) Y ∧ Between c C (S.mixTime S.K (1 / 4) : ℝ) Y

private theorem Quarter.change {m n : ℕ} {D : MoveData m n} {S : SingleFiber D} {c C W Y a b : ℝ}
    (hc : 0 < c) (hC : 0 < C) (h : Quarter S c C W) (ha : a * Y ≤ W) (hb : W ≤ b * Y) :
    Quarter S (c * a) (C * b) Y := by
  have key {t : ℝ} (ht : Between c C t W) : Between (c * a) (C * b) t Y :=
    ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left ha hc.le).trans ht.1,
      by rw [mul_assoc]; exact ht.2.trans (mul_le_mul_of_nonneg_left hb hC.le)⟩
  exact ⟨key h.1, key h.2⟩

/-- A number between `m` and `m l` is a sum of `m` numbers between `1` and `l`. -/
private theorem exists_split (l : ℕ) : ∀ m r : ℕ, m ≤ r → r ≤ m * l →
    ∃ e : Fin m → ℕ, (∀ i, 1 ≤ e i ∧ e i ≤ l) ∧ ∑ i, e i = r
  | 0, r, _, h => ⟨Fin.elim0, fun i => i.elim0, by simp at h; simp [h]⟩
  | m + 1, r, h1, h2 => by
    have hl : 1 ≤ l := by
      by_contra h0
      have : l = 0 := by omega
      subst this
      omega
    have h3 : (m + 1) * l = m * l + l := Nat.succ_mul m l
    have h4 : m ≤ m * l := Nat.le_mul_of_pos_right m hl
    obtain ⟨e, he, hs⟩ := exists_split l m (r - min l (r - m)) (by omega) (by omega)
    refine ⟨Fin.cons (min l (r - m)) e, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]; omega
      · rw [Fin.cons_succ]; exact he i
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hs]
      omega

/-- The two extreme boxes with `n ^ q` states. -/
private theorem extremes (hq : 0 < q) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
    ∃ S T : SingleFiber (gridData q hq), S.card = n ^ q ∧ T.card = n ^ q ∧
      S.affDim = q ∧ T.affDim = q ∧ S.width = n - 1 ∧ T.width = n ^ q / 2 ^ (q - 1) - 1 ∧
      Quarter S c C ((S.card : ℝ) ^ (2 / (q : ℝ))) ∧ Quarter T c C ((T.card : ℝ) ^ 2) := by
  obtain ⟨c, C, hc, hC, H⟩ := both_quarter (gridData q hq)
  refine ⟨c * (1 / 4 ^ q), C * 1, by positivity, by positivity, fun n hn he => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨k, hk⟩ := he
  have hk1 : 1 ≤ k ^ (p + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : n ^ (p + 1) = 2 ^ p * (2 * k ^ (p + 1)) := by
    rw [hk, ← two_mul, mul_pow, pow_succ 2 p, mul_assoc]
  have ha : ∀ i : Fin (p + 1), 2 ≤ (Fin.cons (2 * k ^ (p + 1)) fun _ => 2 : Fin (p + 1) → ℕ) i :=
    Fin.cases (by simp only [Fin.cons_zero]; omega) fun i => by simp
  set S := grid hq (fun _ => n) fun _ => hn
  set T := grid hq _ ha
  have hS : S.card = n ^ (p + 1) := by simp [S, card_grid]
  have hT : T.card = n ^ (p + 1) := by
    rw [hpow, card_grid, Fin.prod_univ_succ]
    simp [mul_comm]
  have hSw : S.width = n - 1 := width_grid_of_le hq _ _ 0 fun _ => le_rfl
  have hTw : T.width = 2 * k ^ (p + 1) - 1 :=
    width_grid_of_le hq _ ha 0 (Fin.cases le_rfl fun i => by
      simp only [Fin.cons_zero, Fin.cons_succ]; omega)
  have h4 : (1 : ℝ) / 4 ^ (p + 1) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) p.succ_ne_zero)
  refine ⟨S, T, hS, hT, affDim_grid _ _ _, affDim_grid _ _ _, hSw, ?_,
    Quarter.change hc hC (H S (one_lt_card_grid _ _ _)) ?_ ?_,
    Quarter.change hc hC (H T (one_lt_card_grid _ _ _)) ?_ ?_⟩
  · rw [hTw, hpow, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by positivity)]
  all_goals
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hSw' : (S.width : ℝ) = n - 1 := by rw [hSw, Nat.cast_sub (by omega), Nat.cast_one]
    have hY : (S.card : ℝ) ^ (2 / ((p + 1 : ℕ) : ℝ)) = (n : ℝ) ^ 2 := by
      rw [hS, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 p.succ_ne_zero)]
      norm_num
    have hTc : (T.card : ℝ) = 2 ^ p * (T.width + 1) := by
      have : T.width + 1 = 2 * k ^ (p + 1) := by omega
      rw [hT, hpow, ← this]
      push_cast
      ring
    have hTw' : (1 : ℝ) ≤ T.width := by
      have : 1 ≤ T.width := by omega
      exact_mod_cast this
    have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  · rw [hY, hSw']
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (n : ℝ))]
  · rw [hY, hSw']
    nlinarith
  · have h5 : (T.card : ℝ) ≤ 2 ^ (p + 1) * T.width := by
      rw [hTc, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
    have h7 : ((2 : ℝ) ^ (p + 1)) ^ 2 = 4 ^ (p + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, h7] at h6
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    exact h6.trans_eq (mul_comm _ _)
  · rw [one_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [hTc]
    nlinarith

/-- Boxes with `2 ^ j` states and longest side of order `2 ^ (α j)`. -/
private theorem between_extremes (hq : 0 < q) (α : ℝ) (h1 : 1 / (q : ℝ) ≤ α) (h2 : α < 1) :
    ∃ (c C : ℝ) (j₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ j, j₀ ≤ j → ∃ S : SingleFiber (gridData q hq),
      S.card = 2 ^ j ∧ S.affDim = q ∧ Quarter S c C ((S.card : ℝ) ^ (2 * α)) := by
  obtain ⟨c, C, hc, hC, H⟩ := both_quarter (gridData q hq)
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hq' : (0 : ℝ) < (p + 1 : ℕ) := by positivity
  have hα : 0 < α := (by positivity : (0 : ℝ) < 1 / (p + 1 : ℕ)).trans_le h1
  refine ⟨c * (1 / 4), C * 4, ⌈((p + 1 : ℕ) : ℝ) / (1 - α)⌉₊, by positivity, by positivity,
    fun j hj => ?_⟩
  have hj1 : ((p + 1 : ℕ) : ℝ) ≤ j * (1 - α) :=
    (div_le_iff₀ (by linarith)).1 (Nat.ceil_le.1 hj)
  set l := ⌈α * j⌉₊
  have hl1 : α * j ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < α * j + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlj : l + p ≤ j := by
    have : ((l + p : ℕ) : ℝ) < j := by push_cast at hj1 ⊢; linarith
    exact_mod_cast this.le
  have hjl : j ≤ (p + 1) * l := by
    have h3 : (1 : ℝ) ≤ α * (p + 1 : ℕ) := (div_le_iff₀ hq').1 h1
    have h4 : (j : ℝ) ≤ (p + 1 : ℕ) * l := by
      nlinarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_left hl1 hq'.le]
    exact_mod_cast h4
  have hl : 1 ≤ l := by
    have : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hj1; linarith
      · exact h
    exact Nat.ceil_pos.2 (by positivity)
  obtain ⟨e, he, hs⟩ := exists_split l p (j - l) (by omega)
    (by have := Nat.succ_mul p l; simp only [Nat.succ_eq_add_one] at this; omega)
  have he' : ∀ i, 1 ≤ (Fin.cons l e : Fin (p + 1) → ℕ) i ∧ (Fin.cons l e : Fin (p + 1) → ℕ) i ≤ l :=
    Fin.cases ⟨hl, le_rfl⟩ he
  have ha : ∀ i, 2 ≤ 2 ^ (Fin.cons l e : Fin (p + 1) → ℕ) i := fun i =>
    le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.1 (he' i).1)
  set S := grid hq _ ha
  have hScard : S.card = 2 ^ j := by
    rw [card_grid, prod_pow_eq_pow_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hs]
    congr 1
    omega
  have hSw : S.width = 2 ^ l - 1 :=
    width_grid_of_le hq _ ha 0 fun i => Nat.pow_le_pow_right (by norm_num) (he' i).2
  have hSw' : (S.width : ℝ) = 2 ^ l - 1 := by
    rw [hSw, Nat.cast_sub Nat.one_le_two_pow]
    norm_num
  set X : ℝ := 2 ^ (α * j)
  have hX : 0 < X := by positivity
  have hY : (S.card : ℝ) ^ (2 * α) = X ^ 2 := by
    rw [hScard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast X,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hX1 : X ≤ 2 ^ l := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hl1
  have hX2 : (2 : ℝ) ^ l ≤ 2 * X := by
    rw [← Real.rpow_natCast, mul_comm, ← Real.rpow_add_one (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hl2.le
  have h2l : (2 : ℝ) ≤ 2 ^ l := le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.1 hl)
  refine ⟨S, hScard, affDim_grid _ _ _, Quarter.change hc hC (H S (one_lt_card_grid _ _ _)) ?_ ?_⟩
  · rw [hY, hSw']
    nlinarith
  · rw [hY, hSw']
    nlinarith

/-- **Sharpness of co:size.** For each `q ≥ 1` there is one matrix and one move list, with
`q` the dimension of the real kernel, for which
* for every even `n ≥ 2` two fibers with `n ^ q` states and full affine dimension have mixing times
  of order `M ^ (2 / q)` and `M ^ 2`;
* for every `1 / q ≤ α < 1` fibers with `2 ^ j` states, `j ≥ j₀`, have mixing times of order
  `M ^ (2 α)`. This range is empty for `q = 1`.

All statements hold for both kernels. -/
theorem sharp (q : ℕ) (hq : 0 < q) : ∃ D : MoveData q (q * 2), D.kerDim = q ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Even n →
      ∃ S T : SingleFiber D, S.card = n ^ q ∧ T.card = n ^ q ∧
        S.affDim = q ∧ T.affDim = q ∧ S.width = n - 1 ∧ T.width = n ^ q / 2 ^ (q - 1) - 1 ∧
        Quarter S c C ((S.card : ℝ) ^ (2 / (q : ℝ))) ∧ Quarter T c C ((T.card : ℝ) ^ 2)) ∧
    ∀ α : ℝ, 1 / (q : ℝ) ≤ α → α < 1 →
      ∃ (c C : ℝ) (j₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ j, j₀ ≤ j → ∃ S : SingleFiber D,
        S.card = 2 ^ j ∧ S.affDim = q ∧ Quarter S c C ((S.card : ℝ) ^ (2 * α)) :=
  ⟨gridData q hq, kerDim_gridData hq, extremes hq, between_extremes hq⟩

end ReflectedFiber.OrderCorollaries
