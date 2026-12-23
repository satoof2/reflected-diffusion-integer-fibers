import ReflectedFiber.Applications.Clocks
import ReflectedFiber.Applications.TriangleFold.Table

/-!
# The two walks of the triangular family, for one `n`

`paper/tables.tex`, Chapter "Which bounds improve for two-row tables?", paragraphs "The benchmark"
and "A triangle with a numerical upper and lower bound".

* `tableWalk n`: the `2 × 3` tables with row sums `(n, 2n)` and column sums `(n, n, n)`, with the
  half-lazy walk of rectangle switches. `tableTime n` is its mixing time at accuracy `1/4`.
* `Config n`, `particleP n`, `particleTime n`: triples of natural numbers with sum `n`. Each ordered
  transfer between two sites has probability `1/12`. This is defined without `MoveData`.
* `particleTime_eq`: the first row identifies the two walks, so the two mixing times are equal.
* `mixTime_family`: the family of TriangleFold at the index `k` is `tableWalk (k + 1)`.
-/

noncomputable section

namespace ReflectedFiber.TriangleBracket

open Finset ReflectedFiber.ThinMargins

/-! ### The tables -/

/-- Row sums `(n, 2n)`. -/
def rowSum (n : ℕ) : Fin 2 → ℕ := ![n, 2 * n]

/-- Column sums `(n, n, n)`. -/
def colSum (n : ℕ) : Fin 3 → ℕ := fun _ => n

theorem total (n : ℕ) : ∑ j, colSum n j = ∑ i, rowSum n i := by
  simp [rowSum, colSum, Fin.sum_univ_two]
  ring

/-- The rectangle switches of `2 × 3` tables. -/
abbrev moves : MoveData (2 + 3) (2 * 3) := tableMoveData 2 3 le_rfl (by norm_num)

/-- The tables for one `n`. -/
def tableWalk (n : ℕ) : SingleFiber moves where
  rhs := tableRhs (rowSum n) (colSum n)
  finite := tableFiber_finite _ _ _ _
  nonempty := tableFiber_nonempty _ _ (total n)
  preconnected := tableFiberGraph_preconnected _ _ (total n)

/-- The worst-case mixing time of the tables at accuracy `1/4`, in proposals. -/
def tableTime (n : ℕ) : ℕ := (tableWalk n).mixTime (tableWalk n).P (1 / 4)

/-- The threshold is attained. -/
theorem tableTime_spec (n : ℕ) :
    (tableWalk n).worstTV (tableWalk n).P (tableTime n) ≤ 1 / 4 ∧
      ∀ m < tableTime n, 1 / 4 < (tableWalk n).worstTV (tableWalk n).P m :=
  ⟨((tableWalk n).mixTime_P_le_iff (by norm_num)).1 le_rfl,
    fun _ hm => not_le.1 fun h => absurd (((tableWalk n).mixTime_P_le_iff (by norm_num)).2 h)
      (not_le.2 hm)⟩

/-- The family of TriangleFold consists of these walks. -/
theorem mixTime_family (k : ℕ) (ε : ℝ) : TriangleFold.data.family.mixTime k ε =
    (tableWalk (k + 1)).mixTime (tableWalk (k + 1)).P ε := rfl

/-- A signed proposal has probability `1/12`. -/
theorem prob_eq : moves.prob = 1 / 12 := by
  rw [tableMoveData_prob]
  norm_num

/-! ### The three-site particle chain -/

/-- `n` particles on three sites. -/
abbrev Config (n : ℕ) : Type := {r : Fin 3 → ℕ // r 0 + r 1 + r 2 = n}

instance (n : ℕ) : Finite (Config n) := by
  refine Finite.of_injective (fun r (i : Fin 3) => (⟨r.1 i, ?_⟩ : Fin (n + 1))) fun r w h => ?_
  · have := r.2
    fin_cases i <;> simp <;> omega
  · exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

instance (n : ℕ) : Fintype (Config n) := Fintype.ofFinite _

/-- Move one particle from the site `i` to the site `j`. The transfer is rejected if `i` is empty. -/
def transfer {n : ℕ} (r : Config n) (i j : Fin 3) : Config n :=
  if h : i ≠ j ∧ 0 < r.1 i then
    ⟨fun k => if k = i then r.1 k - 1 else if k = j then r.1 k + 1 else r.1 k, by
      have := r.2
      obtain ⟨h1, h2⟩ := h
      fin_cases i <;> fin_cases j <;> simp at h1 h2 ⊢ <;> omega⟩
  else r

/-- With probability `1/2` hold. Each ordered transfer has probability `1/12`. -/
def particleP (n : ℕ) : Matrix (Config n) (Config n) ℝ := fun r w =>
  (if r = w then 1 / 2 else 0) +
    ∑ i, ∑ j, if i = j then 0 else 1 / 12 * if transfer r i j = w then 1 else 0

/-- The worst total variation distance to the uniform law after `m` steps. -/
def particleTV (n m : ℕ) : ℝ :=
  ⨆ r : Config n, 1 / 2 * ∑ w, |(particleP n ^ m) r w - (Fintype.card (Config n) : ℝ)⁻¹|

/-- The worst-case mixing time at accuracy `1/4`, in proposals. -/
def particleTime (n : ℕ) : ℕ := sInf {m | particleTV n m ≤ 1 / 4}

/-! ### The first row -/

/-- The entry in row `i` and column `j`. -/
def cell {n : ℕ} (z : (tableWalk n).State) (i : Fin 2) (j : Fin 3) : ℤ :=
  z.1 (cellEquiv 2 3 (i, j))

theorem cell_nonneg {n : ℕ} (z : (tableWalk n).State) (i : Fin 2) (j : Fin 3) : 0 ≤ cell z i j :=
  z.2.1 _

theorem cells {n : ℕ} (z : (tableWalk n).State) :
    cell z 0 0 + cell z 0 1 + cell z 0 2 = n ∧ ∀ j, cell z 0 j + cell z 1 j = n := by
  let x := tableFiberEquiv (R := 2) (S := 3) le_rfl (by norm_num) (rowSum n) (colSum n) z
  have h1 := x.row 0
  rw [Fin.sum_univ_three] at h1
  exact ⟨h1, fun j => (Fin.sum_univ_two fun i => x.val (i, j)).symm.trans (x.col j)⟩

theorem ext_cell {n : ℕ} {z w : (tableWalk n).State} (h : ∀ j, cell z 0 j = cell w 0 j) :
    z = w := by
  refine Subtype.ext (funext fun a => ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 3).surjective a
  change cell z i j = cell w i j
  have h1 := (cells z).2 j
  have h2 := (cells w).2 j
  have h3 := h j
  fin_cases i
  · exact h3
  · change cell z 1 j = cell w 1 j
    omega

/-- The first row of a table. -/
def firstRow {n : ℕ} (z : (tableWalk n).State) : Config n :=
  ⟨fun j => (cell z 0 j).toNat, by
    have h := (cells z).1
    have h0 := cell_nonneg z 0 0
    have h1 := cell_nonneg z 0 1
    have h2 := cell_nonneg z 0 2
    change (cell z 0 0).toNat + (cell z 0 1).toNat + (cell z 0 2).toNat = n
    omega⟩

theorem firstRow_cast {n : ℕ} (z : (tableWalk n).State) (j : Fin 3) :
    ((firstRow z).1 j : ℤ) = cell z 0 j := Int.toNat_of_nonneg (cell_nonneg z 0 j)

theorem firstRow_bijective (n : ℕ) : Function.Bijective (firstRow (n := n)) := by
  constructor
  · intro z w h
    refine ext_cell fun j => ?_
    rw [← firstRow_cast, ← firstRow_cast, h]
  · intro r
    have hr := r.2
    have hle (j : Fin 3) : r.1 j ≤ n := by fin_cases j <;> simp <;> omega
    let x : FiberMix.Rect.Table (rowSum n) (colSum n) :=
      ⟨fun p => if p.1 = 0 then (r.1 p.2 : ℤ) else n - r.1 p.2,
        (FiberMix.Rect.mem_fiber_iff _ _ _).2 ⟨fun p => by
          have := hle p.2
          split_ifs <;> omega, fun i => by
          fin_cases i <;> simp [Fin.sum_univ_three, rowSum] <;> omega, fun j => by
          simp [Fin.sum_univ_two, colSum]⟩⟩
    refine ⟨(tableFiberEquiv (R := 2) (S := 3) le_rfl (by norm_num) _ _).symm x, ?_⟩
    refine Subtype.ext (funext fun j => ?_)
    have h : cell ((tableFiberEquiv (R := 2) (S := 3) le_rfl (by norm_num) (rowSum n)
        (colSum n)).symm x) 0 j = r.1 j := vecOfTable_apply x.1 0 j
    exact Int.ofNat_inj.1 ((firstRow_cast _ j).trans h)

/-- The first row as an equivalence of the two state spaces. -/
def rowEquiv (n : ℕ) : (tableWalk n).State ≃ Config n :=
  Equiv.ofBijective firstRow (firstRow_bijective n)

theorem add_le {n : ℕ} (z : (tableWalk n).State) {i k : Fin 3} (h : i ≠ k) :
    cell z 0 i + cell z 0 k ≤ n := by
  have h1 := (cells z).1
  have a := cell_nonneg z 0 0
  have b := cell_nonneg z 0 1
  have c := cell_nonneg z 0 2
  fin_cases i <;> fin_cases k <;> first
    | exact absurd rfl h
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)

/-- A proposal of the tables is a transfer in the first row, with the same rejections. -/
theorem firstRow_step {n : ℕ} (z : (tableWalk n).State) {i j : Fin 3} (hij : i ≠ j)
    {g : Fin (2 * 3) → ℤ} (hA : moves.A.mulVec g = 0)
    (h0 : ∀ k, g (cellEquiv 2 3 (0, k)) = (if k = j then 1 else 0) - if k = i then 1 else 0)
    (h1 : ∀ k, g (cellEquiv 2 3 (1, k)) = (if k = i then 1 else 0) - if k = j then 1 else 0) :
    firstRow (moves.step z g) = transfer (firstRow z) i j := by
  have hc := cells z
  have hn := cell_nonneg z
  have hi := firstRow_cast z i
  by_cases h : 0 < (firstRow z).1 i
  · have hm : z.1 + g ∈ moves.fiber (tableWalk n).rhs := by
      refine ⟨fun a => ?_, by rw [Matrix.mulVec_add, hA, add_zero]; exact z.2.2⟩
      obtain ⟨⟨u, k⟩, rfl⟩ := (cellEquiv 2 3).surjective a
      change 0 ≤ cell z u k + g _
      have b1 := hc.1
      have b2 := hc.2 k
      have b3 := hn 0 0
      have b4 := hn 0 1
      have b5 := hn 0 2
      have b6 := hn u k
      fin_cases u
      · change 0 ≤ cell z 0 k + g (cellEquiv 2 3 (0, k))
        change 0 ≤ cell z 0 k at b6
        rw [h0]
        split_ifs with e1 e2 e2
        · omega
        · omega
        · subst e2; omega
        · omega
      · change 0 ≤ cell z 1 k + g (cellEquiv 2 3 (1, k))
        change 0 ≤ cell z 1 k at b6
        rw [h1]
        split_ifs with e1 e2 e2
        · omega
        · omega
        · have := add_le z (Ne.symm e1)
          omega
        · omega
    rw [MoveData.step, dite_eq_left hm, transfer, dite_eq_left ⟨hij, h⟩]
    refine Subtype.ext (funext fun k => ?_)
    have a := firstRow_cast (⟨z.1 + g, hm⟩ : (tableWalk n).State) k
    have b : cell (⟨z.1 + g, hm⟩ : (tableWalk n).State) 0 k = cell z 0 k + _ :=
      congrArg (cell z 0 k + ·) (h0 k)
    have c := firstRow_cast z k
    rw [b, ← c] at a
    dsimp only
    by_cases e1 : k = i
    · subst e1
      rw [ite_eq_left rfl, ite_eq_right hij] at a
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right e1] at a ⊢
      split_ifs at a ⊢ <;> omega
  · have hm : z.1 + g ∉ moves.fiber (tableWalk n).rhs := fun hm => by
      have a : 0 ≤ cell z 0 i + g (cellEquiv 2 3 (0, i)) := hm.1 _
      rw [h0, ite_eq_right hij, ite_eq_left rfl] at a
      omega
    rw [MoveData.step, dite_eq_right hm, transfer, dite_eq_right fun e => h e.2]

theorem rect_cells (j l k : Fin 3) :
    rectVec (R := 2) 0 1 j l (cellEquiv 2 3 (0, k)) =
        (if k = j then 1 else 0) - (if k = l then 1 else 0) ∧
      rectVec (R := 2) 0 1 j l (cellEquiv 2 3 (1, k)) =
        (if k = l then 1 else 0) - (if k = j then 1 else 0) := by
  constructor
  · exact (vecOfTable_apply (R := 2) (S := 3) _ 0 k).trans
      (by simp [FiberMix.Rect.rect, FiberMix.Rect.ind])
  · exact (vecOfTable_apply (R := 2) (S := 3) _ 1 k).trans
      (by simp [FiberMix.Rect.rect, FiberMix.Rect.ind])

theorem rect_mem {j l : Fin 3} (h : j < l) : rectVec (R := 2) 0 1 j l ∈ moves.moves :=
  (mem_tableMoves_iff _ _).2 ⟨0, 1, j, l, by decide, h, rfl⟩

theorem step_rect {n : ℕ} (z : (tableWalk n).State) {j l : Fin 3} (h : j < l) :
    firstRow (moves.step z (rectVec 0 1 j l)) = transfer (firstRow z) l j ∧
      firstRow (moves.step z (-rectVec 0 1 j l)) = transfer (firstRow z) j l := by
  have hA := moves.mulVec_eq_zero _ (rect_mem h)
  refine ⟨firstRow_step z h.ne' hA (fun k => (rect_cells j l k).1) fun k => (rect_cells j l k).2,
    firstRow_step z h.ne (by rw [Matrix.mulVec_neg, hA, neg_zero]) (fun k => ?_) fun k => ?_⟩
  · rw [Pi.neg_apply, (rect_cells j l k).1, neg_sub]
  · rw [Pi.neg_apply, (rect_cells j l k).2, neg_sub]

/-- The three rectangles. -/
theorem sum_moves (f : (Fin (2 * 3) → ℤ) → ℝ) : ∑ g ∈ moves.moves, f g =
    f (rectVec 0 1 0 1) + f (rectVec 0 1 0 2) + f (rectVec 0 1 1 2) := by
  classical
  have h : moves.moves = {rectVec 0 1 0 1, rectVec 0 1 0 2, rectVec 0 1 1 2} := by
    ext g
    rw [mem_tableMoves_iff]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, k, j, l, h1, h2, rfl⟩
      fin_cases i <;> fin_cases k <;> simp at h1
      fin_cases j <;> fin_cases l <;> simp at h2 ⊢
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, 0, 1, by decide, by decide, rfl⟩
      · exact ⟨0, 1, 0, 2, by decide, by decide, rfl⟩
      · exact ⟨0, 1, 1, 2, by decide, by decide, rfl⟩
  have e (j l j' l' k : Fin 3) (hh : rectVec (R := 2) 0 1 j l = rectVec 0 1 j' l') :
      ((if k = j then 1 else 0) - (if k = l then 1 else 0) : ℤ) =
        (if k = j' then 1 else 0) - (if k = l' then 1 else 0) := by
    rw [← (rect_cells j l k).1, hh, (rect_cells j' l' k).1]
  rw [h, sum_insert, sum_insert, sum_singleton, add_assoc]
  · rw [mem_singleton]
    exact fun hh => absurd (e _ _ _ _ 0 hh) (by decide)
  · rw [mem_insert, mem_singleton]
    rintro (hh | hh)
    · exact absurd (e _ _ _ _ 1 hh) (by decide)
    · exact absurd (e _ _ _ _ 0 hh) (by decide)

/-- **The two transition matrices agree.** -/
theorem particleP_firstRow {n : ℕ} (z w : (tableWalk n).State) :
    particleP n (firstRow z) (firstRow w) = (tableWalk n).P z w := by
  have h (g) : (moves.step z g = w) = (firstRow (moves.step z g) = firstRow w) :=
    propext (firstRow_bijective n).1.eq_iff.symm
  have a := step_rect z (show (0 : Fin 3) < 1 by decide)
  have b := step_rect z (show (0 : Fin 3) < 2 by decide)
  have c := step_rect z (show (1 : Fin 3) < 2 by decide)
  rw [particleP, SingleFiber.P, MoveData.P, sum_moves]
  simp only [h, a.1, a.2, b.1, b.2, c.1, c.2, prob_eq, (firstRow_bijective n).1.eq_iff,
    Fin.sum_univ_three]
  simp [mul_add]
  ring

theorem particleP_pow (n m : ℕ) :
    particleP n ^ m = Matrix.reindexAlgEquiv ℝ ℝ (rowEquiv n) ((tableWalk n).P ^ m) := by
  rw [map_pow]
  congr 1
  ext r w
  obtain ⟨z, rfl⟩ := (rowEquiv n).surjective r
  obtain ⟨y, rfl⟩ := (rowEquiv n).surjective w
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  exact particleP_firstRow z y

theorem particleTV_eq (n m : ℕ) : particleTV n m = (tableWalk n).worstTV (tableWalk n).P m := by
  rw [particleTV, SingleFiber.worstTV]
  refine ((rowEquiv n).iSup_congr fun z => ?_).symm
  rw [SingleFiber.tv, SingleFiber.card, Fintype.card_congr (rowEquiv n),
    ← (rowEquiv n).sum_comp, particleP_pow]
  simp

/-- **The tables and the particle chain have the same mixing time.** -/
theorem particleTime_eq (n : ℕ) : particleTime n = tableTime n := by
  simp only [particleTime, tableTime, SingleFiber.mixTime, particleTV_eq]

end ReflectedFiber.TriangleBracket
