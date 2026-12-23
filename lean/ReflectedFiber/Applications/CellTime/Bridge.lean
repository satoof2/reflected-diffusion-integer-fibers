import ReflectedFiber.Applications.FiniteCells.Tables
import ReflectedFiber.Applications.ThinMargins

/-!
# From a finite certificate to the effective matrix of the tables

`HasSpeed M N b δ` is a minimum for the explicit data of `paper/check_cells.py`.
`effective_of_hasSpeed` identifies these data with the moves, the bounded cells and the joint labels
of an actual family with `b` unit rows and `b` unit columns. Its effective matrix in
Theorem A is therefore `δ` times the identity.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.CellTime

open Finset ThinMargins ThinMargins.ThinMarginData FiniteCells
open scoped RealInnerProductSpace

section Cells

variable {R S : ℕ}

theorem flat_cell (z : ℕ × ℕ → ℤ) (i : Fin R) (j : Fin S) :
    flat R S z (cellEquiv R S (i, j)) = z (i, j) := by
  have hS : 0 < S := j.pos
  have h1 : (j.1 + S * i.1) / S = i.1 := by
    rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt j.2, zero_add]
  have h2 : (j.1 + S * i.1) % S = j.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  simp [flat, cellEquiv, finProdFinEquiv, h1, h2]

theorem rectVec_eq_flat (i k : Fin R) (j l : Fin S) :
    rectVec i k j l = flat R S (rect (i, k) (j, l)) := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
  rw [flat_cell]
  simp [rectVec, FiberMix.Rect.rect, FiberMix.Rect.ind, rect, Fin.ext_iff]

theorem mem_pairs {i k : ℕ} : (i, k) ∈ pairs R ↔ i < k ∧ k < R := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk, i', hi, rfl, rfl⟩
    exact ⟨hi, hk⟩
  · rintro ⟨h1, h2⟩
    exact ⟨k, h2, i, h1, rfl, rfl⟩

/-- The rectangles of the program are the moves of the tables. -/
theorem moves_eq (hR : 2 ≤ R) (hS : 2 ≤ S) :
    (tableMoveData R S hR hS).moves = (rects R S).toFinset := by
  ext g
  rw [mem_tableMoves_iff, List.mem_toFinset]
  simp only [rects, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, k, j, l, h1, h2, rfl⟩
    exact ⟨(i, k), mem_pairs.2 ⟨h1, k.2⟩, (j, l), mem_pairs.2 ⟨h2, l.2⟩,
      (rectVec_eq_flat i k j l).symm⟩
  · rintro ⟨⟨i, k⟩, hr, ⟨j, l⟩, hc, rfl⟩
    obtain ⟨h1, h2⟩ := mem_pairs.1 hr
    obtain ⟨h3, h4⟩ := mem_pairs.1 hc
    exact ⟨⟨i, h1.trans h2⟩, ⟨k, h2⟩, ⟨j, h3.trans h4⟩, ⟨l, h4⟩, h1, h3,
      (rectVec_eq_flat ⟨i, h1.trans h2⟩ ⟨k, h2⟩ ⟨j, h3.trans h4⟩ ⟨l, h4⟩).symm⟩

/-- Every integer vector is given by a function of the cell. -/
theorem exists_flat (z : Fin (R * S) → ℤ) : ∃ w, flat R S w = z := by
  refine ⟨fun p => if h : p.1 < R ∧ p.2 < S then
    z (cellEquiv R S (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)) else 0, funext fun a => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  rw [flat_cell]
  simp

end Cells

/-- The values in Theorem A depend only on the moves, the bounded cells and the labels. -/
theorem cellValues_congr {m m' n : ℕ} {D : MoveData m n} {D' : MoveData m' n}
    (hD : D.moves = D'.moves) {H H' : Finset (Fin n)} (hH : H = H') {Y : Finset (H → ℤ)}
    {Y' : Finset (H' → ℤ)} (hY : ∀ z : Fin n → ℤ, restr H z ∈ Y ↔ restr H' z ∈ Y')
    (V : Submodule ℝ (E n)) (v : V) : D.cellValues V H Y v = D'.cellValues V H' Y' v := by
  subst hH
  have h : Y = Y' := by
    ext y
    have := hY fun i => if h : i ∈ H then y ⟨i, h⟩ else 0
    have e : restr H (fun i => if h : i ∈ H then y ⟨i, h⟩ else 0) = y := by
      funext i
      simp [restr]
    rwa [e] at this
  subst h
  simp only [MoveData.cellValues, MoveData.cellCost, MoveData.prob, MoveData.s, hD]

variable {r s M N b : ℕ}

theorem thinH_eq : thinH M (M + b) N (N + b) = (cellIdx M N b).toFinset := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv (M + b) (N + b)).surjective a
  have h1 := flat_cell (fun p => (p.1 : ℤ)) i j
  have h2 := flat_cell (fun p => (p.2 : ℤ)) i j
  simp only [flat, Nat.cast_inj] at h1 h2
  rw [mem_thinH_iff, List.mem_toFinset, cellIdx, List.mem_filter, h1, h2]
  simp

variable (d : ThinMarginData r M (M + b) s N (N + b))
  (hr : ∀ i : Fin (M + b), M ≤ i.1 → d.rowBound i = 1)
  (hc : ∀ j : Fin (N + b), N ≤ j.1 → d.colBound j = 1)

include hr hc in
/-- **The joint labels** of the family are those enumerated by the program. -/
theorem labels_iff (z : Fin ((M + b) * (N + b)) → ℤ) :
    restr (thinH M (M + b) N (N + b)) z ∈ d.thinY ↔
      restr (cellIdx M N b).toFinset z ∈ tableLabels M N b := by
  obtain ⟨w, rfl⟩ := exists_flat z
  rw [restr_mem_tableLabels, d.mem_thinY_iff]
  simp only [restr, flat_cell]
  refine and_congr ⟨fun h p hp => ?_, fun h a => ?_⟩ (and_congr ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    ⟨fun h j hj => ?_, fun h j hj => ?_⟩)
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cells.1 hp
    have := h ⟨cellEquiv _ _ (⟨p.1, h1⟩, ⟨p.2, h2⟩), (mem_thinH_iff ..).2 h3⟩
    rwa [flat_cell] at this
  · obtain ⟨a, ha⟩ := a
    obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv (M + b) (N + b)).surjective a
    rw [flat_cell]
    exact h _ (mem_cells.2 ⟨⟨i.2, j.2⟩, (mem_thinH_iff ..).1 ha⟩)
  · have := h ⟨M + i, by omega⟩ (Nat.le_add_right _ _)
    rw [hr _ (Nat.le_add_right _ _)] at this
    rw [sum_range]
    exact_mod_cast this
  · have := h (i.1 - M) (by omega)
    rw [sum_range, Nat.add_sub_cancel' hi] at this
    rw [hr i hi, this, Nat.cast_one]
  · have := h ⟨N + j, by omega⟩ (Nat.le_add_right _ _)
    rw [hc _ (Nat.le_add_right _ _)] at this
    rw [sum_range]
    exact_mod_cast this
  · have := h (j.1 - N) (by omega)
    rw [sum_range, Nat.add_sub_cancel' hj] at this
    rw [hc j hj, this, Nat.cast_one]

include hr hc in
/-- The number of joint labels is the length of the enumeration. -/
theorem card_thinY : #d.thinY = (labels M N b).length := by
  rw [← (encodes_tableLabels M N b).card_eq]
  have key : ∀ (H : Finset (Fin ((M + b) * (N + b)))) (h : thinH M (M + b) N (N + b) = H)
      (Y' : Finset (H → ℤ)), (∀ z, restr (thinH M (M + b) N (N + b)) z ∈ d.thinY ↔
        restr H z ∈ Y') → #d.thinY = #Y' := by
    rintro _ rfl Y' h
    congr 1
    ext y
    have := h fun i => if h : i ∈ thinH M (M + b) N (N + b) then y ⟨i, h⟩ else 0
    have e : restr (thinH M (M + b) N (N + b)) (fun i =>
        if h : i ∈ thinH M (M + b) N (N + b) then y ⟨i, h⟩ else 0) = y := by
      funext i
      simp [restr]
    rwa [e] at this
  exact key _ thinH_eq _ (labels_iff d hr hc)

/-- The test matrix is a tangent direction of the surviving block. -/
theorem testCell_mem : toE (testCell (M + b) (N + b)) ∈ d.tailScalingLimit.V := by
  have h1 := d.hr
  have h2 := d.hs
  have hR := d.hR
  have hS := d.hS
  let i₀ : Fin (M + b) := ⟨0, by omega⟩
  let i₁ : Fin (M + b) := ⟨1, by omega⟩
  let j₀ : Fin (N + b) := ⟨0, by omega⟩
  let j₁ : Fin (N + b) := ⟨1, by omega⟩
  have e : testCell (M + b) (N + b) = rectVec i₀ i₁ j₀ j₁ := (rectVec_eq_flat i₀ i₁ j₀ j₁).symm
  have ev (u : Fin (M + b)) (v : Fin (N + b)) :
      toE (testCell (M + b) (N + b)) (cellEquiv _ _ (u, v)) =
        ((if u = i₀ then (1 : ℝ) else 0) - if u = i₁ then 1 else 0) *
          ((if v = j₀ then 1 else 0) - if v = j₁ then 1 else 0) := by
    rw [toE_apply, e]
    simp [rectVec, FiberMix.Rect.rect, FiberMix.Rect.ind]
  rw [d.tailScalingLimit_V_eq]
  refine ⟨fun u v huv => ?_, fun u => ?_, fun v => ?_⟩
  · rw [ev]
    by_cases hu : u.1 < r
    · have hv : ¬v.1 < s := fun hv => huv ⟨hu, hv⟩
      have a0 : v ≠ j₀ := fun h => hv (by rw [h]; change 0 < s; omega)
      have a1 : v ≠ j₁ := fun h => hv (by rw [h]; change 1 < s; omega)
      simp [a0, a1]
    · have a0 : u ≠ i₀ := fun h => hu (by rw [h]; change 0 < r; omega)
      have a1 : u ≠ i₁ := fun h => hu (by rw [h]; change 1 < r; omega)
      simp [a0, a1]
  · simp only [ev, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self, mul_zero]
  · simp only [ev, ← sum_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self, zero_mul]

include d in
theorem testCell_ne_zero : toE (testCell (M + b) (N + b)) ≠ 0 := by
  have h1 := d.hR
  have h2 := d.hS
  intro h
  have h3 := congrArg (fun x : E ((M + b) * (N + b)) =>
    x (cellEquiv _ _ (⟨0, by omega⟩, ⟨0, by omega⟩))) h
  simp only [toE_apply, testCell, flat_cell] at h3
  simp [rect] at h3

include hr hc in
/-- **Certificate to diffusion.** A verified finite speed is the effective matrix of Theorem A for
every family of tables with `b` unit rows and `b` unit columns. -/
theorem effective_of_hasSpeed {δ : ℝ} (h : HasSpeed M N b δ) :
    IsEffective d.tailScalingLimit d.tailBoundedLabels
      (δ • ContinuousLinearMap.id ℝ d.tailScalingLimit.V) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective d.tailScalingLimit d.tailBoundedLabels
  obtain ⟨D, -, hq, hD⟩ := effective_isotropic d hC
  obtain ⟨h1, h2⟩ := h
  have ha := testCell_mem d
  have h3 := h2 d.tailScalingLimit.V ha 1
  have h4 := hC.formula ⟨(1 : ℝ) • toE (testCell (M + b) (N + b)), Submodule.smul_mem _ 1 ha⟩
  have h5 : d.moveData.cellValues d.tailScalingLimit.V d.tailBoundedLabels.H d.tailBoundedLabels.Y
      = (tableData (M + b) (N + b) h1).cellValues d.tailScalingLimit.V (cellIdx M N b).toFinset
        (tableLabels M N b) :=
    funext fun v => cellValues_congr (moves_eq d.hR d.hS) thinH_eq (labels_iff d hr hc) _ v
  rw [h5] at h4
  have h6 := h4.unique h3
  rw [hq] at h6
  have h7 : D = δ := mul_right_cancel₀
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (smul_ne_zero one_ne_zero (testCell_ne_zero d)))) h6
  rw [← h7, ← hD]
  exact hC

end ReflectedFiber.CellTime
