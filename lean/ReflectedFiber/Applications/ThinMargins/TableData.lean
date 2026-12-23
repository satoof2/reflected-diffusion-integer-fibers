import ReflectedFiber.Applications.Rectangles
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Concrete `MoveData`, `FiberFamily`, and permutation actions for `R × S` tables

This module constructs `tableMoveData R S : MoveData (R + S) (R * S)` directly from
`FiberMix.Rect.marginMat` and `FiberMix.Rect.rectMoves`, proves that its proposal probability is
`1 / (R * (R - 1) * S * (S - 1))`, bridges its fibers to `FiberMix.Rect.Table`, and defines the
orthogonal action of `Equiv.Perm (Fin R) × Equiv.Perm (Fin S)` on coordinates, `E (R * S)`,
and rectangle moves.
-/

noncomputable section

namespace ReflectedFiber.ThinMargins

open Finset Filter FiberMix

/-- Canonical indexing of `R × S` table cells in `Fin (R * S)`. -/
def cellEquiv (R S : ℕ) : Fin R × Fin S ≃ Fin (R * S) :=
  finProdFinEquiv

/-- Canonical indexing of `R` row margins and `S` column margins in `Fin (R + S)`. -/
def marginEquiv (R S : ℕ) : Fin R ⊕ Fin S ≃ Fin (R + S) :=
  finSumFinEquiv

/-- Transport a table-indexed integer vector to `Fin (R * S) → ℤ`. -/
def vecOfTable {R S : ℕ} (z : Fin R × Fin S → ℤ) : Fin (R * S) → ℤ :=
  z ∘ (cellEquiv R S).symm

theorem vecOfTable_injective (R S : ℕ) : Function.Injective (@vecOfTable R S) :=
  fun _ _ h => funext fun p => by
    have := congrFun h (cellEquiv R S p)
    simpa [vecOfTable] using this

@[simp] theorem vecOfTable_apply {R S : ℕ} (z : Fin R × Fin S → ℤ) (i : Fin R) (j : Fin S) :
    vecOfTable z (cellEquiv R S (i, j)) = z (i, j) := by
  simp [vecOfTable]

@[simp] theorem vecOfTable_neg {R S : ℕ} (z : Fin R × Fin S → ℤ) :
    vecOfTable (-z) = -vecOfTable z := rfl

@[simp] theorem vecOfTable_add {R S : ℕ} (z w : Fin R × Fin S → ℤ) :
    vecOfTable (z + w) = vecOfTable z + vecOfTable w := rfl

@[simp] theorem vecOfTable_sub {R S : ℕ} (z w : Fin R × Fin S → ℤ) :
    vecOfTable (z - w) = vecOfTable z - vecOfTable w := rfl

/-- The `R + S` margin right-hand side for row sums `r` and column sums `c`. -/
def tableRhs {R S : ℕ} (r : Fin R → ℕ) (c : Fin S → ℕ) : Fin (R + S) → ℤ :=
  Rect.margins r c ∘ (marginEquiv R S).symm

@[simp] theorem tableRhs_row {R S : ℕ} (r : Fin R → ℕ) (c : Fin S → ℕ) (i : Fin R) :
    tableRhs r c (marginEquiv R S (Sum.inl i)) = (r i : ℤ) := by
  simp [tableRhs, Rect.margins]

@[simp] theorem tableRhs_col {R S : ℕ} (r : Fin R → ℕ) (c : Fin S → ℕ) (j : Fin S) :
    tableRhs r c (marginEquiv R S (Sum.inr j)) = (c j : ℤ) := by
  simp [tableRhs, Rect.margins]

/-- The margin constraint matrix on `Fin (R * S)`. -/
def tableMatrix (R S : ℕ) : Matrix (Fin (R + S)) (Fin (R * S)) ℤ :=
  (Rect.marginMat (Fin R) (Fin S)).submatrix (marginEquiv R S).symm (cellEquiv R S).symm

theorem tableMatrix_mulVec {R S : ℕ} (z : Fin R × Fin S → ℤ) :
    (tableMatrix R S).mulVec (vecOfTable z) =
      (Rect.marginMat (Fin R) (Fin S)).mulVec z ∘ (marginEquiv R S).symm := by
  funext k
  simpa [tableMatrix, vecOfTable, Matrix.mulVec, dotProduct] using
    (cellEquiv R S).symm.sum_comp
      (fun p => Rect.marginMat (Fin R) (Fin S) ((marginEquiv R S).symm k) p * z p)

/-- The rectangle move `rect i k j l` transported to `Fin (R * S) → ℤ`. -/
def rectVec {R S : ℕ} (i k : Fin R) (j l : Fin S) : Fin (R * S) → ℤ :=
  vecOfTable (Rect.rect i k j l)

/-- The concrete `MoveData` for `R × S` contingency tables with rectangle switches. -/
def tableMoveData (R S : ℕ) (hR : 2 ≤ R) (hS : 2 ≤ S) : MoveData (R + S) (R * S) := by
  have : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.2 hR
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
  classical
  let B := Rect.rectMoves (Fin R) (Fin S)
  refine
    { A := tableMatrix R S
      moves := B.val.image vecOfTable
      moves_nonempty := B.property.1.image _
      ne_zero := ?_
      mulVec_eq_zero := ?_
      neg_notMem := ?_ }
  · intro g hg
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
    intro h0
    exact (B.property.2 v hv).1 (vecOfTable_injective R S (by simpa [vecOfTable] using h0))
  · intro g hg
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
    rw [tableMatrix_mulVec, (B.property.2 v hv).2.1]
    rfl
  · intro g hg hneg
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
    obtain ⟨w, hw, hwv⟩ := mem_image.1 hneg
    have hweq : w = -v := vecOfTable_injective R S hwv
    exact (B.property.2 v hv).2.2 (hweq ▸ hw)

theorem mem_tableMoves_iff {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) {g : Fin (R * S) → ℤ} :
    g ∈ (tableMoveData R S hR hS).moves ↔
      ∃ i k : Fin R, ∃ j l : Fin S, i < k ∧ j < l ∧ g = rectVec i k j l := by
  classical
  simp only [tableMoveData, Rect.rectMoves, Rect.rectSet, Rect.quads, mem_image, mem_filter,
    mem_univ, true_and, rectVec]
  constructor
  · rintro ⟨v, ⟨⟨⟨i, k⟩, ⟨j, l⟩⟩, ⟨hik, hjl⟩, rfl⟩, rfl⟩
    exact ⟨i, k, j, l, hik, hjl, rfl⟩
  · rintro ⟨i, k, j, l, hik, hjl, rfl⟩
    exact ⟨Rect.rect i k j l, ⟨((i, k), (j, l)), ⟨hik, hjl⟩, rfl⟩, rfl⟩

theorem tableMoveData_s (R S : ℕ) (hR : 2 ≤ R) (hS : 2 ≤ S) :
    (tableMoveData R S hR hS).s = R.choose 2 * S.choose 2 := by
  have : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.2 hR
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
  classical
  change ((Rect.rectMoves (Fin R) (Fin S)).val.image vecOfTable).card = _
  rw [card_image_of_injective _ (vecOfTable_injective R S)]
  simpa [Rect.rectMoves] using card_rectSet (I := Fin R) (J := Fin S)

theorem tableMoveData_prob (R S : ℕ) (hR : 2 ≤ R) (hS : 2 ≤ S) :
    (tableMoveData R S hR hS).prob = 1 / ((R : ℝ) * (R - 1) * S * (S - 1)) := by
  rw [MoveData.prob, tableMoveData_s]
  have hR' : ((R.choose 2 : ℕ) : ℝ) = (R : ℝ) * (R - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h1 : 1 ≤ R := by omega
    have h2 : 2 ∣ R * (R - 1) := Nat.even_mul_pred_self R |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat]
  have hS' : ((S.choose 2 : ℕ) : ℝ) = (S : ℝ) * (S - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h1 : 1 ≤ S := by omega
    have h2 : 2 ∣ S * (S - 1) := Nat.even_mul_pred_self S |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat]
  push_cast
  rw [hR', hS']
  ring

/-! ### Equivalence with `FiberMix.Rect.Table` and `FiberFamily` construction -/

/-- Canonical equivalence between the `MoveData` fiber and `FiberMix.Rect.Table r c`. -/
def tableFiberEquiv {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) (r : Fin R → ℕ) (c : Fin S → ℕ) :
    (tableMoveData R S hR hS).fiber (tableRhs r c) ≃ Rect.Table r c where
  toFun z :=
    ⟨z.1 ∘ cellEquiv R S, fun p => z.2.1 (cellEquiv R S p), by
      have hz := z.2.2
      have hvec : vecOfTable (z.1 ∘ cellEquiv R S) = z.1 := by
        funext a; simp [vecOfTable]
      rw [← hvec] at hz
      change (tableMatrix R S).mulVec (vecOfTable (z.1 ∘ cellEquiv R S)) = tableRhs r c at hz
      rw [tableMatrix_mulVec] at hz
      funext u
      have := congrFun hz (marginEquiv R S u)
      simpa [tableRhs] using this⟩
  invFun x :=
    ⟨vecOfTable x.1, fun a => x.2.1 ((cellEquiv R S).symm a), by
      change (tableMatrix R S).mulVec (vecOfTable x.1) = tableRhs r c
      rw [tableMatrix_mulVec, x.2.2]
      rfl⟩
  left_inv z := by
    ext a
    simp [vecOfTable]
  right_inv x := Subtype.ext (funext fun p => by simp [vecOfTable])

theorem tableFiber_finite {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) (r : Fin R → ℕ) (c : Fin S → ℕ) :
    ((tableMoveData R S hR hS).fiber (tableRhs r c)).Finite := by
  have : Finite ((tableMoveData R S hR hS).fiber (tableRhs r c)) :=
    Finite.of_equiv (Rect.Table r c) (tableFiberEquiv hR hS r c).symm
  exact Set.toFinite _

theorem tableFiber_nonempty {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S) {r : Fin R → ℕ} {c : Fin S → ℕ}
    (ht : ∑ j, c j = ∑ i, r i) :
    ((tableMoveData R S hR hS).fiber (tableRhs r c)).Nonempty := by
  have : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin S) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x⟩ := two_nonempty (r := r) (c := c) rfl ht
  exact ⟨((tableFiberEquiv hR hS r c).symm x).1, ((tableFiberEquiv hR hS r c).symm x).2⟩

theorem tableFiberGraph_preconnected {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    {r : Fin R → ℕ} {c : Fin S → ℕ} (ht : ∑ j, c j = ∑ i, r i) :
    ((tableMoveData R S hR hS).fiberGraph (tableRhs r c)).Preconnected := by
  have : Nonempty (Fin R) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin S) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.2 hR
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
  have : Nonempty (Rect.Table r c) := two_nonempty (r := r) (c := c) rfl ht
  let e := tableFiberEquiv hR hS r c
  have hconn : (graph (Rect.marginMat (Fin R) (Fin S)) (Rect.rectMoves (Fin R) (Fin S))
      (Rect.margins r c)).Preconnected := (Rect.connected (r := r) (c := c)).preconnected
  have hiso : (tableMoveData R S hR hS).fiberGraph (tableRhs r c) ≃g
      graph (Rect.marginMat (Fin R) (Fin S)) (Rect.rectMoves (Fin R) (Fin S))
        (Rect.margins r c) :=
    { toEquiv := e
      map_rel_iff' := by
        intro z w
        classical
        rw [graph_adj, MoveData.fiberGraph_adj]
        simp only [Adj, mem_signed, tableMoveData, mem_image]
        have h1 : vecOfTable ((e w).1 - (e z).1) = w.1 - z.1 := by
          funext a
          change w.1 (cellEquiv R S ((cellEquiv R S).symm a)) -
            z.1 (cellEquiv R S ((cellEquiv R S).symm a)) = w.1 a - z.1 a
          simp
        have h2 : vecOfTable (-((e w).1 - (e z).1)) = z.1 - w.1 := by
          funext a
          change -(w.1 (cellEquiv R S ((cellEquiv R S).symm a)) -
            z.1 (cellEquiv R S ((cellEquiv R S).symm a))) = z.1 a - w.1 a
          simp
        constructor
        · rintro (h | h)
          · exact Or.inl ⟨_, h, h1⟩
          · exact Or.inr ⟨_, h, h2⟩
        · rintro (⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩)
          · left
            have : v = (e w).1 - (e z).1 := vecOfTable_injective R S (hvw.trans h1.symm)
            exact this ▸ hv
          · right
            have : v = -((e w).1 - (e z).1) := vecOfTable_injective R S (hvw.trans h2.symm)
            exact this ▸ hv }
  intro z w
  exact (hiso.connected_iff.2 ⟨hconn⟩).preconnected z w

/-- Construct a `FiberFamily` for a sequence of `R × S` tables with matching row/column totals. -/
def tableFamily {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (scale : ℕ → ℕ) (hscale_pos : ∀ k, 0 < scale k) (htend : Tendsto scale atTop atTop)
    (r : ℕ → Fin R → ℕ) (c : ℕ → Fin S → ℕ)
    (ht : ∀ k, ∑ j, c k j = ∑ i, r k i) : FiberFamily (tableMoveData R S hR hS) where
  scale := scale
  scale_pos := hscale_pos
  tendsto_scale := htend
  rhs k := tableRhs (r k) (c k)
  finite k := tableFiber_finite hR hS (r k) (c k)
  nonempty k := tableFiber_nonempty hR hS (ht k)
  preconnected k := tableFiberGraph_preconnected hR hS (ht k)

/-! ### Row and column permutation actions -/

/-- The coordinate permutation on `Fin (R * S)` induced by row permutation `e` and column
permutation `f`. -/
def permCellEquiv {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) :
    Equiv.Perm (Fin (R * S)) :=
  (cellEquiv R S).symm.trans ((Equiv.prodCongr e f).trans (cellEquiv R S))

@[simp] theorem permCellEquiv_apply {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (i : Fin R) (j : Fin S) :
    permCellEquiv e f (cellEquiv R S (i, j)) = cellEquiv R S (e i, f j) := by
  simp [permCellEquiv]

@[simp] theorem permCellEquiv_symm_apply {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (i : Fin R) (j : Fin S) :
    (permCellEquiv e f).symm (cellEquiv R S (i, j)) = cellEquiv R S (e.symm i, f.symm j) := by
  simp [permCellEquiv]

@[simp] theorem permCellEquiv_symm {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) :
    (permCellEquiv e f).symm = permCellEquiv e.symm f.symm := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp

/-- Action of `(e, f)` on integer vectors `Fin (R * S) → ℤ` by pushing coordinates forward. -/
def permVec {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) : Fin (R * S) → ℤ :=
  fun a => z ((permCellEquiv e f).symm a)

@[simp] theorem permVec_apply {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) (i : Fin R) (j : Fin S) :
    permVec e f z (cellEquiv R S (i, j)) = z (cellEquiv R S (e.symm i, f.symm j)) := by
  simp [permVec]

@[simp] theorem permVec_neg {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) :
    permVec e f (-z) = -permVec e f z := rfl

@[simp] theorem permVec_comp {R S : ℕ} (e₁ e₂ : Equiv.Perm (Fin R)) (f₁ f₂ : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) :
    permVec e₁ f₁ (permVec e₂ f₂ z) = permVec (e₂.trans e₁) (f₂.trans f₁) z := by
  funext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp [permVec]

@[simp] theorem permVec_symm_apply_self {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) :
    permVec e.symm f.symm (permVec e f z) = z := by
  funext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp [permVec]

/-- The orthogonal linear isometry on `E (R * S)` induced by row/column permutations `(e, f)`. -/
def permLI {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) :
    E (R * S) ≃ₗᵢ[ℝ] E (R * S) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (permCellEquiv e f)

@[simp] theorem permLI_apply {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (x : E (R * S)) (a : Fin (R * S)) :
    permLI e f x a = x ((permCellEquiv e f).symm a) := rfl

@[simp] theorem permLI_apply_cell {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (x : E (R * S)) (i : Fin R) (j : Fin S) :
    permLI e f x (cellEquiv R S (i, j)) = x (cellEquiv R S (e.symm i, f.symm j)) := by
  simp [permLI]

@[simp] theorem permLI_toE {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (z : Fin (R * S) → ℤ) :
    permLI e f (toE z) = toE (permVec e f z) := by
  ext a
  simp [permLI, permVec, toE]

@[simp] theorem permLI_symm {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) :
    (permLI e f).symm = permLI e.symm f.symm := by
  ext x a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp [permLI]

@[simp] theorem permLI_trans {R S : ℕ} (e₁ e₂ : Equiv.Perm (Fin R)) (f₁ f₂ : Equiv.Perm (Fin S))
    (x : E (R * S)) :
    permLI e₁ f₁ (permLI e₂ f₂ x) = permLI (e₂.trans e₁) (f₂.trans f₁) x := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp [permLI]

theorem permVec_rectVec {R S : ℕ} (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S))
    (i k : Fin R) (j l : Fin S) :
    permVec e f (rectVec i k j l) = rectVec (e i) (e k) (f j) (f l) := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp only [permVec_apply, rectVec, vecOfTable_apply, Rect.rect, Rect.ind,
    Equiv.symm_apply_eq]

theorem rectVec_swap_rows {R S : ℕ} (i k : Fin R) (j l : Fin S) :
    rectVec k i j l = -rectVec i k j l := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp only [Pi.neg_apply, rectVec, vecOfTable_apply, Rect.rect, Rect.ind]
  ring

theorem rectVec_swap_cols {R S : ℕ} (i k : Fin R) (j l : Fin S) :
    rectVec i k l j = -rectVec i k j l := by
  funext a
  obtain ⟨⟨u, v⟩, rfl⟩ := (cellEquiv R S).surjective a
  simp only [Pi.neg_apply, rectVec, vecOfTable_apply, Rect.rect, Rect.ind]
  ring

/-- Permuting rows and columns sends every listed rectangle move to a listed move up to sign. -/
theorem permVec_mem_moves_or_neg {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) {g : Fin (R * S) → ℤ}
    (hg : g ∈ (tableMoveData R S hR hS).moves) :
    permVec e f g ∈ (tableMoveData R S hR hS).moves ∨
      -permVec e f g ∈ (tableMoveData R S hR hS).moves := by
  obtain ⟨i, k, j, l, hik, hjl, rfl⟩ := (mem_tableMoves_iff hR hS).1 hg
  rw [permVec_rectVec]
  have he : e i ≠ e k := e.injective.ne hik.ne
  have hf : f j ≠ f l := f.injective.ne hjl.ne
  rcases lt_or_gt_of_ne he with he' | he' <;> rcases lt_or_gt_of_ne hf with hf' | hf'
  · left
    exact (mem_tableMoves_iff hR hS).2 ⟨e i, e k, f j, f l, he', hf', rfl⟩
  · right
    rw [← rectVec_swap_cols]
    exact (mem_tableMoves_iff hR hS).2 ⟨e i, e k, f l, f j, he', hf', rfl⟩
  · right
    rw [← rectVec_swap_rows]
    exact (mem_tableMoves_iff hR hS).2 ⟨e k, e i, f j, f l, he', hf', rfl⟩
  · left
    rw [← neg_neg (rectVec (e i) (e k) (f j) (f l)), ← rectVec_swap_rows, ← rectVec_swap_cols]
    exact (mem_tableMoves_iff hR hS).2 ⟨e k, e i, f l, f j, he', hf', rfl⟩

/-- The canonical representative in `(tableMoveData R S hR hS).moves` of `permVec e f g`. -/
def permMove {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) (g : Fin (R * S) → ℤ) : Fin (R * S) → ℤ :=
  open Classical in
  if permVec e f g ∈ (tableMoveData R S hR hS).moves then permVec e f g else -permVec e f g

theorem permMove_mem {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) {g : Fin (R * S) → ℤ}
    (hg : g ∈ (tableMoveData R S hR hS).moves) :
    permMove hR hS e f g ∈ (tableMoveData R S hR hS).moves := by
  classical
  unfold permMove
  split_ifs with h
  · exact h
  · exact (permVec_mem_moves_or_neg hR hS e f hg).resolve_left h

theorem permMove_symm_self {R S : ℕ} (hR : 2 ≤ R) (hS : 2 ≤ S)
    (e : Equiv.Perm (Fin R)) (f : Equiv.Perm (Fin S)) {g : Fin (R * S) → ℤ}
    (hg : g ∈ (tableMoveData R S hR hS).moves) :
    permMove hR hS e.symm f.symm (permMove hR hS e f g) = g := by
  classical
  have h1 : permMove hR hS e f g = permVec e f g ∨ permMove hR hS e f g = -permVec e f g := by
    unfold permMove; split_ifs <;> simp
  rcases h1 with h | h
  · rw [h]
    unfold permMove
    rw [permVec_symm_apply_self, ite_eq_left hg]
  · rw [h]
    unfold permMove
    rw [permVec_neg, permVec_symm_apply_self, ite_eq_right ((tableMoveData R S hR hS).neg_notMem g hg),
      neg_neg]

end ReflectedFiber.ThinMargins
