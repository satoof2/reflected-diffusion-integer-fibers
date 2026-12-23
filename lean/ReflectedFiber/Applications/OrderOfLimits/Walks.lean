import ReflectedFiber.Applications.DiagonalLimit
import ReflectedFiber.Applications.SquareMesh.Family

/-!
# One walk for both limits

The bounds along `n = k` and the limits at fixed `k` were
proved for two presentations of the unit rectangle walk. They are the same `MoveData`
(`rectangles_eq`), and the distances and times of a walk depend only on the move data and the
margins (`tv_congr`, `worstTV_congr`, `mixTime_congr`, `mixTimeFrom_congr`).
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Finset Filter Topology
open ThinMargins (tableMoveData tableRhs tableFamily)

/-! ### The walk depends only on the moves and the margins -/

section Congr

variable {m n : ℕ}

private def fiberTV (D : MoveData m n) (b : Fin m → ℤ) (hf : (D.fiber b).Finite) (j : ℕ)
    (z : D.fiber b) : ℝ :=
  have : Finite (D.fiber b) := hf.to_subtype
  let _ : Fintype (D.fiber b) := Fintype.ofFinite _
  1 / 2 * ∑ w, |(D.P b ^ j) z w - (Fintype.card (D.fiber b) : ℝ)⁻¹|

private theorem tv_eq_fiberTV {D : MoveData m n} (F : FiberFamily D) (i j : ℕ) (z : F.State i) :
    F.tv i j z = fiberTV D (F.rhs i) (F.finite i) j z := rfl

private theorem fiberTV_congr {D D' : MoveData m n} (h : D = D') {b b' : Fin m → ℤ} (hb : b = b')
    (hf : (D.fiber b).Finite) (hf' : (D'.fiber b').Finite) (j : ℕ) {z : D.fiber b}
    {z' : D'.fiber b'} (hz : z.1 = z'.1) : fiberTV D b hf j z = fiberTV D' b' hf' j z' := by
  subst h hb
  rw [Subtype.ext hz]

variable {D D' : MoveData m n} (h : D = D') {F : FiberFamily D} {F' : FiberFamily D'} {i i' : ℕ}
  (hb : F.rhs i = F'.rhs i')
include h hb

theorem tv_congr (j : ℕ) {z : F.State i} {z' : F'.State i'} (hz : z.1 = z'.1) :
    F.tv i j z = F'.tv i' j z' := by
  rw [tv_eq_fiberTV, tv_eq_fiberTV]
  exact fiberTV_congr h hb _ _ j hz

theorem worstTV_congr (j : ℕ) : F.worstTV i j = F'.worstTV i' j := by
  have e : ∀ x, x ∈ D.fiber (F.rhs i) ↔ x ∈ D'.fiber (F'.rhs i') := fun x => by rw [hb, h]
  exact (Equiv.subtypeEquivRight e).iSup_congr fun z => (tv_congr h hb j rfl).symm

theorem mixTime_congr (ε : ℝ) : F.mixTime i ε = F'.mixTime i' ε := by
  simp only [FiberFamily.mixTime, worstTV_congr h hb]

theorem mixTimeFrom_congr {z : F.State i} {z' : F'.State i'} (hz : z.1 = z'.1) (ε : ℝ) :
    F.mixTimeFrom i z ε = F'.mixTimeFrom i' z' ε := by
  simp only [FiberFamily.mixTimeFrom, tv_congr h hb _ hz]

end Congr

section Rectangles

variable {R S : ℕ}

theorem margins_eq (r : Fin R → ℕ) (c : Fin S → ℕ) : DiagonalBound.margins r c = tableRhs r c := by
  funext s
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  cases s <;> simp [DiagonalBound.margins, tableRhs, FiberMix.Rect.margins, ThinMargins.marginEquiv]

/-- The two presentations of the unit rectangle walk have the same matrix and the same moves. -/
theorem rectangles_eq (hR : 2 ≤ R) (hS : 2 ≤ S) :
    DiagonalBound.rectangles R S hR hS = tableMoveData R S hR hS := by
  have hA : (DiagonalBound.rectangles R S hR hS).A = (tableMoveData R S hR hS).A := by
    funext s t
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    obtain ⟨t, rfl⟩ := finProdFinEquiv.surjective t
    change _ = ThinMargins.tableMatrix R S _ _
    simp only [DiagonalBound.rectangles, ThinMargins.tableMatrix, ThinMargins.marginEquiv,
      ThinMargins.cellEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases s <;> rfl
  have hr (i k : Fin R) (j l : Fin S) :
      DiagonalBound.rect i k j l = ThinMargins.rectVec i k j l := by
    funext t
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective t
    simp [DiagonalBound.rect, DiagonalBound.ofEntries, DiagonalBound.diff, ThinMargins.rectVec,
      ThinMargins.vecOfTable, ThinMargins.cellEquiv, FiberMix.Rect.rect, FiberMix.Rect.ind]
  have hm : (DiagonalBound.rectangles R S hR hS).moves = (tableMoveData R S hR hS).moves := by
    ext g
    rw [DiagonalBound.mem_moves, ThinMargins.mem_tableMoves_iff]
    simp only [hr, eq_comm (a := g)]
  generalize DiagonalBound.rectangles R S hR hS = D at hA hm
  generalize tableMoveData R S hR hS = D' at hA hm
  cases D; cases D'
  cases hA; cases hm; rfl

end Rectangles

end ReflectedFiber.OrderOfLimits
