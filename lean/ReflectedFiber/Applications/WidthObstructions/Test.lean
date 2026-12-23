import ReflectedFiber.Applications.WidthObstructions
import Mathlib.Tactic.FinCases

/-! # Tests for `ReflectedFiber.Applications.WidthObstructions` -/

noncomputable section

namespace ReflectedFiber.WidthObstructions.Test

open Module

/-- The first example for `a = 2` in the given coordinates. -/
example : ¬ (chartGraph ((Pi.basisFun ℤ (Fin 3)).map Submodule.topEquiv.symm)
    (simplex 2)).Preconnected := simplex_chart le_rfl _

/-- The second example for `a = 2`, `N = 5`. -/
example : (single (a := 2) (by omega) 5).card = 24 ∧ (single (a := 2) (by omega) 5).width = 5 ∧
    (single (a := 2) (by omega) 5).affDim = 4 :=
  ⟨card_single _ _, width_single _ _, affDim_single _ (by omega)⟩

/-- A basis of the kernel exists, so the statements about all bases are not vacuous. -/
def kerBasis (a : ℕ) : Basis (Fin 4) ℤ (ker (matrix a)) := Basis.ofEquivFun (kerEquiv a)

example (N : ℕ) : ¬ (chartGraph (kerBasis 3) (fiber 3 (N + 1))).Preconnected :=
  chart (by omega) (by omega) _

/-- The coordinates `(u - w, v - w, w)`. -/
def shear : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun p := ![p 0 - p 2, p 1 - p 2, p 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun p := ![p 0 + p 2, p 1 + p 2, p 2]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp

/-- The hypothesis `2 ≤ a` is needed: for `a = 1` suitable coordinates connect the vertices. -/
theorem connected_of_one : (chartGraph ((Basis.ofEquivFun shear).map Submodule.topEquiv.symm)
    (simplex 1)).Preconnected := by
  let G := chartGraph ((Basis.ofEquivFun shear).map Submodule.topEquiv.symm) (simplex 1)
  have h (x : simplex 1) : G.Reachable ⟨vert 1 0, vert_mem 1 0⟩ x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨i, rfl⟩ := (simplex_eq le_rfl).subset hx
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ⟨i, Or.inl ?_⟩
      ext j
      fin_cases i <;> fin_cases j <;> simp [vert, shear]
  exact fun x y => (h x).symm.trans (h y)

end ReflectedFiber.WidthObstructions.Test
