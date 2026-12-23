import ReflectedFiber.Applications.UniversalMoves

/-! Types, axioms and applications of `ReflectedFiber.Applications.UniversalMoves`. -/

namespace ReflectedFiber.UniversalMoves.Test

open WidthObstructions (universalMoves universalMoves_preconnected)

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

/-- The state space of FiberMix is the fiber of `Core`. -/
example (D : MoveData m n) (b : Fin m → ℤ) : FiberMix.State D.A b = D.fiber b := rfl

/-- The upstream statement, applied to two points of a `Core` fiber. -/
example (D : MoveData m n) (b : Fin m → ℤ) (x y : D.fiber b) :
    (FiberMix.graverGraph D.A b).Reachable x y := FiberMix.universalReach D.A b x y

/-- A finite nonempty fiber is a `SingleFiber` for the universal list. Connectivity is not a
hypothesis. -/
def single (h : ∃ w, w ≠ 0 ∧ A.mulVec w = 0) (b : Fin m → ℤ)
    (hf : ((universalMoves A h).fiber b).Finite) (hne : ((universalMoves A h).fiber b).Nonempty) :
    SingleFiber (universalMoves A h) :=
  ⟨b, hf, hne, universalMoves_preconnected A h b⟩

/-- The list of `A = (1 1)` is nonempty and connects each segment `x + y = N`. -/
example : ∃ D : MoveData 1 2, D.A = !![1, 1] ∧ ∀ b, (D.fiberGraph b).Preconnected :=
  exists_moveData ⟨![1, -1], fun h => by simpa using congrFun h 0, by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]⟩

/-- For the identity matrix there is no `MoveData`; the list of `exists_universal_list` is empty. -/
example : ¬ ∃ D : MoveData 2 2, D.A = 1 ∧ ∀ b, (D.fiberGraph b).Preconnected := by
  rw [exists_moveData_iff]
  rintro ⟨w, h0, hw⟩
  exact h0 (by simpa using hw)

/-- Without equations the fiber is the infinite orthant; it is still connected. -/
example : ∃ D : MoveData 0 1, ∀ b, (D.fiberGraph b).Preconnected :=
  have ⟨D, _, h⟩ := exists_moveData (A := (0 : Matrix (Fin 0) (Fin 1) ℤ))
    ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  ⟨D, h⟩

end ReflectedFiber.UniversalMoves.Test

open ReflectedFiber ReflectedFiber.UniversalMoves

#check @exists_graver_list
#check @conformal_prefix
#check @prefix_mem
#check @exists_universal_list
#check @exists_moveData
#check @exists_moveData_iff
#check @subsingleton_fiber
#check @smallest_pair
#check @WidthObstructions.universalMoves_preconnected
#check @FiberMix.universalReach
#check @FiberMix.conformal

#print axioms exists_graver_list
#print axioms conformal_prefix
#print axioms prefix_mem
#print axioms exists_universal_list
#print axioms exists_moveData
#print axioms exists_moveData_iff
#print axioms subsingleton_fiber
#print axioms smallest_pair
#print axioms WidthObstructions.universalMoves_preconnected
#print axioms FiberMix.universalReach
#print axioms FiberMix.conformal
#print axioms ReflectedFiber.UniversalMoves.Test.single
