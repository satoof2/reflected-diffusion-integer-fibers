module

public import ReflectedFiber.Applications.FiniteCells.Rational
public import ReflectedFiber.Applications.FiniteCells.Tables
public import ReflectedFiber.Applications.FiniteCells.UnitCount

/-!
# Exact minimization over finite cells

Appendix C of `paper/computation.tex`, with the program `paper/check_cells.py`.

* `FiniteCells.LeastSquares`: normal equations without a rank condition, deletion of dependent
  columns, rational data, polarization.
* `FiniteCells.Graph`: the anchored equations. `isUnit_reduced_iff`: the anchored matrix is
  invertible exactly for a connected label graph.
* `FiniteCells.Effective`: the two conservation laws characterize the minimum in Theorem A
  (`isLeast_cellValues_iff`). The label graph of Theorem A is connected.
* `FiniteCells.Rational`: for rational data the minimum in Theorem A is attained at rational points.
* `FiniteCells.Solver`: the program for a list of edges, its soundness, and the strip formula.
* `FiniteCells.UnitMargins`, `FiniteCells.UnitCount`: the enumeration for unit margins and its size.
* `FiniteCells.Certificate`, `FiniteCells.Tables`: certificates for the minimum in Theorem A.

## Conditions of applicability

1. The optimality conditions and the existence of a minimum hold for all finite data. The minimizing
   parameters need not be unique; the corrected increments are (`residual_unique`, `res_unique`).
2. Elimination on the anchored matrix requires a connected label graph, and nothing else. For the
   families of Chapter 4 this is a theorem (`isUnit_reduced_cellEdges`), not a hypothesis.
3. When the covector varies in the directions orthogonal to `V`, the normal matrix can be singular
   also for a connected graph. Dependent columns must then be deleted
   (`exists_reduced_solution`), or a solution verified by the conservation laws.
4. Rational output requires a rational covector in a lattice basis of `V`.

`cell_formula` combines these facts for the families of Chapter 4.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells

/-- **The finite algorithm computes the matrix of Theorem A**, under the hypotheses of Chapter 4
only. A pair `(λ, f)` with `Π_V λ = v` gives the value `⟪C v, v⟫` as soon as its current satisfies
the two conservation laws. -/
theorem cell_formula {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) {v : S.V} {l : E n}
    {f : (Λ.H → ℤ) → ℝ} (hl : S.V.orthogonalProjectionOnto l = v)
    (h1 : ∀ φ, gradPair D Λ.H Λ.Y l f φ = 0) (h2 : drift D Λ.H Λ.Y l f ∈ S.V) :
    ⟪C v, v⟫ = D.prob / #Λ.Y * D.cellCost Λ.H Λ.Y l f :=
  (hC.formula v).unique (hl ▸ (isLeast_cellValues_iff Λ.Y_nonempty S.V).2 ⟨h1, h2⟩)

end ReflectedFiber.FiniteCells
