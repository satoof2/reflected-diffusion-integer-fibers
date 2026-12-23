import ReflectedFiber.Applications.TriangleFold.Base
import ReflectedFiber.Applications.TriangleFold.Sobolev
import ReflectedFiber.Applications.TriangleFold.Law
import ReflectedFiber.Applications.TriangleFold.Table

/-!
# Folding the equilateral triangle

`paper/tables.tex`, Chapter "Which bounds improve for two-row tables?", and `paper/special.tex`,
Chapter "Folding the equilateral triangle".

* `Base`: the first row of the tables, the clock, the reflections, the period lattice, the dual
  lattice and the torus series.
* `Geometry`, `Torus`, `Fold`: the triangle, the hexagon as a fundamental domain, the folding map and
  `measurePreserving_fold`.
* `Divergence`, `Modes`, `Eigen`, `Series`, `Fourier`: integration by parts without boundary terms,
  Neumann eigenfunctions, convergence and Fourier inversion.
* `Sobolev`: folding is an isometry of `H¹` onto the invariant functions of the torus.
* `Heat`: the reflected heat kernel is the folded torus kernel; a vertex is a worst start.
* `Law`: equality of the TV distances of the two laws as probability measures.
* `Table`: the scaling limit of the tables, with generator `(9/4) Δ` on the scale `N²`.

`Heat` can be imported from files that use the module system; this file and `Table` cannot.
-/
