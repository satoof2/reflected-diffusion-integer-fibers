import ReflectedFiber.Applications.SquareMesh.Base
import ReflectedFiber.Applications.SquareMesh.Balls
import ReflectedFiber.Applications.SquareMesh.Metric
import ReflectedFiber.Applications.SquareMesh.Harnack
import ReflectedFiber.Applications.SquareMesh.Holder
import ReflectedFiber.Applications.SquareMesh.Family
import ReflectedFiber.Applications.SquareMesh.Limit
import ReflectedFiber.Applications.SquareMesh.Regularity
import ReflectedFiber.Applications.SquareMesh.Continuous

/-!
# Square tables: paths, volume and compactness of the kernels

Chapters 71–73 (meshes.tex) for the tables `Point k n` with side length `k ≥ 2` and margin `n`.

* `Base`: paths, segments, cycles, doubling, ball Poincaré inequalities, Gaussian bounds, covering.
* `Balls`: `card_order`, `balls`: two-sided bounds `(min r n)^((k-1)^2)` for all `r ≥ 1`.
* `Metric`: `metric`, `diameter`: comparison with the Frobenius distance.
* `Limit`: `weak`: weak convergence of the equally weighted averages to `bodyUniform k 1`.
* `Harnack`, `Regularity`: `parabolicHarnack`, `tail`, `spatial`, `temporal`, `regular`.
* `Continuous`: `kernel`, `kernel_seq`, `kernel_unique`: uniform convergence to a continuous kernel.

Every constant is chosen after `k` and before `n`. No statement here is uniform in `k`, so none of
them may be used when the dimension grows with `n`.
-/
