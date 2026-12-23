import ReflectedFiber.Applications.SquareProfile.Kernel
import ReflectedFiber.Applications.SquareProfile.Energy
import ReflectedFiber.Applications.SquareProfile.Profile
import ReflectedFiber.Applications.SquareProfile.SegmentWalk
import ReflectedFiber.Applications.SquareProfile.SegmentVolume
import ReflectedFiber.Applications.SquareProfile.Segment

/-!
# Square tables: the boundary condition and the profile at all times

For fixed `k ≥ 2` and margin `n → ∞`, with `d = (k-1)^2` (`paper/square.tex` 214–309 and
`paper/evolution.tex`).

* `Kernel`: `effective`, the matrix of Theorem A is `d⁻¹ • id`; `kernel_identified`, the densities
  converge to the Neumann kernel of `Δ` at time `t/d`; `weak_neumann`, the weak equation.
* `Energy`: `discrete_energy`, `frame` (`lem:energy`).
* `Profile`: `profile`, `threshold` (`th:profile`) for all starting tables, and all `t ≥ 0`.
* `SegmentWalk`, `SegmentVolume`, `Segment`: `prop:segment` for `k = 2`.

The proof is not the one printed in chapter 74. The limit of the discrete energies and the boundary
condition come from Theorems A and B, the uniformity from UniformTV and UniformThreshold. The
measures `D_g^n u_n dμ_n dt`, the summation by parts in time and the test function
`∫_t^T w` of chapter 74 are not formalized. No constant here is uniform in `k`.
-/
