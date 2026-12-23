module

public import ReflectedFiber.Operators.Semigroup

/-!
# From the resolvents to the semigroups in the discrete clock

For the effective matrix `C` of Theorem A, without further hypotheses:

* `resolventLimit`: `Contract.ResolventLimit S C`.
* `semigroupLimit`: `Contract.SemigroupLimit S q` for every heat kernel `q` of `C`.
* `semigroup_uniform`: the same convergence uniformly on compact intervals of positive times, with
  the limit evaluated at the projected states.
* `semigroup_moving`: strong convergence along times `t k → t > 0`.
* `semigroup_pairing`: convergence of the pairings with continuous functions.

`spectral_limit` is the continuous functional calculus behind these results. Its hypothesis
`Contract.ResolventLimit S C` is supplied by `resolventLimit`.

* `Basic`: resolvent bounds, polynomials and approximation in the strong topology.
* `Clock`: the scalar comparison of `(1 - x / L²) ^ ⌊t L²⌋` with `exp (-t x)`.
* `Discrete`, `Continuum`: the two spectral representations.
* `Resolvent`, `Semigroup`: the limits.

These are statements in `L²(ν)`. They do not give convergence from a single starting state.
-/
