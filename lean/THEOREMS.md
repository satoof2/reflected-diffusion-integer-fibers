# From the paper to the Lean theorems

This table matches the paper with the Lean declarations in this directory. The first part covers Chapter 4 (Theorems A and B) and Chapter 6 (Theorem C and the consequences). The second part, [Applications](#applications-chapters-7-to-76), covers Chapters 7 to 76 and Appendices A to D.

**Theorems A, B and C are proved.** They are combined in `ReflectedFiber.Main.mainTheorem`, which takes no hypotheses beyond the data of Chapter 4. The other conclusions of Chapter 6 are separate theorems and are not part of `mainTheorem`. They are proved, including the covariance $2C$ and the reflection direction $Cn$, except for the remarks listed under [Differences and gaps](#differences-and-gaps). The applications are separate theorems as well; `ReflectedFiber.Main` and `ReflectedFiber.Consequences` do not import them.

Status checked on 23 December 2026. The files were uncommitted at that time. See [How this table was checked](#how-this-table-was-checked).

## Reading the status

| Status | Meaning |
|---|---|
| **Main** | Proved and part of `mainTheorem`. |
| **Proved** | Proved as a separate theorem. Its only hypotheses are those stated in its section of this table. |
| **Existing** | No new theorem was needed. The row names a declaration made for another passage that gives the statement. |
| **Other proof** | The conclusion is proved by another route. The intermediate statements of the paper named in the row are not formalized. |
| **In progress** | The work on this passage was open at the time of the check. The row says what was and was not confirmed. |
| **Not formalized** | No Lean statement was found. |

Two kinds of declarations look like results but do not settle a claim of the paper.

- **Statements.** A `def … : Prop` only says what is to be proved. This covers everything in the namespace `ReflectedFiber.Contract`, and also `ReflectedFiber.TheoremA`, `ReflectedFiber.TheoremB`, `ReflectedFiber.TheoremC` and `ReflectedFiber.MainTheorem`. The proofs of the last four are in `ReflectedFiber.Main`.
- **Conditional theorems.** Some theorems take an earlier limit theorem as a hypothesis. They are listed under [Conditional theorems](#conditional-theorems).

## The data of Chapter 4

"The data of Chapter 4" means the four objects `D`, `F`, `S` and `Λ` below. They are defined in [Core.lean](ReflectedFiber/Core.lean) and [Contracts.lean](ReflectedFiber/Contracts.lean).

| Paper | Lean | Content |
|---|---|---|
| Matrix $A$ and moves $\mathcal B$, [line 69](../paper/opening.tex#L69) | `D : ReflectedFiber.MoveData m n` | Integer matrix; finite nonempty set of nonzero integer kernel vectors, one per sign pair |
| Fibers $F_L$, [line 69](../paper/opening.tex#L69) | `F : ReflectedFiber.FiberFamily D` | $L$ is `F.scale k`, a sequence of positive integers tending to infinity. Every fiber is finite, nonempty and connected. |
| Limit body $K$, [line 71](../paper/opening.tex#L71) | `S : ReflectedFiber.ScalingLimit F` | Base points $z_L^0$ and a compact $K$ with at least two points, with Hausdorff convergence. $V$ is `S.V`, $K\subset V$ is `S.body` and $X_L$ is `S.pos`. |
| Subsequence, $H$ and $Y$, [line 74](../paper/opening.tex#L74) | `Λ : ReflectedFiber.BoundedLabels F` | Every coordinate maximum is bounded or tends to infinity, and the projection to $H$ is a fixed set $Y$ up to translation |

The limit objects are described by predicates. A theorem about them holds for every object that satisfies the predicate.

| Paper | Lean | Existence proved in |
|---|---|---|
| Effective matrix $C$ | `ReflectedFiber.IsEffective S Λ C` | Theorem A |
| Heat kernel $q_t$ with conormal reflection | `ReflectedFiber.Body.IsHeatKernel S.body C q` | Theorem B |
| Eigenvalues and eigenfunctions of $-\operatorname{div}_V(C\nabla_V)$ | `ReflectedFiber.Body.IsSpectrum S.body C β u` | Theorem C |
| Law of reflected diffusion on $[0,T]$ | `ReflectedFiber.Body.IsReflectedLaw` | Theorem C |

The first positive eigenvalue, called $\beta$ in the paper, is `β 1` in Lean.

## Theorems A, B and C

Import [`ReflectedFiber.Main`](ReflectedFiber/Main.lean) for every theorem in this section.

```lean
import ReflectedFiber.Main
#check @ReflectedFiber.Main.mainTheorem   -- ReflectedFiber.MainTheorem
```

| Paper | Theorem | Statement | Hypotheses | Status |
|---|---|---|---|---|
| A, B and C together | `ReflectedFiber.Main.mainTheorem` | `ReflectedFiber.MainTheorem` | None. The statement quantifies over `D`, `F`, `S` and `Λ`. | **Main** |
| "Every sequence admits such a subsequence", [Ch. 4, line 74](../paper/opening.tex#L74) | `ReflectedFiber.Cell.subsequenceExists` | `ReflectedFiber.SubsequenceExists` | `F` | **Main** |
| Theorem A, [Ch. 4, lines 73–83](../paper/opening.tex#L73-L83) | `ReflectedFiber.Main.theoremA` | `ReflectedFiber.TheoremA` | `S`, `Λ` | **Main** |
| Theorem B, [Ch. 4, lines 85–95](../paper/opening.tex#L85-L95) | `ReflectedFiber.Main.theoremB` | `ReflectedFiber.TheoremB` | `S`, `Λ` | **Main** |
| Theorem C, [Ch. 6, lines 12–15](../paper/consequences.tex#L12-L15) | `ReflectedFiber.Main.theoremC` | `ReflectedFiber.TheoremC` | `S`, `Λ` | **Main** |
| $K$ is a convex polytope with nonempty interior in $V$, [Ch. 4, line 71](../paper/opening.tex#L71) | `ReflectedFiber.Columns.polytope` in [ColumnsContract.lean](ReflectedFiber/ColumnsContract.lean) | `ReflectedFiber.Contract.Polytope` | `S` | **Proved**; needs `import ReflectedFiber.ColumnsContract` |

What the statements contain:

- **Theorem A.** There is a positive definite $C$ whose quadratic form is the minimum in the boxed formula, and the minimum is attained. The matrices of the walk at finite width converge to $C$, which is more than the paper displays.
- **Theorem B.** A heat kernel exists. For every heat kernel, the density converges uniformly for $t\ge b$ and over all pairs of states (`ReflectedFiber.KernelLimit`). The ratio of the mixing times tends to one uniformly for $0<\varepsilon\le\varepsilon_0$ (`ReflectedFiber.PrecisionLimit`).
- **Theorem C.** Path laws converge weakly from every sequence of starts with $X_Lz_L\to x$, vertices included (`ReflectedFiber.PathLimit`). Every fixed eigenvalue converges, and the projection kernels of whole clusters converge uniformly (`ReflectedFiber.SpectralLimit`).

### From `Main` to the proofs

[Main.lean](ReflectedFiber/Main.lean) only combines the results below. `ReflectedFiber.Main.inputs` supplies the kernel and spectral limits for the matrix of Theorem A.

| Part | Theorem used by `Main` | File | Main ingredients |
|---|---|---|---|
| Subsequence | `ReflectedFiber.Cell.subsequenceExists` | [Cell.lean](ReflectedFiber/Cell.lean) | [Columns.lean](ReflectedFiber/Columns.lean) |
| A | `ReflectedFiber.Cell.theoremA` | [Cell.lean](ReflectedFiber/Cell.lean) | [Cell/Labels.lean](ReflectedFiber/Cell/Labels.lean), [Cell/Abstract.lean](ReflectedFiber/Cell/Abstract.lean), [Columns.lean](ReflectedFiber/Columns.lean) |
| B, existence of the heat kernel | `ReflectedFiber.NeumannKernel.exists_heatKernel_of_smoothDense` | [NeumannKernel.lean](ReflectedFiber/NeumannKernel.lean) | `ReflectedFiber.Neumann.smoothDense` in [NeumannSobolev/Density.lean](ReflectedFiber/NeumannSobolev/Density.lean) |
| B, kernel limit | `ReflectedFiber.Kernel.kernelLimit` | [Kernel.lean](ReflectedFiber/Kernel.lean) | See the chain below |
| B, mixing times | `ReflectedFiber.Precision.precisionLimit` | [Precision.lean](ReflectedFiber/Precision.lean) | `ReflectedFiber.Profile.fixedPrecision` in [Profile.lean](ReflectedFiber/Profile.lean) |
| C, paths | `ReflectedFiber.Paths.pathLimit` | [Paths.lean](ReflectedFiber/Paths.lean) | `ReflectedFiber.Gaussian.momentBounds_holds` in [GaussianHeat.lean](ReflectedFiber/GaussianHeat.lean) |
| C, existence of the spectrum | `ReflectedFiber.Neumann.exists_isSpectrum_of_compact_of_rep` | [NeumannSpectral.lean](ReflectedFiber/NeumannSpectral.lean) | [NeumannSpectral/Abstract.lean](ReflectedFiber/NeumannSpectral/Abstract.lean) |
| C, every rank exists for large $L$ | `ReflectedFiber.Spectrum.eventual_dimension` | [Spectrum.lean](ReflectedFiber/Spectrum.lean) | |
| C, eigenvalues and projections | `ReflectedFiber.Spectrum.spectral` | [Spectrum/Cluster/Effective.lean](ReflectedFiber/Spectrum/Cluster/Effective.lean) | `ReflectedFiber.Spectrum.tendsto_eigenvalue` in [Spectrum/Eigenvalues.lean](ReflectedFiber/Spectrum/Eigenvalues.lean) |

The kernel limit rests on this chain. Each theorem uses the one after it.

1. `ReflectedFiber.Kernel.kernelLimit`: densities, in [Kernel.lean](ReflectedFiber/Kernel.lean)
2. `ReflectedFiber.Operators.semigroupLimit`: semigroups in the discrete clock, in [Operators/Semigroup.lean](ReflectedFiber/Operators/Semigroup.lean)
3. `ReflectedFiber.Operators.resolventLimit`: resolvents, in [Operators/Resolvent.lean](ReflectedFiber/Operators/Resolvent.lean)
4. `ReflectedFiber.Energy.energyLower` and `ReflectedFiber.Energy.energyUpper`: energies, in [Energy.lean](ReflectedFiber/Energy.lean)

It also uses the two-sided Gaussian bounds `ReflectedFiber.Gaussian.gaussianBounds` in [GaussianHeat.lean](ReflectedFiber/GaussianHeat.lean). That file is where the external [FiberMix](https://github.com/satoof2/sharp-mixing-integer-fibers) proofs enter.

## Consequences in Chapter 6

None of these theorems is part of `mainTheorem`. Unless a row says otherwise, they hold for all `S` and `Λ`, for every `C` with `ReflectedFiber.IsEffective S Λ C`, and for every heat kernel or spectrum of that `C`. Theorems A, B and C provide such objects.

### Effective matrix formulas

Import [`ReflectedFiber.Consequences.Formulas`](ReflectedFiber/Consequences/Formulas.lean).

| Paper | Theorem | Additional hypotheses | Status |
|---|---|---|---|
| $C=p\sum gg^\top$ on $V$, [lines 3–6](../paper/consequences.tex#L3-L6) | `ReflectedFiber.Consequences.nondegenerateFormula` | $V=\ker A$ | **Proved** |
| A strictly positive feasible point gives $V=\ker A$, [line 3](../paper/consequences.tex#L3) | `ReflectedFiber.Consequences.mem_V_iff_of_positive`, `ReflectedFiber.Consequences.nondegenerateFormula_of_positive` | `ReflectedFiber.Consequences.PositivePoint F`: for some $\delta>0$ and infinitely many $L$, $Ax=b_L/L$ has a real solution with all coordinates at least $\delta$ | **Proved** |
| Coordinate face, [line 7](../paper/consequences.tex#L7) | `ReflectedFiber.Consequences.faceFormula` | Coordinates in $J_0$ vanish on every fiber, all others have diverging maximum, and $V$ is the face space | **Proved** |
| $H=J_0$, $Y$ is one point, moves with $g_{J_0}=0$ lie in $V$, [line 7](../paper/consequences.tex#L7) | `ReflectedFiber.Consequences.face_H_eq`, `ReflectedFiber.Consequences.face_Y_eq`, `ReflectedFiber.Consequences.face_move_mem_V` | The parts of the face hypotheses that each needs | **Proved** |

### Covariance and reflection

| Paper | Lean | Status |
|---|---|---|
| Covariance $2C$ per unit time, [line 7](../paper/consequences.tex#L7) | `ReflectedFiber.Consequences.law_covariance`: for an interior start, the covariance of the reflected law at time $t$, divided by $t$, tends to $2C$ as $t\downarrow0$ | **Proved** |
| Reflection in direction $Cn$, [line 7](../paper/consequences.tex#L7) | `ReflectedFiber.Consequences.law_direction`: from a point of a smooth face the direction of the mean displacement tends to that of $Cn$ | **Proved** |
| Both for the heat kernel | `ReflectedFiber.Consequences.process` | **Proved** |
| Conormal condition | `ReflectedFiber.Consequences.weak_conormal`: a weak solution that is smooth up to the boundary satisfies $\partial_{Cn}u=0$ at smooth faces | **Proved** |
| At intersections of faces the weak formulation specifies the process, [line 7](../paper/consequences.tex#L7) | The definition `ReflectedFiber.Body.IsHeatKernel`, whose test functions have arbitrary boundary values | Definition, not a theorem |

Import [`ReflectedFiber.Consequences.Reflection`](ReflectedFiber/Consequences/Reflection.lean). The reflection direction is the limiting direction of the mean displacement. A decomposition of the process with a boundary local time is not asserted.

### Collapse to a point

Import [`ReflectedFiber.Consequences.Collapse`](ReflectedFiber/Consequences/Collapse.lean). No `S` or `Λ` is assumed here, because $K=\lbrace 0\rbrace$ is excluded by `ReflectedFiber.ScalingLimit`. `ReflectedFiber.Collapse.Collapses F base` says that $(F_L-z_L^0)/L$ tends to $\lbrace 0\rbrace$.

| Paper, [line 10](../paper/consequences.tex#L10) | Theorem | Hypotheses | Status |
|---|---|---|---|
| Largest coordinate range is $o(L)$ | `ReflectedFiber.Collapse.Collapses.tendsto_width` | `Collapses F base` | **Proved** |
| $T_L(\varepsilon)=o(L^2)$ at every fixed $\varepsilon>0$ | `ReflectedFiber.Collapse.pointCollapse` | `F`; the collapse is a premise inside `ReflectedFiber.Contract.PointCollapse` | **Proved** |
| Zero mixing time on singleton fibers | `ReflectedFiber.Collapse.mixTime_eq_zero_of_subsingleton` | The fiber has at most one state | **Proved** |
| Every projected path is constant | `ReflectedFiber.Collapse.projected_path_eq`, `ReflectedFiber.Collapse.projLaw_eq_dirac` | $K=\lbrace 0\rbrace$ is built into the projection | **Proved** |
| No relative threshold formula | `ReflectedFiber.Collapse.not_tendsto_ratio` | `Collapses F base` | **Proved** |
| $T_L(e^{-L})=\Theta(L^2)$ on the interval of width $\lfloor\sqrt L\rfloor$ | `ReflectedFiber.Collapse.mixTime_sqrtFamily_isTheta`, `ReflectedFiber.Collapse.varying_accuracy` | None; a specific family | **Proved** |

The bound on $T_L$ is proved by a minorization (`ReflectedFiber.Collapse.exists_mixTime_le`) and not by iterating the quarter-time bound as in the paper.

### Relaxation time and vanishing accuracy

Import [`ReflectedFiber.Consequences.Asymptotics`](ReflectedFiber/Consequences/Asymptotics.lean).

| Paper | Theorem | Additional hypotheses | Status |
|---|---|---|---|
| $\beta$ is the first positive limiting eigenvalue, [line 18](../paper/consequences.tex#L18) | `ReflectedFiber.Consequences.first_positive` | None | **Proved** |
| $t_{\rm rel}\sim L^2/\beta$, [lines 18–22](../paper/consequences.tex#L18-L22) | `ReflectedFiber.Consequences.relaxationLimit` | None | **Proved** |
| $T_L(\varepsilon_L)\sim(L^2/\beta)\log(1/\varepsilon_L)$, [lines 18–22](../paper/consequences.tex#L18-L22) | `ReflectedFiber.Consequences.vanishingPrecision` | $\varepsilon_L>0$ and $\varepsilon_L\to0$; no monotonicity or rate | **Proved** |

`ReflectedFiber.Consequences.exists_asymptotics` states both limits together with the existence of `C` and the spectrum, from `S` and `Λ` alone.

### No worst-case cutoff

Import [`ReflectedFiber.Consequences.NoCutoff`](ReflectedFiber/Consequences/NoCutoff.lean).

| Paper, [line 23](../paper/consequences.tex#L23) | Theorem | Additional hypotheses | Status |
|---|---|---|---|
| The ratio at two fixed accuracies converges to a ratio of distinct positive numbers | `ReflectedFiber.NoCutoff.noCutoff` | $0<\varepsilon<\varepsilon'<1$ | **Proved** |
| There is no cutoff | `ReflectedFiber.NoCutoff.not_tendsto_one` | Only `S`, `Λ` and $0<\varepsilon<\varepsilon'<1$ | **Proved** |

### Prescribed starts

| Paper, [line 25](../paper/consequences.tex#L25) | Theorem | Import | Hypotheses | Status |
|---|---|---|---|---|
| Fixed-accuracy convergence from a prescribed start | `ReflectedFiber.Prescribed.prescribedStart` | [`ReflectedFiber.Consequences.Prescribed`](ReflectedFiber/Consequences/Prescribed.lean) | $X_Lz_L\to x$ and $0<\varepsilon<1$; $x$ may be a vertex | **Proved** |
| Relative convergence over all small accuracies can fail on an interval | `ReflectedFiber.Prescribed.exists_counterexample`, `ReflectedFiber.Prescribed.not_tendsto_ratio` | [`ReflectedFiber.Consequences.Prescribed.Midpoint`](ReflectedFiber/Consequences/Prescribed/Midpoint.lean) | The first has none. The second treats $\varepsilon_L=L^{-p}$ with $p>4/3$ on the interval family. | **Proved** |

`ReflectedFiber.Prescribed.PrescribedPrecision` is the statement that fails. This module proves only the one-sided bounds needed for the counterexample. The exact asymptotics from the midpoint are proved in the applications, see [Chapters 38 to 40](#chapters-20-to-40).

### Affine right hand sides

Import [`ReflectedFiber.Consequences.Period`](ReflectedFiber/Consequences/Period.lean). The proofs follow the [chapter on arithmetic periods](../paper/arithmetic.tex).

| Paper, [line 28](../paper/consequences.tex#L28) | Theorem | Hypotheses | Status |
|---|---|---|---|
| A common denominator of the vertices is a period; total unimodularity gives a single limit | `ReflectedFiber.Period.affinePeriod` | `F`. The statement `ReflectedFiber.Contract.AffinePeriod` assumes $b_L=Lb+c$ for all $L\ge L_0$, a bounded slope body with at least two points, and $0<\varepsilon<1$. | **Proved** |
| Four variables realize any minimal period $d\ge2$ with two coefficients | `ReflectedFiber.Period.periodRealized` | None | **Proved** |

`ReflectedFiber.Period.dvd_of_eventual_period` adds that $d$ divides every eventual period of any function that describes the coefficients of this family up to $o(1)$.

### Change of scale and accumulation values

Import [`ReflectedFiber.Consequences.Scaling`](ReflectedFiber/Consequences/Scaling.lean).

| Paper | Theorem | Hypotheses | Status |
|---|---|---|---|
| Times scale by $a^{-2}$ and eigenvalues by $a^2$, [line 31](../paper/consequences.tex#L31) | `ReflectedFiber.Scaling.bodyScaling` | $K$ compact and convex with nonempty interior, $C$ positive definite | **Proved** |
| A proportional scale gives the body $a^{-1}K$, [line 31](../paper/consequences.tex#L31) | `ReflectedFiber.Scaling.scaleChange` | `S`, $\widehat L/L\to a>0$, integer scales | **Proved** |
| Both for the problem of Theorem A, [line 31](../paper/consequences.tex#L31) | `ReflectedFiber.Scaling.rescaled_problem` | `S`, `Λ`, an effective `C`, $\widehat L/L\to a>0$ | **Proved** |
| Every accumulation value comes from a limiting problem, [line 33](../paper/consequences.tex#L33) | `ReflectedFiber.Scaling.accumulationValues`, with the converse in `ReflectedFiber.Scaling.mapClusterPt_iff` | The scale is the largest coordinate range, and $0<\varepsilon<1$ | **Proved** |

`ReflectedFiber.Contract.BodyScaling` is stated for an arbitrary set $K$. `bodyScaling` proves it only under the conditions above, which hold for every `S.body`.

### Collected statements

[`ReflectedFiber.Consequences`](ReflectedFiber/Consequences.lean) collects most of this section. It does not import `ReflectedFiber.Main`.

| Theorem | Collects | Hypotheses | Status |
|---|---|---|---|
| `ReflectedFiber.Consequences.onLimit` | Effective matrix formulas, covariance and reflection, relaxation time and vanishing accuracy, no cutoff, prescribed starts, change of scale | `S`, `Λ` | **Proved** |
| `ReflectedFiber.Consequences.exists_onLimit` | One $C$, spectrum and heat kernel with the asymptotic conclusions | `S`, `Λ` | **Proved** |
| `ReflectedFiber.Consequences.onFamily` | Collapse to a point, affine right hand sides, accumulation values | `F` | **Proved** |
| `ReflectedFiber.Consequences.varying_accuracy` | Fixed and exponentially small accuracy on the intervals of width $\lfloor\sqrt L\rfloor$ | None | **Proved** |
| `ReflectedFiber.Consequences.prescribed_fails` | Failure of relative convergence from a prescribed start | None | **Proved** |
| `ReflectedFiber.Consequences.period_realized` | Every minimal period $d\ge2$ | None | **Proved** |

## Conditional theorems

These are proved, but only as implications. Their hypotheses include limit theorems or bounds that the last column supplies. Two have the same short name as an unconditional result.

| Conditional theorem | Use instead |
|---|---|
| `ReflectedFiber.Precision.relaxationLimit` | `ReflectedFiber.Consequences.relaxationLimit` |
| `ReflectedFiber.Precision.vanishingPrecision` | `ReflectedFiber.Consequences.vanishingPrecision` |
| `ReflectedFiber.Precision.logMixing` | `ReflectedFiber.Consequences.exists_logMixing` |
| `ReflectedFiber.Precision.precisionLimit`, `ReflectedFiber.Precision.precisionLimit_of`, `ReflectedFiber.Precision.precisionLimit_of_contracts`, `ReflectedFiber.Profile.fixedPrecision` | `ReflectedFiber.Main.theoremB` |
| `ReflectedFiber.Kernel.kernelLimit_of_semigroupLimit` | `ReflectedFiber.Kernel.kernelLimit` |
| `ReflectedFiber.Paths.pathLimit` | `ReflectedFiber.Main.theoremC` |
| `ReflectedFiber.NoCutoff.noCutoff_of` | `ReflectedFiber.NoCutoff.noCutoff` |
| `ReflectedFiber.SquareReflection.gap_bounds`, which assumes the unproved `ReflectedFiber.SquareReflection.IsotropicCheegerBound` | `ReflectedFiber.SquareReflection.gap_bounds_unconditional` |

## Differences and gaps

**Scope of the Lean statements**

- Scales are positive integers. `ReflectedFiber.Scaling.tendsto_mixTime_real` allows real normalizations of the mixing time.
- Finiteness, connectivity and the conditions in `Λ` are required for every index `k`, not only for large $L$. Drop the first terms of a sequence to apply the theorems.
- Theorems A, B and C concern a family that already satisfies `Λ`. For an arbitrary family, first take the subsequence given by `ReflectedFiber.Cell.subsequenceExists`.

**Remarks of Chapters 4 and 6 for which no Lean statement was found**

- Different bounded projections may give the same matrix ([Ch. 4, line 83](../paper/opening.tex#L83)).
- The profile at fixed accuracy usually involves several eigenspaces, and a single gap estimate cannot recover the threshold of the triangular example ([Ch. 6, line 23](../paper/consequences.tex#L23)).

Two examples of Chapter 6 are proved with the applications: the missing wedge of [line 28](../paper/consequences.tex#L28) in `ReflectedFiber.Dilation.Wedge.missing_wedge`, and the table with total $3n$ of [line 31](../paper/consequences.tex#L31) in `ReflectedFiber.TriangleBracket.bracket` (clock $(3n)^2$) and `ReflectedFiber.TriangleBracket.bracket_sq` (clock $n^2$).

The gaps of the later chapters are listed under [Gaps in the applications](#gaps-in-the-applications).

## Applications, Chapters 7 to 76

[`ReflectedFiber.Applications`](ReflectedFiber/Applications.lean) imports every proof module below `ReflectedFiber/Applications/`. It is separate from `ReflectedFiber.Main` and `ReflectedFiber.Consequences`, and neither of them imports it.

```lean
import ReflectedFiber.Applications
#check @ReflectedFiber.TriangleBracket.bracket
```

In this part the prefix `ReflectedFiber.` of a declaration is omitted, and the module column gives the file below [`ReflectedFiber/Applications/`](ReflectedFiber/Applications). [Test/Applications.lean](ReflectedFiber/Test/Applications.lean) prints the types and axioms of the principal theorems.

Unless a row says otherwise, the matrix, the move list and the dimension are fixed, and constants depend only on them. "Every accuracy" means every fixed $0<\varepsilon<1$. The order estimates of Chapters 7 to 14 are stated for $0<\varepsilon\le1/4$.

### Chapters 7 to 10: one fiber

| Paper | Declaration | Module | Status |
|---|---|---|---|
| Fibers, the kernels $P$ and $K$, width, distance and mixing time, [Ch. 7](../paper/scale.tex#L15) | `SingleFiber.gap_slice`, `SingleFiber.hit_slice_P`, `SingleFiber.hit_slice_K`, which identify them with the FiberMix definitions | [Clocks](ReflectedFiber/Applications/Clocks.lean) | **Proved** |
| Uniform mixing estimates, [th:main](../paper/scale.tex#L104) | `UniformOrder.uniform_order` | [UniformOrder](ReflectedFiber/Applications/UniformOrder.lean) | **Proved** |
| Uniform geometry, [th:geo](../paper/scale.tex#L129) | `Geometry.uniformGeometry` | [GeometryContract](ReflectedFiber/GeometryContract.lean) | **Existing** |
| Gaussian bounds, [co:heat](../paper/scale.tex#L148) | `Gaussian.gaussianBounds` | [GaussianHeat](ReflectedFiber/GaussianHeat.lean) | **Existing** |
| Rejection kernel, [th:raw](../paper/scale.tex#L163) | `RawWeights.raw` | [RawWeights](ReflectedFiber/Applications/RawWeights.lean) | **Proved** |
| Fixed proposal weights, [line 173](../paper/scale.tex#L173) | `RawWeights.weighted`, `RawWeights.fixed` | [RawWeights](ReflectedFiber/Applications/RawWeights.lean) | **Proved** |
| Changing the moves, [co:basis](../paper/scale.tex#L180) | `OrderCorollaries.basis`, `OrderCorollaries.basis_fixed` | [OrderCorollaries](ReflectedFiber/Applications/OrderCorollaries.lean) | **Proved** for $\varepsilon\le1/4$ |
| Size alone, [co:size](../paper/scale.tex#L190), and its sharpness, [line 200](../paper/scale.tex#L200) | `OrderCorollaries.size`, `OrderCorollaries.sharp` | [OrderCorollaries](ReflectedFiber/Applications/OrderCorollaries.lean) | **Proved** |
| No cutoff when the width diverges, [line 217](../paper/scale.tex#L217) | `OrderCorollaries.noCutoff` | [OrderCorollaries](ReflectedFiber/Applications/OrderCorollaries.lean) | **Proved** |
| Dilations, [line 225](../paper/scale.tex#L225) | `Dilation.dilation_time`, `Dilation.time_card` | [Dilation](ReflectedFiber/Applications/Dilation.lean) | **Proved** |

### Chapters 11 to 14 and 41 to 44: tables, designs, flows

| Paper | Declaration | Module | Status |
|---|---|---|---|
| Two-way tables, [co:two](../paper/families.tex#L11) and [Ch. 42](../paper/benchmarks.tex#L46) | `Rectangles.twoWay`, `Rectangles.endpoints` | [Rectangles](ReflectedFiber/Applications/Rectangles.lean) | **Proved** for the lazy walk |
| One-way margins of a higher-order table, [co:three](../paper/families.tex#L112) | `HigherMargins.oneWay`, `HigherMargins.threeWay`, `HigherMargins.oneWayEndpoints`, `HigherMargins.threeWayEndpoints` | [HigherMargins](ReflectedFiber/Applications/HigherMargins.lean) | **Proved** |
| Two-way margins and hierarchical models, [lines 145–183](../paper/families.tex#L145-L183) | `HigherMargins.lineSumsMix`, `HigherMargins.lineSumsDilation`, `HigherMargins.hierMix`, `HigherMargins.hierDilation` | [HigherMargins](ReflectedFiber/Applications/HigherMargins.lean) | **Proved**; connectivity of the fibers is a hypothesis, as in the paper |
| Balanced four-factor designs, [th:oa](../paper/families.tex#L207), and [Ch. 43](../paper/benchmarks.tex#L145) | `DesignLattice.th_oa`, `DesignLattice.coset_reduction` | [DesignLattice](ReflectedFiber/Applications/DesignLattice.lean) | **Proved** |
| More factors | `DesignLattice.design_general_k_dilation` | [DesignLattice](ReflectedFiber/Applications/DesignLattice.lean) | **Proved** for connected fibers |
| Network flows, [co:flow](../paper/families.tex#L248) | `NetworkWidth.flow`, `NetworkWidth.flow_connected_distance` | [NetworkWidth](ReflectedFiber/Applications/NetworkWidth.lean) | **Proved** |
| A bridge and two routes; forbidden cells, [line 258](../paper/families.tex#L258) and [line 87](../paper/families.tex#L87) | `NetworkWidth.two_routes`, `NetworkWidth.forbidden_cells` | [NetworkWidth](ReflectedFiber/Applications/NetworkWidth.lean) | **Proved** |
| Exact width and cut certificates, [lines 269–291](../paper/benchmarks.tex#L269-L291) | `NetworkWidth.maxArcWidth_formula`, `NetworkWidth.cut_certificate` | [NetworkWidth/ArcWidth](ReflectedFiber/Applications/NetworkWidth/ArcWidth.lean) | **Proved** |
| Inequalities and knapsacks, [lines 292–309](../paper/benchmarks.tex#L292-L309) | `NetworkWidth.inequality`, `NetworkWidth.knapsack`, `NetworkWidth.knapsack_small` | [NetworkWidth/Slack](ReflectedFiber/Applications/NetworkWidth/Slack.lean) | **Proved**; the diameter formula for the knapsack needs $H\ge\min_i a_i$, which line 308 does not say |
| Counting along dilations, [Ch. 41](../paper/benchmarks.tex#L1) | `Dilation.feasible_residues`, `Dilation.choose_le_card`, `Dilation.dilation_order`, `Dilation.translate_growth`, `Dilation.Boxes.cubic_scales` | [Dilation](ReflectedFiber/Applications/Dilation.lean) | **Proved** |

### Chapters 15 to 19 and 48 to 56: diffusion limits of the models

| Paper | Declaration | Module | Status |
|---|---|---|---|
| The triangle: folding and the worst start, [Ch. 50](../paper/special.tex#L82) | `TriangleFold.measurePreserving_fold`, `TriangleFold.tv_le_vertex`, `TriangleFold.table_mixing` | [TriangleFold](ReflectedFiber/Applications/TriangleFold.lean) | **Proved** at every accuracy |
| Numerical bounds for the triangle, [Ch. 15](../paper/tables.tex#L11) | `TriangleBracket.bracket`, `TriangleBracket.eventually_bracket`, `TriangleBracket.particle_bracket` | [TriangleBracket](ReflectedFiber/Applications/TriangleBracket.lean) | **Proved** at $\varepsilon=1/4$; see [Appendix B](#appendices) |
| The strip, leading term, [Ch. 16](../paper/tables.tex#L33) | `Applications.StripSpeed.leading` | [StripSpeed](ReflectedFiber/Applications/StripSpeed.lean) | **Proved** at $\varepsilon=1/4$ |
| Two-sided remainder and second term, [line 40](../paper/tables.tex#L40), [Ch. 54](../paper/strip.tex#L120) | `Applications.StripThreshold.uniform_remainder`, `Applications.StripThreshold.second_term`, `Applications.StripThreshold.row_one`, `Applications.StripThreshold.row_sqrt`, `Applications.StripThreshold.row_three_quarters` | [StripThreshold](ReflectedFiber/Applications/StripThreshold.lean) | **Proved** at $\varepsilon=1/4$; the uniform remainder holds for $1\le m\le n^{3/5}$ |
| Residual and slow modes, [Ch. 52–53](../paper/strip.tex#L1) | `Applications.StripResidual.dualNorm_residual_le`, `Applications.StripModes.exists_mode_localization`, `Applications.StripModes.exists_kernel_error` | [StripResidual](ReflectedFiber/Applications/StripResidual.lean), [StripModes](ReflectedFiber/Applications/StripModes.lean) | **Proved** |
| Thin rows and columns, [Ch. 55](../paper/transport.tex#L1) | `ThinMargins.effective_allDiverging_speed`, `ThinMargins.loopFormula` | [ThinMargins](ReflectedFiber/Applications/ThinMargins.lean) | **Proved** |
| Added unit margins, [Ch. 17](../paper/tables.tex#L67), [Ch. 56](../paper/transport.tex#L34) | `UnitMargins.effective_unit`, `UnitMargins.effective_square`, `UnitMargins.effective_squareUnit`, `UnitMargins.square_mixTime_ratio`, `UnitMargins.square_relaxTime_ratio`, `UnitMargins.triangle_mixTime_ratio`, `UnitMargins.triangleRoot_mixTime_ratio` | [UnitMargins](ReflectedFiber/Applications/UnitMargins.lean) | **Proved** at every accuracy |
| Products of intervals, [Ch. 48](../paper/special.tex#L2) | `Applications.BoxHeat.corner_worst`, `Applications.BoxHeat.mixing_limit`, `Applications.BoxHeat.H_spec`, `Applications.BoxHeat.first_eigenvalue` | [BoxHeat](ReflectedFiber/Applications/BoxHeat.lean) | **Proved** at every accuracy |
| Particles on a graph, [line 19](../paper/special.tex#L19) | `TransferModels.Sites.exists_limit`, `TransferModels.Sites.complete_apply`; mixing times in `ModelIndex.sites_mixing` | [TransferModels](ReflectedFiber/Applications/TransferModels.lean), [Applications](ReflectedFiber/Applications.lean) | **Proved** at every accuracy |
| Network constraints and charts, [lines 28–38](../paper/special.tex#L28-L38) | `TransferModels.Flows.exists_limit`, `TransferModels.Flows.tendsto_mixTime`, `TransferModels.Flows.tendsto_oneCycle`, `TransferModels.Flows.arcVariance_eq_zero_iff`, `TransferModels.Chart.chartOp_smul_iff` | [TransferModels](ReflectedFiber/Applications/TransferModels.lean) | **Proved** at every accuracy |
| The hexagon, [Ch. 19](../paper/comparisons.tex#L1) | `ModelIndex.hexagon_speed`, `ModelIndex.hexagon_mixing` | [Applications](ReflectedFiber/Applications.lean) | **Proved**: speed $1/2$ and existence of the limit, without a numerical value |
| The design constant, [Ch. 49](../paper/special.tex#L39) | `DesignHeat.generator_speed`, `DesignHeat.kernel_limit`, `DesignHeat.profile_limit`, `DesignHeat.design_time`, `DesignHeat.design_lower` | [DesignHeat](ReflectedFiber/Applications/DesignHeat.lean) | **Proved** at $\varepsilon=1/4$ |
| Three-way tables and multiplicity, [Ch. 51](../paper/special.tex#L100) | `Multiplicity.exists_effective_threeWay`, `Multiplicity.effective_threeWay_distinct`, `Multiplicity.binary_effective`, `Multiplicity.binary_multWeights_quad`, `Multiplicity.multWeights_mixing` | [Multiplicity](ReflectedFiber/Applications/Multiplicity.lean) | **Proved** for the walk on distinct moves. For repeated moves only the quadratic form and the order of the mixing time are proved. |

The thresholds called $H(\varepsilon)$ agree across the modules: `ModelIndex.flow_threshold` and `ModelIndex.strip_threshold`. `Applications.Interval.H` belongs to the generator $\tfrac14\partial^2$ and is four times as large (`ModelIndex.interval_threshold`).

### Chapters 20 to 40

These chapters prove Theorems A, B and C. Most of their results are the ones listed [above](#from-main-to-the-proofs). The table names the statements that are not used there, and the places where the Lean proof takes another route.

| Paper | Declaration | Module | Status |
|---|---|---|---|
| A universal connecting list, [Ch. 20](../paper/geometry.tex#L35) | `UniversalMoves.exists_universal_list`, `UniversalMoves.exists_moveData_iff` | [UniversalMoves](ReflectedFiber/Applications/UniversalMoves.lean) | **Proved** |
| Conformal lists and local replacement, [Ch. 20](../paper/geometry.tex#L15) | `Geometry.exists_conformal_list`, `Geometry.local_replacement` | [Geometry](ReflectedFiber/Geometry.lean) | **Existing** |
| A common clock, [le:tube](../paper/geometry.tex#L103) | `Geometry.common_clock` | [Geometry](ReflectedFiber/Geometry.lean) | **Existing** |
| Obstructions in coordinates and at unbounded width, [lines 137–163](../paper/geometry.tex#L137-L163) | `WidthObstructions.simplex_estimates_fail`, `WidthObstructions.width_obstruction` | [WidthObstructions](ReflectedFiber/Applications/WidthObstructions.lean) | **Proved** |
| Packing and overlap, [le:pack](../paper/geometry.tex#L212) | `OverlapConstants.overlapConstants` | [OverlapConstants](ReflectedFiber/Applications/OverlapConstants.lean) | **Proved**, with the constants $C_V^4$ and $C_V^8$ |
| When a move needs slack, [Ch. 20](../paper/geometry.tex#L62) | `GeometryExamples.Slack.required_slack`, `GeometryExamples.Slack.preconnected_iff` | [GeometryExamples](ReflectedFiber/Applications/GeometryExamples.lean) | **Proved** |
| A thin rectangle, [Ch. 22](../paper/geometry.tex#L226) | `GeometryExamples.Corner.card_corner`, `GeometryExamples.Corner.no_area_lower_bound` | [GeometryExamples](ReflectedFiber/Applications/GeometryExamples.lean) | **Proved** for balls centered at a corner |
| Counting alone is insufficient, [Ch. 29](../paper/structure.tex#L86) | `GeometryExamples.Spike.inner_spike`, `GeometryExamples.Spike.weak_spike`, `GeometryExamples.Spike.energy_spike`, `GeometryExamples.Spike.energy_hypothesis_needed` | [GeometryExamples](ReflectedFiber/Applications/GeometryExamples.lean) | **Proved** on the path, where $p=1/4$ |
| Joining neighboring averages, [Ch. 23](../paper/geometry.tex#L302) | `Geometry.uniformGeometry` | [GeometryContract](ReflectedFiber/GeometryContract.lean) | **Other proof**; the net of centers is not formalized |
| Relaxation, smoothing, extra holding, [Ch. 24–26](../paper/analysis.tex#L1) | `UniformOrder.uniform_order`, `RawWeights.raw` | [UniformOrder](ReflectedFiber/Applications/UniformOrder.lean), [RawWeights](ReflectedFiber/Applications/RawWeights.lean) | **Proved** from FiberMix. The inequality [le:nash](../paper/analysis.tex#L77) is `FiberMix.nash` and is not restated here. |
| Expansion, rapid mixing, exponents, [Ch. 27](../paper/analysis.tex#L266) | `OrderCorollaries.absGap_le`, `OrderCorollaries.not_expander`, `OrderCorollaries.not_rapid`, `OrderCorollaries.slow_mode` | [OrderCorollaries](ReflectedFiber/Applications/OrderCorollaries.lean) | **Proved** |
| Diverging widths and closed walks, [Ch. 30–32](../paper/cells.tex#L1) | `Cell.theoremA` | [Cell](ReflectedFiber/Cell.lean) | **Other proof**; the unimodular extension and the lifted currents are not formalized |
| Energy of functions outside the form domain, [Ch. 34](../paper/forms.tex#L104) | `StrongApprox.exists_strong_of_infinite`, `StrongApprox.extForm_le_liminf`, `StrongApprox.exists_recovery` | [StrongApprox](ReflectedFiber/Applications/StrongApprox.lean) | **Proved** |
| Two nearby starts, [Ch. 36](../paper/kernels.tex#L36) | `Gaussian.nearbyStarts_holds` | [GaussianHeat](ReflectedFiber/GaussianHeat.lean) | **Other proof**, by decay of oscillation; the coupling is not formalized |
| Moments of every order, [Ch. 37](../paper/kernels.tex#L81) | `MeshMoments.mesh_moments`, `MeshMoments.path_moments` | [MeshMoments](ReflectedFiber/Applications/MeshMoments.lean) | **Proved** |
| Large-time coefficient, [Ch. 38](../paper/spectra.tex#L33) | `TailAmplitude.exists_tail`, `TailAmplitude.tendsto_worstTV`, `TailAmplitude.amplitude_pos` | [TailAmplitude](ReflectedFiber/Applications/TailAmplitude.lean) | **Proved** |
| Distance from every start at every time, [Ch. 39](../paper/spectra.tex#L46) | `UniformTV.uniformTV` | [UniformTV](ReflectedFiber/Applications/UniformTV.lean) | **Proved** |
| Thresholds uniform in the start, [line 56](../paper/spectra.tex#L56) | `UniformThreshold.continuousOn_mixTimeFrom`, `UniformThreshold.uniformAbsolute`, `UniformThreshold.uniformRelative` | [UniformThreshold](ReflectedFiber/Applications/UniformThreshold.lean) | **Proved** for $\varepsilon$ in compact subintervals of $(0,1)$ |
| A start one site off center, [lines 88–101](../paper/spectra.tex#L88-L101) | `Applications.TwoModes.tendsto_mixTimeFrom_even`, `Applications.TwoModes.tendsto_ratio_one_iff` | [TwoModes](ReflectedFiber/Applications/TwoModes.lean) | **Proved**: the ratio tends to one if and only if $p\le4/3$ |
| Affine right hand sides, [Ch. 40](../paper/arithmetic.tex#L2) | `Dilation.affine_scales`, `Dilation.isBounded_slopeBody`, `SlopeCases.slope_cases`, `SlopeCases.single_limit`, `SlopeCases.projection_stable` | [Dilation](ReflectedFiber/Applications/Dilation.lean), [SlopeCases](ReflectedFiber/Applications/SlopeCases.lean) | **Proved** |
| Slope body with one point | `SlopeCases.isEmpty_scalingLimit`, `SlopeCases.mixTime_periodic`, `SlopeCases.not_positive_coefficient` | [SlopeCases](ReflectedFiber/Applications/SlopeCases.lean) | **Proved**: no change of scale gives a limit with two points |
| Coefficients $12H(\varepsilon)/d^2$ and $48H(\varepsilon)/(5d^2)$, [line 12](../paper/arithmetic.tex#L12) | `Dilation.FourVariables.coefficient`, `Dilation.FourVariables.periodic_time_not_width` | [Dilation/FourVariables](ReflectedFiber/Applications/Dilation/FourVariables.lean) | **Existing** for the dilations; the applicability is checked in [PeriodTime/Test](ReflectedFiber/Applications/PeriodTime/Test.lean) |
| The missing wedge, [line 35](../paper/arithmetic.tex#L35) | `Dilation.Wedge.missing_wedge` | [Dilation/WedgeMix](ReflectedFiber/Applications/Dilation/WedgeMix.lean) | **Proved** at every accuracy |

### Chapters 45 to 47: benchmarks and hypotheses

| Paper | Declaration | Module | Status |
|---|---|---|---|
| The interval, [Ch. 45](../paper/interval.tex#L1) | `Applications.Interval.heat_cosine`, `Applications.Interval.worst_endpoint`, `Applications.Interval.mixing_limit`, `Applications.Interval.relaxation_limit` | [Interval](ReflectedFiber/Applications/Interval.lean) | **Proved** at every accuracy |
| Small fibers, [Ch. 46](../paper/interval.tex#L67) | `SmallChecks.check_crossing`, `SmallChecks.check_tables`, `SmallChecks.check_designs`, `SmallChecks.check_three_way`, `SmallChecks.relaxation_eq` | [SmallChecks](ReflectedFiber/Applications/SmallChecks.lean) | **Proved** by evaluation in the kernel |
| Growing move lists, [Ch. 47](../paper/interval.tex#L114) | `Assumptions.no_lower_bound_long` | [Assumptions](ReflectedFiber/Applications/Assumptions.lean) | **Proved** |
| Choosing a legal neighbor, [line 127](../paper/interval.tex#L127) | `Assumptions.neighbor_interval`, `Assumptions.corrected_order` | [Assumptions](ReflectedFiber/Applications/Assumptions.lean) | **Proved** |
| Other targets, growing cubes, small weights, [lines 138–175](../paper/interval.tex#L138) | `Assumptions.no_lower_bound_geo`, `Assumptions.no_uniform_matrix`, `Assumptions.no_uniform_weights` | [Assumptions](ReflectedFiber/Applications/Assumptions.lean) | **Proved** |

### Chapters 18 and 57 to 76: growing dimension

Three limits are stated by different theorems. In Chapters 57 to 70 the dimension $k$ of the *diffusion* grows. In Chapters 71 to 75 the walk on integer tables converges for a *fixed* $k$. In Chapters 59 and 76 the *iterated* limit, first $n\to\infty$ and then $k\to\infty$, is an equality, while along the diagonal $n=k$ only lower bounds are proved.

| Paper | Declaration | Module | Status |
|---|---|---|---|
| Location of mixing, [th:square](../paper/square.tex#L64) | `SquareMixing.square`, with the heat kernel of `SquareMixing.unitHeatKernel_spec` | [SquareMixing](ReflectedFiber/Applications/SquareMixing.lean) | **Proved** for $c\ne1/2$, from the identity and from the worst start |
| Ratios and windows, [co:ratio](../paper/square.tex#L79), [co:window](../paper/square.tex#L90) | `SquareMixing.ratios`, `SquareMixing.windows`, `SquareMixing.windows_sharp` | [SquareMixing](ReflectedFiber/Applications/SquareMixing.lean) | **Proved** |
| Largest entry, [prop:vanish](../paper/square.tex#L99) | `SquareBarriers.vanish` | [SquareBarriers](ReflectedFiber/Applications/SquareBarriers.lean) | **Proved** |
| Reflection in one row and over the table, [prop:A](../paper/square.tex#L124), [prop:B](../paper/square.tex#L146) | `SquareForces.row_reflection`, `SquareForces.table_reflection`, `SquareForces.exists_forces` | [SquareForces](ReflectedFiber/Applications/SquareForces.lean) | **Proved**; the first concerns the pushing terms constructed by `NormalMap` |
| Comparison and small cells, [prop:curve](../paper/square.tex#L163), [prop:small](../paper/square.tex#L184) | `SquareBarriers.simultaneous_comparison`, `SquareBarriers.small_cells` | [SquareBarriers](ReflectedFiber/Applications/SquareBarriers.lean) | **Proved** |
| Transport cost, [prop:transport](../paper/square.tex#L199), and relative volume, [lem:vol](../paper/regularization.tex#L15) | `SquareBridge.transport`, `SquareBridge.log_relative_volume_lower` | [SquareTransport](ReflectedFiber/Applications/SquareTransport.lean) | **Proved** |
| Reflected motion, [lem:reflection](../paper/reflection.tex#L13), [lem:ito](../paper/reflection.tex#L93) | `SquareReflection.exists_reflection`, `SquareReflection.exists_ito` | [SquareReflection](ReflectedFiber/Applications/SquareReflection.lean) | **Proved** |
| Early separation and tails, [lem:early](../paper/reflection.tex#L144), [lem:tail](../paper/reflection.tex#L177) | `SquareReflection.early`, `SquareReflection.cell_tail_proved` | [SquareReflection](ReflectedFiber/Applications/SquareReflection.lean) | **Proved** |
| Spectral gap, [lem:gap](../paper/reflection.tex#L194) | `SquareReflection.gap_bounds_unconditional`, `SquareReflection.gapPI_uniform` | [SquareReflection/GapUnconditional](ReflectedFiber/Applications/SquareReflection/GapUnconditional.lean) | **Other proof**; the cited theorem of Klartag is not formalized |
| Row estimates, [Ch. 62–66](../paper/edges.tex#L1) | `SquareForces.exists_gridGain`, `SquareForces.Overlap.grid_overlap`, `SquareForces.Global.global_grid`, `SquareForces.Copy.copy_tail`, `SquareForces.Matching.matching_brownian`, `SquareForces.Median.medianMeanError`, `SquareForces.Dyadic.exists_threshold_for_row`, `SquareForces.Row.oneRowLower`, `SquareForces.Cost.cost_at` | [SquareForces](ReflectedFiber/Applications/SquareForces.lean) | **Proved**; the last two for the terms of `NormalMap` |
| Barriers, [lem:slide](../paper/envelopes.tex#L127), [lem:restart](../paper/envelopes.tex#L149) | `SquareBarriers.Slide.slide_of_cost`, `SquareBarriers.Restart.restart` | [SquareBarriers](ReflectedFiber/Applications/SquareBarriers.lean) | **Proved** |
| Metric, volume and local energy of the tables, [Ch. 71–72](../paper/meshes.tex#L1) | `SquareMesh.metric`, `SquareMesh.balls`, `SquareMesh.largePI`, `SquareMesh.graphPI` | [SquareMesh](ReflectedFiber/Applications/SquareMesh.lean) | **Proved** for fixed $k$ |
| Compactness of the kernels, [Ch. 73](../paper/meshes.tex#L153) | `SquareMesh.parabolicHarnack`, `SquareMesh.kernel` | [SquareMesh](ReflectedFiber/Applications/SquareMesh.lean) | **Proved** for fixed $k$ |
| Energy and boundary condition, [Ch. 74](../paper/evolution.tex#L1) | `SquareProfile.discrete_energy`, `SquareProfile.effective`, `SquareProfile.weak_neumann` | [SquareProfile](ReflectedFiber/Applications/SquareProfile.lean) | **Other proof**; the limit comes from Theorem B |
| Profiles and thresholds, [th:profile](../paper/square.tex#L241) | `SquareProfile.profile`, `SquareProfile.threshold_uniform` | [SquareProfile](ReflectedFiber/Applications/SquareProfile.lean) | **Proved** for fixed $k\ge2$ |
| The segment, [prop:segment](../paper/square.tex#L298) | `SquareProfile.segment_density`, `SquareProfile.segment_endpoint` | [SquareProfile](ReflectedFiber/Applications/SquareProfile.lean) | **Proved** |
| Iterated limit, [th:discrete](../paper/square.tex#L261) | `OrderOfLimits.discrete`, `OrderOfLimits.discrete_tv` | [OrderOfLimits](ReflectedFiber/Applications/OrderOfLimits.lean) | **Proved** |
| Iterated limit with an added unit margin, [Ch. 56](../paper/transport.tex#L67) | `OrderOfLimits.added` | [OrderOfLimits](ReflectedFiber/Applications/OrderOfLimits.lean) | **Proved** |
| Finite lower bound, [Ch. 18](../paper/tables.tex#L91), [Ch. 76](../paper/diagonal.tex#L1) | `DiagonalBound.Diagonal.worstTV_lower`, `DiagonalBound.Diagonal.mixTime_lower` | [DiagonalBound](ReflectedFiber/Applications/DiagonalBound.lean) | **Proved** |
| Both parameters grow, [prop:obstruction](../paper/square.tex#L277), [line 112](../paper/tables.tex#L112) | `DiagonalLimit.mixingTime_liminf`, `OrderOfLimits.discrete_diag`, `OrderOfLimits.discrete_diag_tv`, `OrderOfLimits.added_diag` | [DiagonalLimit](ReflectedFiber/Applications/DiagonalLimit.lean), [OrderOfLimits](ReflectedFiber/Applications/OrderOfLimits.lean) | **Proved** as lower bounds; no upper bound on the joint scale is claimed |

### Appendices

| Paper | Declaration | Module | Status |
|---|---|---|---|
| A. Clocks, [line 42](../paper/conventions.tex#L42) | `Clocks.hasSum_poisson`, `SquareBridge.three_clocks`, `SquareBridge.total_count_clock` | [Clocks](ReflectedFiber/Applications/Clocks.lean), [SquareBridge](ReflectedFiber/Applications/SquareBridge.lean) | **Proved** as identities |
| B. Tail and quadrature errors, [triangle.tex](../paper/triangle.tex#L9) | `TriangleError.tail_error`, `TriangleError.quadrature_error`, `TriangleError.budget` | [TriangleError](ReflectedFiber/Applications/TriangleError.lean) | **Proved** |
| B. The two integer sums | `TriangleCertificate.gridMean_lower`, `TriangleCertificate.gridMean_upper`, `TriangleCertificate.lower_margin`, `TriangleCertificate.upper_margin` | [TriangleCertificate](ReflectedFiber/Applications/TriangleCertificate.lean) | **Proved** by evaluation in the kernel. `native_decide` and the output of the Python program are not used. |
| C. Exact arithmetic for the cell problem, [computation.tex](../paper/computation.tex#L2) | `FiniteCells.cell_formula`, `FiniteCells.minimum_sound`, `FiniteCells.strip_isLeast`, `FiniteCells.length_labels` | [FiniteCells](ReflectedFiber/Applications/FiniteCells.lean) | **Proved** |
| C. **Finite speeds** $33/646$ and $23/304$, [line 29](../paper/computation.tex#L29) | `CellTime.effective_twoUnits`, `CellTime.effective_rootUnit`, with 34 and 10 states in `CellTime.card_twoUnits`, `CellTime.card_rootUnit` | [CellTime](ReflectedFiber/Applications/CellTime.lean) | **Proved** for the matrix of Theorem A |
| C. **Limits of the mixing times** of these two families, $2584H(\varepsilon)/33$ and $1216H(\varepsilon)/23$, [line 40](../paper/computation.tex#L40) | `CellTime.twoUnits_mixTime`, `CellTime.rootUnit_mixTime`, `CellTime.limits_lt` | [CellTime](ReflectedFiber/Applications/CellTime.lean) | **Proved** at every accuracy |
| D. Dependencies and scope | | | Not a mathematical statement |

### Gaps in the applications

**No Lean statement**

- The limit of the mixing time for the walk on three-way tables that keeps repeated moves ([Ch. 51](../paper/special.tex#L110)), and a diffusion limit for fixed two-way margins in three dimensions.
- The relaxation times printed to four decimals ([Ch. 45, line 55](../paper/interval.tex#L55)).
- The mixing times of the chain with a Poisson number of steps ([Appendix A, line 54](../paper/conventions.tex#L54)). The identity between the kernels is proved.
- The remark on the product of the gap and the mixing time after [lem:gap](../paper/reflection.tex#L210).
- The second mixing argument of [Ch. 27](../paper/analysis.tex#L239), and [co:basis](../paper/scale.tex#L180) for fixed $\varepsilon>1/4$.
- The powers of the total count at [families.tex, line 38](../paper/families.tex#L38), and the rows of the conversion table in [Appendix A](../paper/conventions.tex#L42) for the square and the design, as separate theorems.

**Claims the paper does not make either**

- An upper bound when both parameters of the square tables grow, the index from which the bounds for the triangle hold, and a worst start at finite $L$.
- Results of other authors cited for comparison, and questions stated as open.

## How this table was checked

The check used the uncommitted working tree on 23 December 2026, with Lean 4.36.0.

- `scripts/lake build ReflectedFiber.Applications ReflectedFiber.Test.Applications` succeeded. This imports `Main`, `Consequences` and every application module together. The test prints the types and axioms of the principal declarations of the second part.
- The hypotheses in the tables were read from the statements in the source. A script checked that every declaration named here exists, and checked relative links and line numbers.
- The audit of all modules in a separate environment (`scripts/check.sh`) was still running when this line was written.
- The programs in `paper/` that reproduce the numerical tables (`check_small.py`, `check_cells.py`, `check_triangle.py`) ran without error. They are a comparison and not part of a proof.

See [Lean CI](https://github.com/satoof2/reflected-diffusion-integer-fibers/actions/workflows/lean.yml) for results on published commits.
