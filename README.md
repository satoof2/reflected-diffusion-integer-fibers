# Reflected Diffusion Limits and Sharp Mixing Times on Integer Fibers

**Ayu Tukimiya**

[Read the paper (PDF)](paper/main.pdf) · [Download the LaTeX sources and checks](paper/source.zip) · [Paper source](paper/main.tex) · [Lean verification](lean/README.md) · [Theorem index](lean/THEOREMS.md)

Two walks can converge to the same interval after rescaling and still have different leading mixing times. In the opening example, one extra microscopic layer changes the diffusion coefficient from $1/12$ to $5/48$.

The paper studies half-lazy walks on finite nonnegative integer fibers with a fixed constraint matrix and fixed symmetric moves. It identifies the effective diffusion through a finite minimization over the joint values of bounded coordinates. The resulting reflected heat flow determines the leading worst-case total variation mixing time, including at accuracies tending to zero.

## Main theorems

The general results concern a fixed matrix and move list. Time counts attempted steps, including rejections. Along a subsequence with stable bounded-coordinate data, the same effective matrix governs all three limits.

| Paper | Result | Proof in `ReflectedFiber.Main` |
| --- | --- | --- |
| A · Chapter 4 | A finite cell problem determines a positive definite effective matrix on the limiting span. | [`theoremA`](lean/ReflectedFiber/Main.lean#L28) |
| B · Chapter 4 | Heat kernels converge uniformly for scaled times bounded away from zero. The ratio of the worst-case mixing time to $L^2$ times its diffusion counterpart tends to one uniformly for $0 < \varepsilon \le \varepsilon_0 < 1$. | [`theoremB`](lean/ReflectedFiber/Main.lean#L56) |
| C · Chapter 6 | Paths converge from converging starting points, including vertices. The spectral limit tracks multiplicities and projections onto entire isolated clusters. | [`theoremC`](lean/ReflectedFiber/Main.lean#L72) |

[`mainTheorem`](lean/ReflectedFiber/Main.lean#L78) proves the [joint statement](lean/ReflectedFiber/Contracts.lean#L829), including existence of a suitable subsequence. The general proofs begin in Chapter 28. Appendix D.4 explains the correspondence with Lean.

With [elan](https://github.com/leanprover/elan), Git, Bash and Python 3 installed on Linux or macOS, run this from the repository root to build and audit A–C independently of the applications.

```sh
lean/scripts/check.sh main
```

## Consequences and applications

**Further results of Chapter 6.** For relaxation times, absence of cutoff and prescribed starts, see the [separate Lean proofs](lean/ReflectedFiber/Consequences/) and the [coverage by statement](lean/THEOREMS.md). The [verification guide](lean/README.md) explains how to check these results separately.

**Applications from Chapter 7 onward.** Part I applies the theory to contingency tables, particle systems, balanced designs and network flows. Part II gives the model-specific proofs. Each application has its own hypotheses to verify, including connectivity, the limiting body and the cell calculation. Appendix D gives a checklist. These individual calculations fall outside the A–C check.

## Reproduce the calculations

Run the three checks with Python 3 and assertions enabled. They use the standard library.

```sh
cd paper
python3 check_small.py
python3 check_cells.py
python3 check_triangle.py
```

The scripts check small fibers and move multiplicities, solve finite cell problems using rational arithmetic, and evaluate the two endpoints of the triangle mixing-time bound. The analytic error estimates are in Appendix B.

To rebuild the PDF, run `tectonic main.tex` in the `paper` directory using [Tectonic](https://tectonic-typesetting.github.io/).

## Related papers

- [Sharp Mixing Times for Markov Basis Walks on Integer Fibers](https://github.com/satoof2/sharp-mixing-integer-fibers)
- [Sharp Mixing Times for Reflected Brownian Motion on the Birkhoff Polytope](https://github.com/satoof2/sharp-mixing-birkhoff)
