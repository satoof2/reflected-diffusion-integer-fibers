# Reflected Diffusion Limits and Sharp Mixing Times on Integer Fibers

**Ayu Tukimiya**

[Read the paper (PDF)](paper/main.pdf) · [Download the LaTeX sources and checks](paper/source.zip) · [Browse the source](paper/main.tex)

Two walks can converge to the same interval after rescaling and still have different leading mixing times. In the opening example, one extra microscopic layer changes the diffusion coefficient from $1/12$ to $5/48$.

The paper studies half-lazy walks on finite nonnegative integer fibers with a fixed constraint matrix and fixed symmetric moves. It identifies the effective diffusion through a finite minimization over the joint values of bounded coordinates. The resulting reflected heat flow determines the leading worst-case total variation mixing time, including at accuracies tending to zero.

## Reading guide

- **Part I** presents the main theorems in Chapters 4–6 and applications to contingency tables, particle systems, balanced designs and network flows.
- **Part II** proves the geometric estimates, diffusion and mixing limits, and model-specific comparisons. The general limit argument begins in Chapter 28.
- **Appendices A–D** cover clock conventions, the triangle calculation, finite cell computations and proof dependencies.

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
