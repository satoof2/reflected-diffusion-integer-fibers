# Lean verification

[Paper](../paper/main.pdf) · [Statement-by-statement coverage](THEOREMS.md) · [Proofs of A–C](ReflectedFiber/Main.lean)

## Choose what to check

Run one of the following commands from the repository root. Each builds the selected modules and then checks their axiom dependencies.

| Command | Scope |
| --- | --- |
| `lean/scripts/check.sh main` | [Theorems A–C](ReflectedFiber/Main.lean) and their [statement tests](ReflectedFiber/Test/Main.lean). |
| `lean/scripts/check.sh consequences` | The results collected in [Consequences.lean](ReflectedFiber/Consequences.lean) and their [tests](ReflectedFiber/Test/Consequences.lean). See the [index](THEOREMS.md) for individual results outside this collection. |
| `lean/scripts/check.sh all` | Every module under `lean/ReflectedFiber/`, including tests and lemmas unused by the two entry points. This is also the default when no argument is given. |

The [CI workflow](../.github/workflows/lean.yml) runs the full check and checks for changes to the toolchain and manifest. A local run of `main` can succeed while an unrelated module still fails.

Use Linux or macOS with Bash, Git, Python 3 and [elan](https://github.com/leanprover/elan) on your path. The first build needs network access to fetch the toolchain and dependencies. Allow at least 10 GB of free disk space, since the unpacked toolchain takes about 3 GB and the packages about 5.5 GB on macOS. With both already in place, `main` compiled its 104 modules (79 here and 25 in FiberMix) in 27 minutes on a busy Apple M4 with 16 GB of memory. The [Lake wrapper](scripts/lake) shares packages across checkouts with the same manifest and allows two compiler processes by default. Run `lean/scripts/lake --status` to see the queue. To isolate the wrapper's state from other projects, set `LEANQ_HOME` to the absolute path of a fresh directory before the first build. A relative path breaks the link to the shared packages.

[lean-toolchain](lean-toolchain) selects Lean 4.36.0. [lakefile.toml](lakefile.toml) pins mathlib and [FiberMix](https://github.com/satoof2/sharp-mixing-integer-fibers/tree/570a7f578ebf017430eb04441687193e3f0c3b37/lean), which supplies Gaussian heat-kernel estimates through the [reuse modules](ReflectedFiber/Reuse/). Keep [lake-manifest.json](lake-manifest.json) unchanged to reproduce the dependency versions.

## Read the main theorem

```lean
import ReflectedFiber.Main

#check ReflectedFiber.Main.theoremA
#check ReflectedFiber.Main.theoremB
#check ReflectedFiber.Main.theoremC
example : ReflectedFiber.MainTheorem := ReflectedFiber.Main.mainTheorem
#print axioms ReflectedFiber.Main.mainTheorem
```

Start with the walk and fiber data in [Core.lean](ReflectedFiber/Core.lean). The [contracts](ReflectedFiber/Contracts.lean) define the propositions. The [proof](ReflectedFiber/Main.lean) produces a subsequence and proves all three conclusions for every choice of bounded-coordinate data satisfying the stated conditions. In particular, the heat-kernel and spectral limits are proved internally. The [tests](ReflectedFiber/Test/Main.lean) check that the joint statement can be used without supplying those limits.

## Use a consequence or add an application

The general theory and applications share one Lean package. Keep imports pointing toward the general results so readers can build A–C independently. For example, to inspect the no-cutoff result alone, run `scripts/lake build ReflectedFiber.Consequences.NoCutoff` from `lean/` and use the following import.

```lean
import ReflectedFiber.Consequences.NoCutoff

#check ReflectedFiber.NoCutoff.noCutoff
```

Keep model-specific proofs in separate modules under `ReflectedFiber/Applications/` as they are added. Each should establish the hypotheses for its model, import only the general results it uses and provide a test of its final statement. Record the paper reference and any remaining assumptions in the [theorem index](THEOREMS.md). Keep `Main` independent of both `Consequences` and `Applications`.

## Interpret a successful check

The [audit](scripts/AxiomAudit.lean) follows dependencies of declarations in the selected modules, including private declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A proof depending on `sorryAx` fails the audit. The full check also examines declarations outside the dependency chain of the main theorems.

The check reads the files in the checkout, including uncommitted changes. When reporting a result, give the output of `git rev-parse HEAD` and `git status --short -- lean` along with the command and its exit code. The hash alone identifies the checked files only when the second output is empty.

A passing check establishes the Lean statements. To compare their hypotheses and conclusions with the paper, use Appendix D.4 and the theorem index. Even the full check only covers code present in this checkout. The [Python calculations](../README.md#reproduce-the-calculations) and the analytic error bounds of Appendix B are separate.
