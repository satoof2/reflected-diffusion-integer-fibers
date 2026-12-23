import ReflectedFiber.Reuse.FiberGeometry
import FiberMix.HeatBridge

/-!
# FiberMix heat kernel estimates next to `Core`

Entry point for the two-sided Gaussian estimate `FiberMix.heatBound` (commit `570a7f57`). This file
only imports; it adds no declarations. It is separate from `ReflectedFiber.Reuse.FiberGeometry`
because the heat kernel files are much larger. Like that file it is not a module, so its importers
cannot use the `module` header.
-/
