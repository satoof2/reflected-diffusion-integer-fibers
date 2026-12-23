import ReflectedFiber.Core
import FiberMix.Geometry

/-!
# FiberMix geometry next to `Core`

Entry point for the discrete geometry of FiberMix (commit `570a7f57`): distances, volume and the
local Poincaré inequality. This file only imports; it adds no declarations.

FiberMix files are not modules. A file with the `module` header cannot import this file, nor any
file that imports it. `ReflectedFiber.Core` stays a module. The heat kernel estimates are in
`ReflectedFiber.Reuse.FiberHeat`.
-/
