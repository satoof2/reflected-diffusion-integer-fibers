import ReflectedFiber.Applications.GeometryExamples.Slack
import ReflectedFiber.Applications.GeometryExamples.Corner
import ReflectedFiber.Applications.GeometryExamples.Spike

/-!
# Three illustrations of the geometric chapters

Independent checks of three examples in the paper. None of them is used in the main theorems.

1. `GeometryExamples.Slack` (`paper/geometry.tex`, Chapter 20, "When a move needs slack"): the moves
   `2 (1, -1)` and `3 (1, -1)`. The unit displacement needs exactly two units of extra slack above
   the smallest feasible start, and common slack may not be subtracted from the endpoints of a path.
2. `GeometryExamples.Corner` (`paper/geometry.tex`, Chapter 22, "A thin rectangular example"): the
   exact volume of the maximum-norm ball at a corner of an `h × n` rectangle, doubling with the
   constant `4`, and the failure of a lower bound by the area that is uniform in `h / n`.
3. `GeometryExamples.Spike` (`paper/structure.tex`, Chapter 29, "Why counting alone is
   insufficient"): the function `√(L + 1)` at the endpoint of a path has norm one, converges weakly
   to zero, and has accelerated energy `p L²`.
-/
