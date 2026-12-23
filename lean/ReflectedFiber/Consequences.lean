import ReflectedFiber.Consequences.Asymptotics
import ReflectedFiber.Consequences.Collapse
import ReflectedFiber.Consequences.Formulas
import ReflectedFiber.Consequences.NoCutoff
import ReflectedFiber.Consequences.Period
import ReflectedFiber.Consequences.Prescribed
import ReflectedFiber.Consequences.Prescribed.Midpoint
import ReflectedFiber.Consequences.Reflection
import ReflectedFiber.Consequences.Scaling

/-!
# The consequences of Chapter 6

`paper/consequences.tex` draws further conclusions from Theorems A, B and C. They are proved in
`ReflectedFiber/Consequences/` and collected here. Nothing is assumed in place of a missing proof.

| Lines | Statement | Proof | Here |
|---|---|---|---|
| 3-7 | nondegenerate formula, coordinate faces | 21 | `OnLimit.nondegenerate`, `.positive`, `.face` |
| 7 | covariance `2 C`, reflection in the direction `C n` | 28 | `OnLimit.covariance`, `.reflection`, `.conormal` |
| 10 | collapse to a point | 25 | `OnFamily.collapse`, `.collapse_path`, `varying_accuracy` |
| 18-22 | relaxation time, vanishing accuracy | 22 | `OnLimit.spectral` |
| 23 | no worst-case cutoff | 23 | `OnLimit.kernel` |
| 25 | prescribed starts, failure for small accuracies | 24 | `OnLimit.kernel`, `prescribed_fails` |
| 28 | affine right hand sides, every minimal period | 27 | `OnFamily.affine`, `period_realized` |
| 31 | change of scale | 26 | `OnLimit.scale`, `.body_scaling` |
| 33 | accumulation values | 26 | `OnFamily.accumulation` |

Not proved: line 28, last sentence, the second example, with a missing wedge of states.

Theorem C itself (lines 12-15) is in `ReflectedFiber.Main`, which is not imported here.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Consequences

open Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- The conclusions of Chapter 6 on a fixed limiting problem of positive dimension. The matrix, the
spectrum and the heat kernel are arbitrary; they exist by `exists_onLimit`. -/
structure OnLimit (S : ScalingLimit F) (Λ : BoundedLabels F) : Prop where
  /-- Lines 3-6: `C = p ∑ g gᵀ` if `V = ker A`. -/
  nondegenerate : NondegenerateFormula S Λ
  /-- Line 3: a strictly positive feasible point after scaling gives `V = ker A`. -/
  positive : PositivePoint F → ∀ v : E n, v ∈ S.V ↔ ∀ i, ∑ j, (D.A i j : ℝ) * v j = 0
  /-- Line 7: on a coordinate face only the moves inside the face enter. -/
  face : FaceFormula S Λ
  /-- Lines 18-22: `t_rel ~ L² / β` and `T_L(ε_L) ~ (L² / β) log (1 / ε_L)`, where `β = β 1` is the
  first positive eigenvalue. -/
  spectral : ∀ C β u, IsEffective S Λ C → Body.IsSpectrum S.body C β u →
    β 0 = 0 ∧ RelaxationLimit (F := F) (β 1) ∧ VanishingPrecision (F := F) (β 1)
  /-- Line 23, no worst-case cutoff, and line 25, prescribed starts at a fixed accuracy. -/
  kernel : ∀ C q, IsEffective S Λ C → Body.IsHeatKernel S.body C q →
    Contract.NoCutoff S q ∧ PrescribedStart S q
  /-- Line 7: away from the boundary the covariance of reflected diffusion per unit time is `2 C`. -/
  covariance : ∀ C q, IsEffective S Λ C → Body.IsHeatKernel S.body C q →
    ∀ (T : ℝ) (hT : 0 < T) (x : S.V) (Q : Measure C(Set.Icc 0 T, S.V)),
      Body.IsReflectedLaw S.body q hT.le x Q → x ∈ interior S.body → ∀ v w : S.V,
        Tendsto (fun t => cov[fun γ => ⟪Reflection.pos hT.le t γ, v⟫,
          fun γ => ⟪Reflection.pos hT.le t γ, w⟫; Q] / t) (𝓝[>] 0) (𝓝 (2 * ⟪C v, w⟫))
  /-- Line 7: at a smooth face with inward unit normal `ν`, the mean displacement of reflected
  diffusion has the limiting direction `C ν`, which points inwards. -/
  reflection : ∀ C q, IsEffective S Λ C → Body.IsHeatKernel S.body C q →
    ∀ (T : ℝ) (hT : 0 < T) (x ν : S.V) (Q : Measure C(Set.Icc 0 T, S.V)),
      Body.IsReflectedLaw S.body q hT.le x Q → Reflection.IsSmoothFace S.body x ν →
        0 < ⟪ν, C ν⟫ ∧
        Tendsto (fun t => ‖∫ γ, (Reflection.pos hT.le t γ - x) ∂Q‖⁻¹ •
          ∫ γ, (Reflection.pos hT.le t γ - x) ∂Q) (𝓝[>] 0) (𝓝 (‖C ν‖⁻¹ • C ν))
  /-- Line 7, for functions smooth up to the boundary: the weak equation gives the classical one and
  `∂_{C ν} u = 0` on smooth faces. -/
  conormal : ∀ C, IsEffective S Λ C → ∀ u g : S.V → ℝ, ContDiff ℝ ∞ u → ContinuousOn g S.body →
    (∀ v Gv, Body.HasWeakGrad S.body v Gv →
      Body.form S.body C (∇ u) Gv = -∫ x, g x * v x ∂Body.vol S.body) →
    (∀ x ∈ S.body, Reflection.generator C u x = g x) ∧
      ∀ x ν, Reflection.IsSmoothFace S.body x ν → fderiv ℝ u x (C ν) = 0
  /-- Line 31: a proportional scale replaces `K` by `a⁻¹ K` and keeps the base points and `V`. -/
  scale : ScaleChange S
  /-- Line 31: with the same coefficients, times are divided by `a²` and eigenvalues multiplied by
  `a²`. `Scaling.rescaled_problem` identifies the matrix of the rescaled family. -/
  body_scaling : ∀ C, IsEffective S Λ C → BodyScaling S.body C

/-- **Chapter 6 on a fixed limiting problem**, for all data of Chapter 4. -/
theorem onLimit (S : ScalingLimit F) (Λ : BoundedLabels F) : OnLimit S Λ where
  nondegenerate := nondegenerateFormula S Λ
  positive := mem_V_iff_of_positive S
  face := faceFormula S Λ
  spectral _ _ _ hC hs :=
    ⟨(first_positive S Λ hC hs).1, relaxationLimit S Λ hC hs, vanishingPrecision S Λ hC hs⟩
  kernel _ _ hC hq := ⟨NoCutoff.noCutoff hC hq, Prescribed.prescribedStart S Λ hC hq⟩
  covariance _ _ hC hq _ hT _ _ hQ hx v w := law_covariance hC hq hT hQ hx v w
  reflection _ _ hC hq _ hT _ ν _ hQ h :=
    ⟨((process hC hq).2.2 _ ν h).1, law_direction hC hq hT hQ h⟩
  conormal _ hC _ _ hu hg h := weak_conormal hC hu hg h
  scale := Scaling.scaleChange S
  body_scaling _ hC := Scaling.bodyScaling_body S hC.toIsPosDef

/-- One matrix, spectrum and heat kernel with all asymptotic conclusions, so `OnLimit` is not
vacuous. -/
theorem exists_onLimit (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ C β u q, IsEffective S Λ C ∧ Body.IsSpectrum S.body C β u ∧ Body.IsHeatKernel S.body C q ∧
      β 0 = 0 ∧ RelaxationLimit (F := F) (β 1) ∧ VanishingPrecision (F := F) (β 1) ∧
      Contract.NoCutoff S q ∧ PrescribedStart S q := by
  obtain ⟨C, β, u, hC, hs, h0, h1, h2⟩ := exists_asymptotics S Λ
  obtain ⟨q, hq, -⟩ := exists_logMixing S Λ hC hs
  exact ⟨C, β, u, q, hC, hs, hq, h0, h1, h2, (onLimit S Λ).kernel C q hC hq⟩

/-- Line 25: for a prescribed start, relative convergence over arbitrarily small accuracies fails on
an interval, although `PrescribedStart` holds for the same data. -/
theorem prescribed_fails : ∃ (D : MoveData 1 2) (F : FiberFamily D) (S : ScalingLimit F)
    (Λ : BoundedLabels F) (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ),
    IsEffective S Λ C ∧ Body.IsHeatKernel S.body C q ∧ PrescribedStart S q ∧
      ¬ Prescribed.PrescribedPrecision S q :=
  Prescribed.exists_counterexample

/-- The conclusions of Chapter 6 on a family of fibers. No limiting problem is given. -/
structure OnFamily (F : FiberFamily D) : Prop where
  /-- Line 10: if the fibers collapse to a point, then `T_L(ε) = o(L²)` at every fixed `ε > 0`. -/
  collapse : PointCollapse F
  /-- Line 10: for `K = {0}` the law of every projected path is the point mass at a constant path. -/
  collapse_path : ∀ (base : ∀ k, F.State k) (k : ℕ) (T : ℝ) (z : F.State k),
    Collapse.projLaw F k T (fun w => nearestPoint {(0 : E n)}
      ((F.scale k : ℝ)⁻¹ • (toE w.1 - toE (base k).1))) z =
        MeasureTheory.Measure.dirac (ContinuousMap.const _ 0)
  /-- Line 28: for `b_L = L b + c` a common denominator of the vertices is a period of the positive
  leading coefficient, and total unimodularity gives a single limit. -/
  affine : AffinePeriod F
  /-- Line 33: in the scale of the largest coordinate range, every accumulation value of the
  normalized mixing time comes from a limiting problem of Theorem A. -/
  accumulation : AccumulationValues F

/-- **Chapter 6 on a family of fibers**, without further hypotheses. -/
theorem onFamily (F : FiberFamily D) : OnFamily F where
  collapse := Collapse.pointCollapse F
  collapse_path := Collapse.projLaw_eq_dirac F
  affine := Period.affinePeriod F
  accumulation := Scaling.accumulationValues F

/-- Line 10: on the intervals of width `⌊√L⌋` the scaled mixing time tends to zero at every fixed
accuracy, but `T_L(exp (-L))` is of order `L²`. -/
theorem varying_accuracy :
    (∀ ε > 0, Tendsto (fun k => (Collapse.sqrtFamily.mixTime k ε : ℝ) /
      (Collapse.sqrtFamily.scale k : ℝ) ^ 2) atTop (𝓝 0)) ∧
    (fun k => (Collapse.sqrtFamily.mixTime k (Real.exp (-(Collapse.sqrtFamily.scale k : ℝ))) : ℝ))
      =Θ[atTop] fun k => (Collapse.sqrtFamily.scale k : ℝ) ^ 2 :=
  ⟨Collapse.varying_accuracy.1, Collapse.mixTime_sqrtFamily_isTheta⟩

/-- Line 28, converse: four variables realize every minimal period `d ≥ 2`, with two values. -/
theorem period_realized : PeriodRealized := Period.periodRealized

end ReflectedFiber.Consequences
