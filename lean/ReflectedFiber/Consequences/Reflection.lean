module

public import ReflectedFiber.Consequences.Reflection.Coord
public import ReflectedFiber.Consequences.Reflection.Conormal
public import ReflectedFiber.Consequences.Reflection.Law
import ReflectedFiber.NeumannKernel.Existence
import ReflectedFiber.Profile

/-!
# Covariance in the interior and reflection at a smooth face

Chapter 6 (`paper/consequences.tex`, "The nondegenerate formula"): "In either situation the
covariance per unit time away from the boundary is `2C`. Inward reflection at a smooth face with
inward unit normal `n` is in direction `Cn`. At the intersections of faces the weak formulation in
Chapter 5 specifies the process."

## Conventions

* The body `S.body` lies in `V = span K`; interior, normals and gradients are those of `V`.
* `n` is the unit normal pointing **into** the body: near the face `K = {y | 0 ≤ ⟪n, y - x₀⟫}`.
* The time `t` is that of the kernel of `div (C ∇)`, i.e. `t L²` proposals of the walk. The generator
  has no factor `1 / 2`, hence the factor `2` in the covariance.
* A smooth face is a point of the boundary near which the body is a half-space. Intersections of
  faces are excluded; there only the weak formulation (`Body.IsHeatKernel`) is used.

## Statements about the process

`process` holds for the matrix of Theorem A and every heat kernel of the limiting problem (both exist
by Theorems A and B), with no further hypothesis. It is stated for the transition density.
`law_covariance` and `law_direction` are the same statements for the law on path space in Theorem C.
The direction of reflection is the limiting direction, as `t ↓ 0`, of the mean
displacement from a point of the face. A decomposition of the paths into a martingale and a boundary
local time is neither used nor proved.

## Statements about functions

`weak_conormal` says what the weak equation means for a function which is smooth up to the boundary:
the classical equation and `∂_{C n} u = 0` on smooth faces. `conormal_iff` in `Reflection.Conormal` is
the equivalence near one face. This is a computation with classical derivatives. It does not assert
that the heat flow or an eigenfunction is smooth up to the boundary.

## Concrete faces and matrices

`isSmoothFace_coord`: a point of the body where exactly one coordinate constraint `z_i ≥ 0` is active
lies on a smooth face, and `n` is the normalized projection of the `i`-th unit vector to `V`.
`coe_apply_nondegenerate`, `coe_apply_face`: `C v = p ∑ ⟪v, g⟫ g` in the two situations of the paper,
so both the covariance and the direction of reflection are explicit.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Reflection
open scoped ContDiff Gradient RealInnerProductSpace

namespace ReflectedFiber.Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ}

theorem kernelProperties (hC : IsEffective S Λ C) (hq : Body.IsHeatKernel S.body C q) :
    Contract.KernelProperties S.body q :=
  NeumannKernel.kernelProperties_heatKernel S.isCompact_body (Profile.convex_body S)
    (interior_nonempty S) hC.toIsPosDef hq

/-! ### The process -/

/-- **Covariance `2 C` in the interior and reflection in the direction `C n`**, for the transition
density of the limiting process.

1. From an interior point the second moments of the displacement per unit time tend to `2 C`.
2. From an interior point the mean displacement is `o(t)`.
3. From a point of a smooth face with inward unit normal `n`, the inward component of the mean
   displacement divided by `t` tends to `+∞`, and the direction of the mean displacement tends to
   that of `C n`. Moreover `C n` points inwards. -/
theorem process (hC : IsEffective S Λ C) (hq : Body.IsHeatKernel S.body C q) :
    (∀ x ∈ interior S.body, ∀ v w : S.V,
      Tendsto (fun t => (∫ y, q t x y * (⟪y - x, v⟫ * ⟪y - x, w⟫) ∂Body.vol S.body) / t) (𝓝[>] 0)
        (𝓝 (2 * ⟪C v, w⟫))) ∧
    (∀ x ∈ interior S.body, Tendsto (fun t => t⁻¹ • mean S.body q t x) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ x₀ ν, IsSmoothFace S.body x₀ ν → 0 < ⟪ν, C ν⟫ ∧
      Tendsto (fun t => ⟪ν, mean S.body q t x₀⟫ / t) (𝓝[>] 0) atTop ∧
      Tendsto (fun t => ‖mean S.body q t x₀‖⁻¹ • mean S.body q t x₀) (𝓝[>] 0)
        (𝓝 (‖C ν‖⁻¹ • C ν)) := by
  have hp := kernelProperties hC hq
  have hK := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := interior_nonempty S
  have hC := hC.toIsPosDef
  exact ⟨fun x hx v w => tendsto_secondMoment hK hc hC hq hp hx v w,
    fun x hx => tendsto_mean_interior hK hc hC hq hp hx, fun x₀ ν h => ⟨h.conormal_pos hC,
      tendsto_normal_atTop hK hc hi hC hq hp h, tendsto_direction hK hc hi hC hq hp h⟩⟩

section Law

variable {T : ℝ} {x : S.V} {Q : Measure C(Set.Icc 0 T, S.V)}

/-- **The covariance per unit time of the reflected diffusion away from the boundary is `2 C`.** -/
theorem law_covariance (hC : IsEffective S Λ C) (hq : Body.IsHeatKernel S.body C q) (hT : 0 < T)
    (hQ : Body.IsReflectedLaw S.body q hT.le x Q) (hx : x ∈ interior S.body) (v w : S.V) :
    Tendsto (fun t => cov[fun γ => ⟪pos hT.le t γ, v⟫, fun γ => ⟪pos hT.le t γ, w⟫; Q] / t) (𝓝[>] 0)
      (𝓝 (2 * ⟪C v, w⟫)) :=
  tendsto_covariance S.isCompact_body (Profile.convex_body S) hC.toIsPosDef hq
    (kernelProperties hC hq) hx hT hQ v w

/-- **The reflected diffusion is pushed in the direction `C n` at a smooth face.** -/
theorem law_direction (hC : IsEffective S Λ C) (hq : Body.IsHeatKernel S.body C q) (hT : 0 < T)
    (hQ : Body.IsReflectedLaw S.body q hT.le x Q) {ν : S.V} (h : IsSmoothFace S.body x ν) :
    Tendsto (fun t => ‖∫ γ, (pos hT.le t γ - x) ∂Q‖⁻¹ • ∫ γ, (pos hT.le t γ - x) ∂Q) (𝓝[>] 0)
      (𝓝 (‖C ν‖⁻¹ • C ν)) :=
  tendsto_displacement_direction S.isCompact_body (Profile.convex_body S) (interior_nonempty S)
    hC.toIsPosDef hq (kernelProperties hC hq) h hT hQ

end Law

/-! ### Functions smooth up to the boundary -/

/-- The weak equation for a function `u` smooth up to the boundary: the classical equation on the
body, and the conormal condition `∂_{C n} u = 0` at smooth faces. -/
theorem weak_conormal (hC : IsEffective S Λ C) {u g : S.V → ℝ} (hu : ContDiff ℝ ∞ u)
    (hg : ContinuousOn g S.body) (h : ∀ v Gv, Body.HasWeakGrad S.body v Gv →
      Body.form S.body C (∇ u) Gv = -∫ x, g x * v x ∂Body.vol S.body) :
    (∀ x ∈ S.body, generator C u x = g x) ∧
      ∀ x₀ ν, IsSmoothFace S.body x₀ ν → fderiv ℝ u x₀ (C ν) = 0 :=
  conormal_of_weak S.isCompact_body (Profile.convex_body S) (interior_nonempty S) hC.toIsPosDef hu
    hg h

end ReflectedFiber.Consequences
