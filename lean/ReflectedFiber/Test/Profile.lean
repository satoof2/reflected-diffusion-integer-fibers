module

public import ReflectedFiber.Profile
import ReflectedFiber.Columns

/-!
# `Profile` against `Contracts`

The arguments of `ReflectedFiber.Profile` are supplied by the propositions of Neumann and Kernel, and
the conclusions hold for *every* heat kernel, as Theorem B requires.
-/

public section

open MeasureTheory Set

namespace ReflectedFiber.Test.Profile

open Body Contract

/-- The kernel properties do not depend on the values that `IsHeatKernel` leaves free. -/
theorem kernelProperties_congr {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {K : Set V} (hK : IsCompact K)
    {q q' : ℝ → V → V → ℝ} (e : ∀ t > 0, ∀ x ∈ K, ∀ y ∈ K, q t x y = q' t x y)
    (h : KernelProperties K q) : KernelProperties K q' where
  symm t ht x hx y hy := by rw [← e t ht x hx y hy, ← e t ht y hy x hx, h.symm t ht x hx y hy]
  pos t ht x hx y hy := by rw [← e t ht x hx y hy]; exact h.pos t ht x hx y hy
  mass t ht x hx := by
    rw [← h.mass t ht x hx]
    exact integral_congr_ae ((ae_mem_vol hK).mono fun y hy => (e t ht x hx y hy).symm)
  comp s hs t ht x hx y hy := by
    rw [← e _ (add_pos hs ht) x hx y hy, ← h.comp s hs t ht x hx y hy]
    refine integral_congr_ae ((ae_mem_vol hK).mono fun w hw => ?_)
    simp only [e s hs x hx w hw, e t ht w hw y hy]

/-- Neumann and Kernel imply the conclusions of Profile for every heat kernel. -/
theorem all_kernels {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    {C : S.V →L[ℝ] S.V} (hC : IsPosDef C) (h10 : NeumannTheory S.body C)
    (h14 : ∀ q, IsHeatKernel S.body C q → KernelLimit S q) :
    ∀ q, IsHeatKernel S.body C q →
      StrictProfile S.body q ∧ ProfileLimit S q ∧ FixedPrecision S q := by
  intro q hq
  have hc := ReflectedFiber.Profile.convex_body S
  have hi := ReflectedFiber.Columns.interior_nonempty S
  obtain ⟨-, -, -, -, q', hq', hp'⟩ :=
    h10 (ReflectedFiber.Profile.nontrivial_V S) S.isCompact_body hc hi hC
  have hp := kernelProperties_congr S.isCompact_body
    (fun t ht x hx y hy => hq'.eq S.isCompact_body hc hi hC hq ht hx hy) hp'
  exact ⟨ReflectedFiber.Profile.strictProfile_body hq hp,
    ReflectedFiber.Profile.profileLimit hq hp (h14 q hq),
    ReflectedFiber.Profile.fixedPrecision hq hp (h14 q hq)⟩

end ReflectedFiber.Test.Profile
