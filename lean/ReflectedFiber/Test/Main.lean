import ReflectedFiber.Main

open ReflectedFiber.Main

#check theoremA
#check theoremB
#check theoremC
#check mainTheorem
#check inputs
#print axioms ReflectedFiber.Cell.subsequenceExists
#print axioms theoremA
#print axioms theoremB
#print axioms theoremC
#print axioms mainTheorem
#print axioms inputs

open ReflectedFiber

-- The statements hold with no arguments beyond the data of Chapter 4.
example : MainTheorem := mainTheorem

example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
    (Λ : BoundedLabels F) : TheoremA S Λ ∧ TheoremB S Λ ∧ TheoremC S Λ :=
  ⟨theoremA S Λ, theoremB S Λ, theoremC S Λ⟩

-- Check that the path conclusion applies to witnesses obtained from A and B.
example {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}
    (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ C q, IsEffective S Λ C ∧ Body.IsHeatKernel S.body C q ∧ PathLimit S q := by
  obtain ⟨C, hC, -⟩ := theoremA S Λ
  obtain ⟨⟨q, hq⟩, -⟩ := theoremB S Λ C hC
  exact ⟨C, q, hC, hq, (theoremC S Λ C hC).2 q hq⟩
