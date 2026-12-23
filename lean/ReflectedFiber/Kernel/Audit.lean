import ReflectedFiber.Kernel

/-! Types and axioms of the public theorems of Kernel. -/

#check @ReflectedFiber.Kernel.space_modulus
#check @ReflectedFiber.Kernel.time_step
#check @ReflectedFiber.Kernel.time_modulus
#check @ReflectedFiber.Kernel.kernel_extraction
#check @ReflectedFiber.Kernel.kernel_identification
#check @ReflectedFiber.Kernel.density_sub_one_le
#check @ReflectedFiber.Kernel.body_kernel_tail
#check @ReflectedFiber.Kernel.kernelLimit_of_compact
#check @ReflectedFiber.Kernel.compact_limit
#check @ReflectedFiber.Kernel.kernelLimit_of_semigroupLimit
#check @ReflectedFiber.Kernel.kernelLimit

#print axioms ReflectedFiber.Kernel.abs_pow_sub_le
#print axioms ReflectedFiber.Kernel.extract_uniformly
#print axioms ReflectedFiber.Kernel.space_modulus
#print axioms ReflectedFiber.Kernel.time_step
#print axioms ReflectedFiber.Kernel.time_modulus
#print axioms ReflectedFiber.Kernel.kernel_extraction
#print axioms ReflectedFiber.Kernel.eqOn_of_integral_eq
#print axioms ReflectedFiber.Kernel.mulVec_eq_average
#print axioms ReflectedFiber.Kernel.kernel_identification
#print axioms ReflectedFiber.Kernel.density_sub_one_le
#print axioms ReflectedFiber.Kernel.body_kernel_tail
#print axioms ReflectedFiber.Kernel.kernelLimit_of_compact
#print axioms ReflectedFiber.Kernel.compact_limit
#print axioms ReflectedFiber.Kernel.kernelLimit_of_semigroupLimit
#print axioms ReflectedFiber.Kernel.kernelLimit

/-- The statement required by `Main.Inputs.kernel`, with no further hypotheses. -/
example {m n : ℕ} {D : ReflectedFiber.MoveData m n} {F : ReflectedFiber.FiberFamily D}
    (S : ReflectedFiber.ScalingLimit F) (Λ : ReflectedFiber.BoundedLabels F)
    (C : S.V →L[ℝ] S.V) (hC : ReflectedFiber.IsEffective S Λ C) :
    ∀ q, ReflectedFiber.Body.IsHeatKernel S.body C q → ReflectedFiber.KernelLimit S q :=
  fun _ h => ReflectedFiber.Kernel.kernelLimit S Λ hC h
