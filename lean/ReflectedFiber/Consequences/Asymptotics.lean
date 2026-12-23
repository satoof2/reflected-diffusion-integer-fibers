import ReflectedFiber.Cell
import ReflectedFiber.Kernel
import ReflectedFiber.NeumannTheory
import ReflectedFiber.Precision
import ReflectedFiber.Spectrum.Eigenvalues

/-!
# Relaxation time and vanishing accuracy

"What the spectral statement measures" in `paper/consequences.tex`. For the effective matrix `C` of
Theorem A and every spectrum `(β, u)` of the limiting problem, `β 1` is the first positive
eigenvalue and

* `relaxationLimit`: `t_rel ~ L² / β 1`,
* `vanishingPrecision`: `T_L(ε_L) ~ (L² / β 1) log (1 / ε_L)` for every positive sequence `ε_L → 0`,
  with no condition on its speed or monotonicity.

The only hypotheses are the data of Chapter 4, `IsEffective` and `Body.IsSpectrum`. The matrix and
the spectrum exist, see `exists_asymptotics`. The heat kernel is constructed inside the proof.

This file does not import `ReflectedFiber.Main`. It is not a `module` because
`ReflectedFiber.Kernel` is not one.
-/

open Filter Topology

namespace ReflectedFiber.Consequences

open Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- `Contract.relaxTime` is `1 / (1 - λ₂)`, where `λ₂` is the second largest eigenvalue of `P_L`
with multiplicity (index `1` when counting from zero). -/
theorem relaxTime_eq {k : ℕ} (h : 1 < F.card k) :
    relaxTime F k = 1 / (1 - (D.P_isHermitian (F.rhs k)).eigenvalues₀ ⟨1, h⟩) := by
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (F.scale_cast_pos k).ne'
  rw [relaxTime, FiberFamily.eigenvalue, dite_eq_left h, div_mul_eq_div_div, div_self hL]

variable (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V} {β : ℕ → ℝ}
  {u : ℕ → S.V → ℝ}

/-- `β 1` is the first positive eigenvalue: `β 0 = 0 < β 1`. -/
theorem first_positive (hC : IsEffective S Λ C) (hs : Body.IsSpectrum S.body C β u) :
    β 0 = 0 ∧ 0 < β 1 :=
  ⟨Neumann.isSpectrum_zero hC.toIsPosDef S.isCompact_body (Columns.interior_nonempty S) hs,
    (Spectrum.first_eigenvalue S Λ hC hs).1⟩

/-- **Relaxation time**, `t_rel ~ L² / β 1`, with `0 < β 1`. -/
theorem relaxationLimit (hC : IsEffective S Λ C) (hs : Body.IsSpectrum S.body C β u) :
    RelaxationLimit (F := F) (β 1) :=
  have h := Spectrum.first_eigenvalue S Λ hC hs
  Precision.relaxationLimit h.1 h.2

/-- The logarithmic expansions of both mixing times, for a heat kernel of the limiting problem. -/
theorem exists_logMixing (hC : IsEffective S Λ C) (hs : Body.IsSpectrum S.body C β u) :
    ∃ q, Body.IsHeatKernel S.body C q ∧ LogMixing S q (β 1) := by
  obtain ⟨q, hq, hp⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef
  exact ⟨q, hq, Precision.logMixing hC.toIsPosDef hq hp (Kernel.kernelLimit S Λ hC hq) hs
    (Spectrum.first_eigenvalue S Λ hC hs).2⟩

/-- **Vanishing accuracy**, `T_L(ε_L) ~ (L² / β 1) log (1 / ε_L)` for every positive sequence
`ε_L → 0`, with `0 < β 1`. -/
theorem vanishingPrecision (hC : IsEffective S Λ C) (hs : Body.IsSpectrum S.body C β u) :
    VanishingPrecision (F := F) (β 1) :=
  have ⟨_, _, hl⟩ := exists_logMixing S Λ hC hs
  Precision.vanishingPrecision hl

/-- The matrix of Theorem A and a spectrum exist, so the two asymptotic formulas are not vacuous. -/
theorem exists_asymptotics : ∃ C β u, IsEffective S Λ C ∧ Body.IsSpectrum S.body C β u ∧
    β 0 = 0 ∧ RelaxationLimit (F := F) (β 1) ∧ VanishingPrecision (F := F) (β 1) := by
  have := Profile.nontrivial_V S
  obtain ⟨C, hC, -⟩ := Cell.theoremA S Λ
  obtain ⟨β, u, hs⟩ := Neumann.exists_isSpectrum hC.toIsPosDef S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S)
  exact ⟨C, β, u, hC, hs, (first_positive S Λ hC hs).1, relaxationLimit S Λ hC hs,
    vanishingPrecision S Λ hC hs⟩

end ReflectedFiber.Consequences
