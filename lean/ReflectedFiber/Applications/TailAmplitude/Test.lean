import ReflectedFiber.Applications.TailAmplitude
import ReflectedFiber.NeumannTheory
import ReflectedFiber.Test.Cell

/-!
# Checks for `Applications.TailAmplitude`

The statements are written out without `leadKernel`, `amplitude` and `IsNext`, and applied to the
data of Chapter 4 with no further hypotheses. The interval `x + y = L` is an instance.
-/

open Filter MeasureTheory Set Topology

namespace ReflectedFiber.TailAmplitude.Check

open Body Contract

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} {C : V →L[ℝ] V} {q : ℝ → V → V → ℝ}
  {β : ℕ → ℝ} {u : ℕ → V → ℝ}

/-- The expansion, the attained maximum, its sign and the limit, for every heat kernel, every
complete system of eigenfunctions and the least eigenvalue `b` above `β 1`. -/
example (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hC : IsPosDef C)
    (h : IsHeatKernel K C q) (hs : IsSpectrum K C β u) {b : ℝ} (hb : b ∈ range β) (hb1 : β 1 < b)
    (hmin : ∀ i, β 1 < β i → b ≤ β i) :
    ∃ J : V → V → ℝ, (∀ x y, J x y = ∑ᶠ (i : ℕ) (_ : β i = β 1), u i x * u i y) ∧
      (∃ B, ∀ t, 2 ≤ t → ∀ x ∈ K, ∀ y ∈ K,
        |q t x y - 1 - Real.exp (-(β 1 * t)) * J x y| ≤ B * Real.exp (-(b * (t - 2)))) ∧
      ∃ a > 0, IsGreatest ((fun x => 1 / 2 * ∫ y, |J x y| ∂vol K) '' K) a ∧
        Tendsto (fun t => Real.exp (β 1 * t) * worstTV K q t) atTop (𝓝 a) := by
  obtain ⟨B, -, hB⟩ := tail_expansion hK hc hi hC h hs
    ⟨⟨hb, hb1⟩, by rintro _ ⟨⟨i, rfl⟩, h1⟩; exact hmin i h1⟩
  obtain ⟨x, hx, hxe, hle⟩ := exists_isMaxOn_amplitude hK hi hs
  exact ⟨leadKernel β u, fun _ _ => rfl, ⟨B, hB⟩, _, amplitude_pos hK hi hs,
    ⟨⟨x, hx, hxe⟩, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩, tendsto_worstTV hK hc hi hC h hs⟩

/-- `J` is the kernel of the orthogonal projection: it fixes the span of the eigenfunctions of
`β 1`, annihilates the other eigenfunctions, and its trace is the multiplicity, at least one. -/
example (hK : IsCompact K) (hi : (interior K).Nonempty) (hs : IsSpectrum K C β u) :
    (∀ x j, β j = β 1 → ∫ y, leadKernel β u x y * u j y ∂vol K = u j x) ∧
      (∀ x j, β j ≠ β 1 → ∫ y, leadKernel β u x y * u j y ∂vol K = 0) ∧
      ∫ x, leadKernel β u x x ∂vol K = (leadModes hs).card ∧ 0 < (leadModes hs).card :=
  ⟨fun x j hj => by rw [integral_leadKernel_mul hK hi hs, ite_eq_left hj],
    fun x j hj => by rw [integral_leadKernel_mul hK hi hs, ite_eq_right hj],
    integral_leadKernel_diag hK hi hs, Finset.card_pos.2 ⟨1, (mem_leadModes hs).2 rfl⟩⟩

end General

section Chapter4

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} (S : ScalingLimit F)
  (Λ : BoundedLabels F)

/-- The matrix of Theorem A and any heat kernel for it. -/
example {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} (hC : IsEffective S Λ C)
    (h : IsHeatKernel S.body C q) : ∃ β u, IsSpectrum S.body C β u ∧ 0 < β 1 ∧
      0 < amplitude S.body (leadKernel β u) ∧
      Tendsto (fun t => Real.exp (β 1 * t) * worstTV S.body q t) atTop
        (𝓝 (amplitude S.body (leadKernel β u))) := by
  have := Profile.nontrivial_V S
  have hK := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨-, -, -, ⟨β, u, hs⟩, -⟩ := Neumann.theory S.body C this hK hc hi hC.toIsPosDef
  exact ⟨β, u, hs, beta_one_pos hK hc hi hC.toIsPosDef h hs, amplitude_pos hK hi hs,
    tendsto_worstTV hK hc hi hC.toIsPosDef h hs⟩

/-- The discrete projection kernels of Theorem C, for a window isolating `β 1`, converge to the
same `J`. This is a statement about the projections only, not about their decay in time. -/
example {C : S.V →L[ℝ] S.V} {q : ℝ → S.V → S.V → ℝ} (hC : IsPosDef C)
    (h : IsHeatKernel S.body C q) {β : ℕ → ℝ} {u : ℕ → S.V → ℝ} (hs : IsSpectrum S.body C β u)
    (hl : ClusterLimit S β u) {a c b : ℝ} (hb : IsNext β b) (ha0 : 0 < a) (ha : a < β 1)
    (hc1 : β 1 < c) (hcb : c < b) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z w : F.State k,
      |F.clusterKernel k a c z w - leadKernel β u (S.pos k z) (S.pos k w)| < ε := by
  have hK := S.isCompact_body
  have hc := Profile.convex_body S
  have hi := Columns.interior_nonempty S
  obtain ⟨z, hz⟩ := hi.mono interior_subset
  have h0 := (zero_mode hK hc hi hC h hs hz hz).1
  have hne (i : ℕ) : β i ≠ a ∧ β i ≠ c := by
    rcases index_cases hs hb i with rfl | h2 | h2
    · rw [h0]; exact ⟨ha0.ne, by linarith⟩
    · rw [h2]; exact ⟨ha.ne', hc1.ne⟩
    · exact ⟨by linarith, by linarith⟩
  intro ε hε
  filter_upwards [hl a c hne ε hε] with k hk z w
  rw [← clusterKernel_eq_leadKernel hK hc hi hC h hs hb ha0.le ha hc1 hcb.le]
  exact hk z w

/-- The interval. -/
example : ∃ C β u q, IsEffective Test.segLimit Test.segLabels C ∧
    IsSpectrum Test.segLimit.body C β u ∧ IsHeatKernel Test.segLimit.body C q ∧
    0 < amplitude Test.segLimit.body (leadKernel β u) ∧
    Tendsto (fun t => Real.exp (β 1 * t) * worstTV Test.segLimit.body q t) atTop
      (𝓝 (amplitude Test.segLimit.body (leadKernel β u))) := by
  have := Profile.nontrivial_V Test.segLimit
  obtain ⟨C, hC, -⟩ := Cell.theoremA Test.segLimit Test.segLabels
  obtain ⟨β, u, q, -, hs, hq, -, -, -, h1, h2⟩ := exists_tail Test.segLimit.isCompact_body
    (Profile.convex_body _) (Columns.interior_nonempty _) hC.toIsPosDef
  exact ⟨C, β, u, q, hC, hs, hq, h1, h2⟩

end Chapter4

end ReflectedFiber.TailAmplitude.Check

open ReflectedFiber.TailAmplitude

#check @hasSum_kernel
#check @tail_bound
#check @tail_expansion
#check @worstTV_expansion
#check @tendsto_worstTV
#check @amplitude_pos
#check @exists_tail
#print axioms leadKernel
#print axioms amplitude
#print axioms IsNext
#print axioms exists_isNext
#print axioms integral_leadKernel_mul
#print axioms integral_leadKernel_diag
#print axioms clusterKernel_eq_leadKernel
#print axioms hasSum_kernel
#print axioms tail_bound
#print axioms tail_expansion
#print axioms tv_expansion
#print axioms worstTV_expansion
#print axioms exists_amplitude_eq
#print axioms amplitude_pos
#print axioms tendsto_kernel
#print axioms tendsto_worstTV
#print axioms leadKernel_unique
#print axioms amplitude_unique
#print axioms exists_tail
