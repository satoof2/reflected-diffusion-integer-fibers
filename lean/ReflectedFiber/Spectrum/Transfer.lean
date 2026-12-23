module

public import ReflectedFiber.Spectrum.MinMax
public import ReflectedFiber.NeumannSpectral.Abstract

@[expose] public section

open Filter
open scoped Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- Conditional upper bound from discrete trial spaces constructed by recovery. -/
theorem eventually_eigenvalue_lt_of_trial_spaces {i : ℕ} {b : ℝ}
    (hcard : ∀ᶠ k in atTop, i < F.card k)
    (htrial : ∀ ε > 0, ∀ᶠ k in atTop, ∃ W : Submodule ℝ (EuclideanSpace ℝ (F.State k)),
      i < Module.finrank ℝ W ∧
      ∀ x ∈ W, F.energy k (WithLp.ofLp x) ≤ (b + ε) * F.inner k x.ofLp x.ofLp)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, F.eigenvalue k i < b + ε := by
  filter_upwards [hcard, htrial (ε / 2) (half_pos hε)] with k hk hspace
  obtain ⟨W, hW, hbound⟩ := hspace
  exact (eigenvalue_le_of_finrank F k hk hW hbound).trans_lt (by linarith)

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Neumann.ClosedForm H V} {β : ℕ → ℝ} {e : ℕ → V}

/-- Conditional lower bound. The explicit compactness input supplies one limit trial space
on any subsequence with a common bound on the chosen discrete rank. -/
theorem eventually_lt_eigenvalue_of_limit_spaces (hβ : Q.IsSpectrum β e) {i : ℕ}
    (hcard : ∀ᶠ k in atTop, i < F.card k)
    (hcompact : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ M : ℝ,
      (∀ k, i < F.card (φ k)) → (∀ k, F.eigenvalue (φ k) i ≤ M) →
      ∃ W : Submodule ℝ V, i < Module.finrank ℝ W ∧
        ∀ x ∈ W, Q.a x x ≤ M * ‖Q.ι x‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, β i - ε < F.eigenvalue k i := by
  by_contra hbad
  have hfreq := (Filter.not_eventually.1 hbad).and_eventually hcard
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨W, hW, hbound⟩ := hcompact φ hφ (β i - ε) (fun k => (h k).2)
    (fun k => le_of_not_gt (h k).1)
  have := hβ.le_of_finrank hW hbound
  linarith

end ReflectedFiber.Spectrum
