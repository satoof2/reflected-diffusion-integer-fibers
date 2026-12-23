import ReflectedFiber.Columns

namespace ReflectedFiber.Applications.StripSpeed
open Filter Topology

theorem dichotomy (w : ℕ → ℕ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ m, ∀ k, w (φ k) = m) ∨ Tendsto (w ∘ φ) atTop atTop) := by
  by_cases h : Tendsto w atTop atTop
  · exact ⟨id,strictMono_id,Or.inr h⟩
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨m,hm⟩ := h
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop hm
  obtain ⟨ψ,hψ,a,_,ha⟩ := Columns.exists_subseq_const (Set.finite_Iio m) (w ∘ φ) hb
  exact ⟨φ ∘ ψ,hφ.comp hψ, Or.inl ⟨a,ha⟩⟩

theorem reassemble (w : ℕ → ℕ) (x : ℕ → ℝ)
    (fixed : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ m, (∀ k, w (φ k) = m) →
      Tendsto (x ∘ φ) atTop (𝓝 0))
    (wide : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (w ∘ φ) atTop atTop →
      Tendsto (x ∘ φ) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ρ,_,hρ⟩ := strictMono_subseq_of_tendsto_atTop hn
  obtain ⟨ψ,hψ,h⟩ := dichotomy (w ∘ (ns ∘ ρ))
  refine ⟨ρ ∘ ψ, ?_⟩
  rcases h with ⟨m,hm⟩|hw
  · exact fixed _ (hρ.comp hψ) m hm
  · exact wide _ (hρ.comp hψ) hw

end ReflectedFiber.Applications.StripSpeed
