import ReflectedFiber.Applications.StripModes.Kernel

/-!
# Resolving the slow strip modes (Chapter 53)

Public entrypoint for StripModes (`paper/strip.tex`, Chapter 53, lines 71–118).

- `StripModes.PointEval`: product cosine basis, `‖v‖_∞ ≤ 17 ‖v‖_+`, and the Gram matrix of `u_k`.
- `StripModes.Spectrum`: eigenbasis of the strip walk, projections `Q_k`, exclusion of additional
  low modes, simplicity for `k ≤ J`, and localization of `λ_k` and `φ_k`.
- `StripModes.Kernel`: high-frequency sum, discrete kernel error and total variation comparison.

## Conventions

- `h = m + 1`, `N = n + 1`, `δ = N⁻¹ + (h/N)^(3/2)`, `K = ⌈log N⌉`, `J = ⌊K/10⌋`.
- `φ_k = Q_k u_k / ‖Q_k u_k‖₂` has norm one for the uniform probability measure. Its sign is fixed
  by `⟨u_k, φ_k⟩ > 0`, and `λ_0 = 0`, `φ_0 = 1` exactly.
- The step count `s` is an integer with `t₀ ≤ s / N² ≤ t₁` for fixed `0 < t₀`. The constants
  depend only on `t₀, t₁`, never on `m`, `n`, `s` or the two states.
-/

namespace ReflectedFiber.Applications.StripModes

open ReflectedFiber.Applications.StripSpeed
open ReflectedFiber.Applications.StripResidual

/-- Localization of the slow modes on the paper range (`paper/strip.tex`: 87–106), collected in
one statement. For all large `n` and all `m ≤ n^(3/5)` there are, for `0 ≤ k ≤ J`, normalized and
positively aligned eigenfunctions with polynomially controlled errors, and every eigenvalue whose
index is not one of the `J + 1` retained ones is at least `J² / 2`. -/
theorem exists_mode_localization :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) →
      ∃ (idx : Fin (J_cut n + 1) → Box m n) (φ : Fin (J_cut n + 1) → Box m n → ℝ),
        Function.Injective idx ∧
        (∀ k, L2Norm (φ k) = 1 ∧ 0 < uinner (testFn m n k) (φ k) ∧
          (∀ z, A_op m n (φ k) z = eigL m n (idx k) * φ k z) ∧
          |eigL m n (idx k) - nu m k| ≤ C_lam k * delta m n ∧
          ∀ z, |φ k z - testFn m n k z| ≤ C_phi k * delta m n) ∧
        ∀ i, i ∉ Set.range idx → (J_cut n : ℝ) ^ 2 / 2 ≤ eigL m n i := by
  obtain ⟨N₀, hN₀⟩ := exists_stripModeHyp
  refine ⟨N₀, fun n hn m hm => ?_⟩
  have H := hN₀ n hn m hm
  have hle : ∀ k : Fin (J_cut n + 1), k.val ≤ J_cut n := fun k => Nat.le_of_lt_succ k.isLt
  refine ⟨fun k => modeIdx H k (hle k), fun k => modePhi H k (hle k), ?_, fun k => ?_, ?_⟩
  · exact fun a b hab => Fin.ext (modeIdx_injective H _ _ hab)
  · refine ⟨modePhi_L2Norm H _, ?_, modePhi_eigen H _, abs_modeLam_sub_nu_le H _,
      abs_modePhi_sub_testFn_le H _⟩
    rw [modePhi_uinner_testFn]
    exact lt_of_lt_of_le (by norm_num) (L2Norm_Q_proj_ge_half H (hle k))
  · intro i hi
    refine other_lam_ge H fun hmem => hi ?_
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    exact ⟨k, hk⟩

end ReflectedFiber.Applications.StripModes
