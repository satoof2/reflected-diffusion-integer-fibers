module

public import ReflectedFiber.Spectrum.Eigenvalues.Modes
public import ReflectedFiber.Spectrum.Eigenvalues.Combination
public import ReflectedFiber.Spectrum.Eigenvalues.Limit
import ReflectedFiber.Columns

/-!
# Lower limit of the discrete eigenvalues

The first `i + 1` discrete eigenfunctions are extracted together. Their strong limits are
orthonormal and span the trial space of the limiting problem.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace ReflectedFiber.Spectrum

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- **Joint extraction of discrete eigenfunctions.** If the eigenvalues of rank `i` stay below `M`,
one subsequence makes all modes of rank at most `i` converge strongly, and the limits are
orthonormal. The ranks are kept, so multiplicity is not lost. -/
theorem exists_strong_modes (S : ScalingLimit F) {i : ℕ} {M : ℝ} (hcard : ∀ k, i < F.card k)
    (hM : ∀ k, F.eigenvalue k i ≤ M) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : Fin (i + 1) → S.V → ℝ),
      (∀ j : Fin (i + 1), (S.subseq φ hφ).Strong (fun k => probabilityMode F (φ k)
        ⟨j, (Nat.lt_succ_iff.1 j.2).trans_lt (hcard (φ k))⟩) (v j)) ∧
      ∀ a b, ∫ x, v a x * v b x ∂Body.vol S.body = if a = b then 1 else 0 := by
  let r (k : ℕ) (j : Fin (i + 1)) : Fin (F.card k) :=
    ⟨j, (Nat.lt_succ_iff.1 j.2).trans_lt (hcard k)⟩
  obtain ⟨φ, hφ, v, hv⟩ := exists_subseq_strong S (i + 1)
    (fun j k => probabilityMode F k (r k j)) fun j => ⟨1 + M, fun k => by
      rw [inner_probabilityMode, ite_eq_left rfl]
      have h1 := energy_probabilityMode_le F k (r k j)
      have h2 := F.eigenvalue_le_eigenvalue (Nat.lt_succ_iff.1 j.2) (hcard k)
      linarith [hM k, show F.eigenvalue k (r k j) = F.eigenvalue k j from rfl]⟩
  refine ⟨φ, hφ, v, hv, fun a b => ?_⟩
  refine tendsto_nhds_unique (Compact.Strong.tendsto_inner
    (Compact.measureLimit (S.subseq φ hφ)) (hv a) (hv b)) (tendsto_const_nhds.congr fun k => ?_)
  refine ((inner_probabilityMode F (φ k) (r (φ k) a) (r (φ k) b)).trans ?_).symm
  simp [r, Fin.ext_iff]

variable {S : ScalingLimit F} {C : S.V →L[ℝ] S.V} {β : ℕ → ℝ} {u : ℕ → S.V → ℝ}

/-- **Lower limit.** `β i ≤ liminf λ_{L,i}`, with multiplicity. The energy bound of Energy is
used along subsequences. -/
theorem eventually_lt_eigenvalue (hC : Body.IsPosDef C)
    (hL : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ), Contract.EnergyLower (S.subseq φ hφ) C)
    (hs : Body.IsSpectrum S.body C β u) (i : ℕ) (hcard : ∀ᶠ k in atTop, i < F.card k)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, β i - ε < F.eigenvalue k i := by
  by_contra hbad
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop
    ((Filter.not_eventually.1 hbad).and_eventually hcard)
  have hM (k : ℕ) : F.eigenvalue (φ k) i ≤ β i - ε := not_lt.1 (h k).1
  have hd (k : ℕ) : i < F.card (φ k) := (h k).2
  obtain ⟨ψ, hψ, v, hv, ho⟩ := exists_strong_modes (S.subseq φ hφ) (i := i) (M := β i - ε) hd hM
  have hle : β i ≤ β i - ε := by
    refine eigenvalue_le_of_orthonormal S.isCompact_body
      ((Columns.convex_K S).linear_preimage S.V.subtype) hC hs ho fun c => ?_
    refine hL (φ ∘ ψ) (hφ.comp hψ) _ _ (Compact.Strong.weak
      (Compact.measureLimit (S.subseq (φ ∘ ψ) (hφ.comp hψ))) (strong_sum hv c)) _
      (Frequently.of_forall fun k => ?_)
    let r (j : Fin (i + 1)) : Fin (F.card (φ (ψ k))) :=
      ⟨j, (Nat.lt_succ_iff.1 j.2).trans_lt (hd (ψ k))⟩
    have h1 := energy_sum_probabilityMode_le F (φ (ψ k)) (hd (ψ k)) r
      (fun j => Nat.lt_succ_iff.1 j.2) c
    have h2 : F.inner (φ (ψ k)) (fun z => ∑ j : Fin (i + 1), c j * probabilityMode F (φ (ψ k)) (r j) z)
        (fun z => ∑ j : Fin (i + 1), c j * probabilityMode F (φ (ψ k)) (r j) z) = ∑ j, c j ^ 2 := by
      rw [inner_sum]
      simp [inner_probabilityMode, r, sq, ← Fin.ext_iff]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hM (ψ k))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  linarith

end ReflectedFiber.Spectrum
