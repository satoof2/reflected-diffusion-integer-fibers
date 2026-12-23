module

public import ReflectedFiber.CompactContract
public import ReflectedFiber.Spectrum.Projection

/-!
# Discrete eigenmodes by rank, and their simultaneous extraction

`mode F k i` is the eigenfunction of rank `i`, orthonormal in `L²(μ_L)`. It is zero if there is no
such rank. `exists_strong_subseq` extracts strong limits of finitely many sequences at once.
-/

@[expose] public section

open Filter Topology

namespace ReflectedFiber.Spectrum

section Modes

variable {m n : ℕ} {D : MoveData m n} (F : FiberFamily D) (k : ℕ)

/-- The eigenfunction of rank `i` in the probability normalization, or zero without such a rank. -/
noncomputable def mode (i : ℕ) (z : F.State k) : ℝ :=
  if h : i < F.card k then probabilityMode F k ⟨i, h⟩ z else 0

variable {F k}

theorem mode_eq {i : ℕ} (h : i < F.card k) : mode F k i = probabilityMode F k ⟨i, h⟩ := by
  funext z
  simp only [mode, dite_eq_left h]

theorem mode_eq_zero {i : ℕ} (h : ¬i < F.card k) : mode F k i = 0 := by
  funext z
  simp only [mode, dite_eq_right h, Pi.zero_apply]

/-- The modes of valid rank are orthonormal in `L²(μ_L)`. -/
theorem inner_mode {i j : ℕ} (hi : i < F.card k) (hj : j < F.card k) :
    F.inner k (mode F k i) (mode F k j) = if i = j then 1 else 0 := by
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have h := orthonormal_iff_ite.1 (rankBasis F k).orthonormal ⟨i, hi⟩ ⟨j, hj⟩
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.mk.injEq] at h
  rw [mode_eq hi, mode_eq hj, ← h, FiberFamily.inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [probabilityMode, probabilityMode, mul_mul_mul_comm, Real.mul_self_sqrt hM.le,
    inv_mul_cancel_left₀ hM.ne']

theorem nsq_mode_le (i : ℕ) : F.inner k (mode F k i) (mode F k i) ≤ 1 := by
  by_cases h : i < F.card k
  · rw [inner_mode h h, ite_eq_left rfl]
  · rw [mode_eq_zero h]
    simp [FiberFamily.inner]

/-- The eigenvalue equation in the original clock. -/
theorem mulVec_mode {i : ℕ} (h : i < F.card k) :
    (F.P k).mulVec (mode F k i) =
      (1 - F.eigenvalue k i / (F.scale k : ℝ) ^ 2) • mode F k i := by
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  let e : Fin (F.card k) ≃ F.State k := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hb : rankBasis F k ⟨i, h⟩ =
      (D.P_isHermitian (F.rhs k)).eigenvectorBasis (e ⟨i, h⟩) := by
    rw [rankBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  have he : (D.P_isHermitian (F.rhs k)).eigenvalues (e ⟨i, h⟩) =
      1 - F.eigenvalue k i / (F.scale k : ℝ) ^ 2 := by
    rw [FiberFamily.eigenvalue, dite_eq_left h, mul_div_cancel_left₀ _ hL, sub_sub_cancel]
    change (D.P_isHermitian (F.rhs k)).eigenvalues₀ (e.symm (e ⟨i, h⟩)) = _
    rw [e.symm_apply_apply]
    rfl
  have hm : mode F k i = Real.sqrt (F.card k : ℝ) •
      ((D.P_isHermitian (F.rhs k)).eigenvectorBasis (e ⟨i, h⟩)).ofLp := by
    rw [mode_eq h, ← hb]
    rfl
  rw [hm, Matrix.mulVec_smul, (D.P_isHermitian (F.rhs k)).mulVec_eigenvectorBasis, he, smul_comm]

theorem energy_mode {i : ℕ} (h : i < F.card k) :
    F.energy k (mode F k i) = F.eigenvalue k i := by
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := (pow_pos (F.scale_cast_pos k) 2).ne'
  have e : mode F k i - (F.P k).mulVec (mode F k i) =
      (F.eigenvalue k i / (F.scale k : ℝ) ^ 2) • mode F k i := by
    rw [mulVec_mode h, sub_smul, one_smul, sub_sub_cancel]
  have e2 : F.inner k (mode F k i) ((F.eigenvalue k i / (F.scale k : ℝ) ^ 2) • mode F k i) =
      F.eigenvalue k i / (F.scale k : ℝ) ^ 2 * F.inner k (mode F k i) (mode F k i) := by
    simp only [FiberFamily.inner, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (_ / _),
      ← Finset.mul_sum]
  rw [FiberFamily.energy, e, e2, inner_mode h h, ite_eq_left rfl, mul_one, mul_div_cancel₀ _ hL]

/-- With converging eigenvalues the modes of a fixed rank have bounded norms and energies. -/
theorem exists_bound_mode {i : ℕ} {b : ℝ}
    (h : Tendsto (fun k => F.eigenvalue k i) atTop (𝓝 b)) :
    ∃ B, ∀ k, F.inner k (mode F k i) (mode F k i) + F.energy k (mode F k i) ≤ B := by
  obtain ⟨B, hB⟩ := Compact.exists_bound_of_eventually (h.eventually_le_const (lt_add_one b))
  refine ⟨1 + max B 0, fun k => add_le_add (nsq_mode_le i) ?_⟩
  by_cases hi : i < F.card k
  · rw [energy_mode hi]
    exact (hB k).trans (le_max_left _ _)
  · rw [mode_eq_zero hi]
    simp [FiberFamily.energy, FiberFamily.inner]

/-- The discrete projection kernel as a sum over the ranks below a cutoff `N`. -/
theorem discrete_clusterKernel_eq_sum_mode {β : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (hN : ∀ i, a < β i → β i < b → i < N) (hcard : N < F.card k)
    (hw : ∀ i < F.card k,
      (a < F.eigenvalue k i ∧ F.eigenvalue k i < b) ↔ (a < β i ∧ β i < b)) (z w : F.State k) :
    F.clusterKernel k a b z w =
      ∑ i : {i : Fin N // a < β i ∧ β i < b}, mode F k i z * mode F k i w := by
  classical
  let f : ℕ → ℝ := fun i => if a < β i ∧ β i < b then mode F k i z * mode F k i w else 0
  have h1 : F.clusterKernel k a b z w = ∑ i ∈ Finset.range (F.card k), f i := by
    rw [discrete_clusterKernel_eq_sum, ← Fin.sum_univ_eq_sum_range f]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, hw i i.2, mode_eq i.2]
  have h2 : ∑ i ∈ Finset.range (F.card k), f i = ∑ i ∈ Finset.range N, f i := by
    refine (Finset.sum_subset (Finset.range_mono hcard.le) fun i _ hi => ite_eq_right ?_).symm
    exact fun h => hi (Finset.mem_range.2 (hN i h.1 h.2))
  rw [h1, h2, ← Fin.sum_univ_eq_sum_range f, ← Finset.sum_filter,
    ← Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

end Modes

section Extraction

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-- **Simultaneous extraction.** Finitely many sequences with bounded norms and energies converge
strongly along one common subsequence. -/
theorem exists_strong_subseq (S : ScalingLimit F) (f : ℕ → ∀ k, F.State k → ℝ)
    (hf : ∀ i, ∃ B, ∀ k, F.inner k (f i k) (f i k) + F.energy k (f i k) ≤ B) (N : ℕ) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : ℕ → S.V → ℝ), ∀ i < N,
      (S.subseq φ hφ).Strong (fun k => f i (φ k)) (v i) := by
  induction N with
  | zero => exact ⟨id, strictMono_id, fun _ _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨φ, hφ, v, hv⟩ := ih
    obtain ⟨B, hB⟩ := hf N
    obtain ⟨ψ, hψ, u, hu⟩ := Compact.energyCompact (S.subseq φ hφ) (fun k => f N (φ k))
      ⟨B, fun k => hB (φ k)⟩
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i => if i = N then u else v i, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simp only [h.ne]
      exact Compact.Strong.subseq (hv i h) hψ
    · simp only
      exact hu

end Extraction

end ReflectedFiber.Spectrum
