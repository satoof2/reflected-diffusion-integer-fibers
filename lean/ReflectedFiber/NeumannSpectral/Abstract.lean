module

public import ReflectedFiber.Neumann
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectrum of an abstract closed form with compact resolvent

* `ClosedForm.IsSpectrum`: increasing eigenvalues with multiplicity and a complete orthonormal
  system of eigenvectors in the form domain.
* `ClosedForm.exists_isSpectrum`: existence. Compactness of the resolvent is a hypothesis.
* `ClosedForm.IsSpectrum.*`: Parseval identities, `eigenvalue_zero`, `gap_pos`, the minimax
  principle `isLeast_minimax`, uniqueness of the eigenvalues, and the action of resolvents and of
  the semigroup `heat` of `ReflectedFiber.Neumann`.

No measure or convex body appears here.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Neumann

/-! ### Enumeration in increasing order -/

/-- A real function with finite sublevel sets on an infinite type can be listed in increasing
order, with repetitions. -/
theorem exists_monotone_equiv {I : Type*} [Infinite I] (β : I → ℝ)
    (h : ∀ b, {i | β i ≤ b}.Finite) : ∃ σ : ℕ ≃ I, Monotone (β ∘ σ) := by
  classical
  have hn (s : Finset I) : ∃ i, i ∉ s ∧ ∀ j ∉ s, β i ≤ β j := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have hf : ({i | β i ≤ β k ∧ i ∉ s} : Set I).Finite := (h (β k)).subset fun i hi => hi.1
    obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ β hf ⟨k, le_rfl, hk⟩
    refine ⟨i, hi.2, fun j hj => ?_⟩
    rcases le_total (β j) (β k) with h1 | h1
    · exact hmin j ⟨h1, hj⟩
    · exact hi.1.trans h1
  choose nx hnx hmin using hn
  let s : ℕ → Finset I := fun n => Nat.rec ∅ (fun _ s => insert (nx s) s) n
  have hs (n : ℕ) : s (n + 1) = insert (nx (s n)) (s n) := rfl
  have hsm : Monotone s := monotone_nat_of_le_succ fun n => by
    rw [hs]; exact Finset.subset_insert _ _
  let σ : ℕ → I := fun n => nx (s n)
  have hmem {m n : ℕ} (hmn : m < n) : σ m ∈ s n :=
    hsm (Nat.succ_le_of_lt hmn) (by rw [Nat.succ_eq_add_one, hs]; exact Finset.mem_insert_self _ _)
  have hinj : Function.Injective σ := by
    intro m n hmn
    rcases lt_trichotomy m n with h1 | h1 | h1
    · have h2 := hmem h1
      rw [hmn] at h2
      exact absurd h2 (hnx _)
    · exact h1
    · have h2 := hmem h1
      rw [← hmn] at h2
      exact absurd h2 (hnx _)
  have hsub (n : ℕ) : ∀ i ∈ s n, i ∈ range σ := by
    induction n with
    | zero => intro i hi; exact absurd hi (Finset.notMem_empty i)
    | succ n ih =>
      intro i hi
      rw [hs, Finset.mem_insert] at hi
      rcases hi with rfl | hi
      · exact ⟨n, rfl⟩
      · exact ih i hi
  have hsurj : Function.Surjective σ := by
    intro i
    by_contra hi
    refine Set.infinite_range_of_injective hinj ((h (β i)).subset ?_)
    rintro _ ⟨n, rfl⟩
    exact hmin _ _ fun h2 => hi (hsub n i h2)
  refine ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, monotone_nat_of_le_succ fun n => ?_⟩
  exact hmin _ _ fun h2 => hnx (s (n + 1)) (hsm n.le_succ h2)

/-- A compact operator has only finitely many eigenvalues above a positive level in an orthonormal
family of eigenvectors, counted with multiplicity. -/
theorem finite_le_eigenvalue {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT : IsCompactOperator T) {I : Type*} {v : I → H} (hv : Orthonormal ℝ v)
    {r : I → ℝ} (hr : ∀ i, T (v i) = r i • v i) {c : ℝ} (hc : 0 < c) : {i | c ≤ r i}.Finite := by
  by_contra hinf
  have hinf : {i | c ≤ r i}.Infinite := hinf
  let g := hinf.natEmbedding
  have hcomp : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    IsCompactOperator.isCompact_closure_image_closedBall (f := (T : H →ₗ[ℝ] H)) hT 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hcomp.tendsto_subseq (x := fun n => T (v (g n))) fun n =>
    subset_closure ⟨v (g n), by simp [hv.1], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hy.cauchySeq c hc
  have h2 := hN (N + 1) N.le_succ
  have hne : (g (φ (N + 1)) : I) ≠ g (φ N) := fun h =>
    (hφ N.lt_succ_self).ne' (g.injective (Subtype.ext h))
  have h3 : ‖r (g (φ (N + 1))) • v (g (φ (N + 1))) - r (g (φ N)) • v (g (φ N))‖ ^ 2 =
      r (g (φ (N + 1))) ^ 2 + r (g (φ N)) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv.2 hne, norm_smul,
      norm_smul, hv.1, hv.1]
    simp
  simp only [Function.comp] at h2
  rw [dist_eq_norm, hr, hr] at h2
  have h4 : c ≤ r (g (φ (N + 1))) := (g (φ (N + 1))).2
  have h5 : c ≤ r (g (φ N)) := (g (φ N)).2
  have h6 := norm_nonneg (r (g (φ (N + 1))) • v (g (φ (N + 1))) - r (g (φ N)) • v (g (φ N)))
  nlinarith

namespace ClosedForm

section Weak

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] (Q : ClosedForm H D)

/-- Nonzero weak eigenvectors have nonnegative eigenvalues. -/
theorem eigenvalue_nonneg {u : D} {β : ℝ} (hu : Q.ι u ≠ 0)
    (he : ∀ v, Q.a u v = β * ⟪Q.ι u, Q.ι v⟫) : 0 ≤ β := by
  have hp : 0 < ⟪Q.ι u, Q.ι u⟫ := real_inner_self_pos.2 hu
  have hn := Q.nonneg u
  rw [he u] at hn
  exact nonneg_of_mul_nonneg_left hn hp

/-- Distinct weak eigenvalues give orthogonal embedded eigenvectors. -/
theorem eigenvectors_orthogonal {u v : D} {β μ : ℝ} (hne : β ≠ μ)
    (hu : ∀ w, Q.a u w = β * ⟪Q.ι u, Q.ι w⟫)
    (hv : ∀ w, Q.a v w = μ * ⟪Q.ι v, Q.ι w⟫) :
    ⟪Q.ι u, Q.ι v⟫ = 0 := by
  have h := Q.symm u v
  rw [hu v, hv u, real_inner_comm (Q.ι u) (Q.ι v)] at h
  have hz : (β - μ) * ⟪Q.ι u, Q.ι v⟫ = 0 := by linarith
  exact (mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 hne)

/-- The form domain separates vectors of zero energy and zero length. -/
theorem eq_zero_of_energy {u : D} (h1 : Q.a u u ≤ 0) (h2 : Q.ι u = 0) : u = 0 := by
  obtain ⟨c, hc, h⟩ := Q.coercive
  have h3 := h u
  rw [h2, norm_zero] at h3
  have h4 : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hc
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4.antisymm (sq_nonneg _)))

/-- `β 0 ≤ β 1 ≤ …` are the eigenvalues of the form with multiplicity and `e i` are eigenvectors
in the form domain whose images form a complete orthonormal system of `H`. -/
structure IsSpectrum (β : ℕ → ℝ) (e : ℕ → D) : Prop where
  mono : Monotone β
  tendsto : Tendsto β atTop atTop
  eigen : ∀ i v, Q.a (e i) v = β i * ⟪Q.ι (e i), Q.ι v⟫
  orthonormal : Orthonormal ℝ fun i => Q.ι (e i)
  complete : ∀ f, (∀ i, ⟪f, Q.ι (e i)⟫ = 0) → f = 0

end Weak

section Existence

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] {Q : ClosedForm H D}

open Module.End in
/-- **Spectral theorem for a closed form with compact resolvent.** Compactness is an explicit
hypothesis; `H` has to be infinite-dimensional because the eigenvalues are indexed by `ℕ`. -/
theorem exists_isSpectrum (hd : DenseRange Q.ι) (hc : IsCompactOperator (Q.res 1))
    (hinf : ¬ FiniteDimensional ℝ H) : ∃ β e, Q.IsSpectrum β e := by
  set T : H →L[ℝ] H := Q.res 1 with hTdef
  have hs : (T : H →ₗ[ℝ] H).IsSymmetric := fun f g => res_symm one_pos f g
  have hinj : Function.Injective T := res_injective hd one_pos
  have hfin (μ : ℝ) : FiniteDimensional ℝ (eigenspace (T : H →ₗ[ℝ] H) μ) := by
    rcases eq_or_ne μ 0 with rfl | h
    · have : eigenspace (T : H →ₗ[ℝ] H) 0 = ⊥ := by
        rw [eigenspace_zero]; exact LinearMap.ker_eq_bot.2 hinj
      rw [this]; infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ h
  let b (μ : ℝ) := stdOrthonormalBasis ℝ (eigenspace (T : H →ₗ[ℝ] H) μ)
  let I := Σ μ : ℝ, Fin (Module.finrank ℝ (eigenspace (T : H →ₗ[ℝ] H) μ))
  let v : I → H := fun i => (b i.1 i.2 : H)
  have hv : Orthonormal ℝ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun μ => (b μ).orthonormal
  have hTv (i : I) : T (v i) = i.1 • v i := mem_eigenspace_iff.1 (b i.1 i.2).2
  have hr (i : I) : 0 < i.1 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · have h1 := res_nonneg one_pos (Q := Q) (v i)
      rw [← hTdef, hTv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv.1] at h1
      simpa using h1
    · have h1 : T (v i) = T 0 := by rw [hTv, ← h, zero_smul, map_zero]
      exact hv.ne_zero i (hinj h1)
  have hcompl (f : H) (hf : ∀ i, ⟪f, v i⟫ = 0) : f = 0 := by
    have h1 : f ∈ (⨆ μ, eigenspace (T : H →ₗ[ℝ] H) μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal']
      intro u hu
      have h2 := congrArg Subtype.val ((b μ).sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      rw [← h2, inner_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [real_inner_smul_right]
      have h3 := hf ⟨μ, k⟩
      change ⟪f, ((b μ) k : H)⟫ = 0 at h3
      rw [h3, mul_zero]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at h1
    exact (Submodule.mem_bot ℝ).1 h1
  have hI : Infinite I := by
    by_contra hI
    rw [not_infinite_iff_finite] at hI
    have hfg : (Submodule.span ℝ (range v)).FG := Submodule.fg_span (finite_range v)
    have : FiniteDimensional ℝ (Submodule.span ℝ (range v)) := Module.Finite.iff_fg.2 hfg
    have h1 : (Submodule.span ℝ (range v))ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf =>
      hcompl f fun i => (Submodule.mem_orthogonal' _ _).1 hf _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.orthogonal_eq_bot_iff] at h1
    rw [h1] at hfg
    exact hinf (Module.finite_def.2 hfg)
  have hlev (B : ℝ) : {i : I | (i.1)⁻¹ - 1 ≤ B}.Finite := by
    refine (finite_le_eigenvalue hc hv hTv (c := (|B| + 1)⁻¹) (by positivity)).subset ?_
    intro i hi
    have h1 : (i.1)⁻¹ - 1 ≤ B := hi
    exact inv_le_of_inv_le₀ (hr i) (by linarith [le_abs_self B])
  obtain ⟨σ, hσ⟩ := exists_monotone_equiv (fun i : I => (i.1)⁻¹ - 1) hlev
  have hι (i : I) : Q.ι ((i.1)⁻¹ • Q.sol 1 (v i)) = v i := by
    rw [map_smul, ← res_apply, ← hTdef, hTv, smul_smul, inv_mul_cancel₀ (hr i).ne', one_smul]
  refine ⟨fun n => ((σ n).1)⁻¹ - 1, fun n => ((σ n).1)⁻¹ • Q.sol 1 (v (σ n)), hσ, ?_, ?_, ?_, ?_⟩
  · refine tendsto_atTop_atTop_of_monotone hσ fun B => ?_
    by_contra! hB
    refine Set.infinite_range_of_injective σ.injective ((hlev B).subset ?_)
    rintro _ ⟨n, rfl⟩
    exact (hB n).le
  · intro n w
    have h1 := sol_spec one_pos (Q := Q) (v (σ n)) w
    rw [← hTdef, hTv, real_inner_smul_left] at h1
    rw [hι, map_smul, _root_.smul_apply, smul_eq_mul]
    have h2 := (hr (σ n)).ne'
    have h3 : Q.a (Q.sol 1 (v (σ n))) w = (1 - (σ n).1) * ⟪v (σ n), Q.ι w⟫ := by linarith
    rw [h3]
    field_simp
  · simp only [hι]
    exact hv.comp σ σ.injective
  · intro f hf
    simp only [hι] at hf
    refine hcompl f fun i => ?_
    simpa using hf (σ.symm i)

end Existence

namespace IsSpectrum

section Basic

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {Q : ClosedForm H D} {β : ℕ → ℝ} {e : ℕ → D}

theorem nonneg (h : Q.IsSpectrum β e) (i : ℕ) : 0 ≤ β i :=
  Q.eigenvalue_nonneg (h.orthonormal.ne_zero i) (h.eigen i)

theorem inner_eq (h : Q.IsSpectrum β e) (i j : ℕ) :
    ⟪Q.ι (e i), Q.ι (e j)⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 h.orthonormal i j

/-- The form on a finite combination of eigenvectors. -/
theorem energy_sum_left (h : Q.IsSpectrum β e) (s : Finset ℕ) (c : ℕ → ℝ) (v : D) :
    Q.a (∑ i ∈ s, c i • e i) v = ∑ i ∈ s, c i * (β i * ⟪Q.ι (e i), Q.ι v⟫) := by
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, _root_.smul_apply, smul_eq_mul, h.eigen]

theorem inner_sum_right (h : Q.IsSpectrum β e) {s : Finset ℕ} (c : ℕ → ℝ) {i : ℕ} (hi : i ∈ s) :
    ⟪Q.ι (e i), Q.ι (∑ j ∈ s, c j • e j)⟫ = c i := by
  simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, h.inner_eq]
  simp [hi]

theorem energy_sum (h : Q.IsSpectrum β e) (s : Finset ℕ) (c : ℕ → ℝ) :
    Q.a (∑ i ∈ s, c i • e i) (∑ i ∈ s, c i • e i) = ∑ i ∈ s, β i * c i ^ 2 := by
  rw [h.energy_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h.inner_sum_right c hi]; ring

theorem norm_sq_sum (h : Q.IsSpectrum β e) (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖Q.ι (∑ i ∈ s, c i • e i)‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
  have key (v : H) : ⟪Q.ι (∑ i ∈ s, c i • e i), v⟫ = ∑ i ∈ s, c i * ⟪Q.ι (e i), v⟫ := by
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq, key]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h.inner_sum_right c hi]; ring

/-- Bessel's inequality for the energy. -/
theorem sum_le_energy (h : Q.IsSpectrum β e) (u : D) (s : Finset ℕ) :
    ∑ i ∈ s, β i * ⟪Q.ι u, Q.ι (e i)⟫ ^ 2 ≤ Q.a u u := by
  set c : ℕ → ℝ := fun i => ⟪Q.ι u, Q.ι (e i)⟫ with hc
  set p := ∑ i ∈ s, c i • e i
  have h1 : Q.a p p = ∑ i ∈ s, β i * c i ^ 2 := h.energy_sum s c
  have h2 : Q.a p u = ∑ i ∈ s, β i * c i ^ 2 := by
    rw [h.energy_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]; simp only [hc]; ring
  have h3 := Q.nonneg (u - p)
  simp only [map_sub, _root_.sub_apply] at h3
  rw [Q.symm u p, h1, h2] at h3
  linarith

/-- A vector of zero energy which is not zero forces the lowest eigenvalue to vanish. -/
theorem eigenvalue_zero (h : Q.IsSpectrum β e) {o : D} (ho : ∀ v, Q.a o v = 0)
    (ho' : Q.ι o ≠ 0) : β 0 = 0 := by
  by_contra h0
  refine ho' (h.complete _ fun i => ?_)
  refine Q.eigenvectors_orthogonal (β := 0) (μ := β i) ?_ (fun w => by rw [ho, zero_mul])
    (h.eigen i)
  have h1 := h.mono (Nat.zero_le i)
  have h2 : 0 < β 0 := lt_of_le_of_ne (h.nonneg 0) (Ne.symm h0)
  linarith

/-- If all vectors of zero energy are multiples of one vector, the second eigenvalue is
positive. -/
theorem gap_pos (h : Q.IsSpectrum β e) {g : H} (hg : ∀ u, Q.a u u = 0 → ∃ c : ℝ, Q.ι u = c • g) :
    0 < β 1 := by
  refine lt_of_le_of_ne (h.nonneg 1) fun h1 => ?_
  have h0 : β 0 = 0 := le_antisymm (h1 ▸ h.mono zero_le_one) (h.nonneg 0)
  obtain ⟨c, hc⟩ := hg (e 0) (by rw [h.eigen, h0, zero_mul])
  obtain ⟨d, hd⟩ := hg (e 1) (by rw [h.eigen, ← h1, zero_mul])
  have h2 := h.inner_eq 0 0
  have h3 := h.inner_eq 1 1
  have h4 := h.inner_eq 0 1
  rw [hc, real_inner_smul_left, real_inner_smul_right] at h2
  rw [hd, real_inner_smul_left, real_inner_smul_right] at h3
  rw [hc, hd, real_inner_smul_left, real_inner_smul_right] at h4
  simp only [ite_true, zero_ne_one, ite_false] at h2 h3 h4
  have h5 : (c * (c * ⟪g, g⟫)) * (d * (d * ⟪g, g⟫)) = (c * (d * ⟪g, g⟫)) ^ 2 := by ring
  rw [h2, h3, h4] at h5
  norm_num at h5

end Basic

section Complete

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {Q : ClosedForm H D} {β : ℕ → ℝ} {e : ℕ → D}

/-- The eigenvectors as a Hilbert basis of `H`. -/
noncomputable def basis (h : Q.IsSpectrum β e) : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot h.orthonormal <| (Submodule.eq_bot_iff _).2 fun f hf =>
    h.complete f fun i => (Submodule.mem_orthogonal' _ _).1 hf _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp] theorem basis_apply (h : Q.IsSpectrum β e) (i : ℕ) : h.basis i = Q.ι (e i) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot h.orthonormal _) i

theorem hasSum_inner_sq (h : Q.IsSpectrum β e) (f : H) :
    HasSum (fun i => ⟪f, Q.ι (e i)⟫ ^ 2) (‖f‖ ^ 2) := by
  have h1 := h.basis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h1
  refine h1.congr_fun fun i => ?_
  rw [basis_apply, real_inner_comm f, sq]

theorem hasSum_expansion (h : Q.IsSpectrum β e) (f : H) :
    HasSum (fun i => ⟪f, Q.ι (e i)⟫ • Q.ι (e i)) f := by
  refine (h.basis.hasSum_repr f).congr_fun fun i => ?_
  rw [h.basis.repr_apply_apply, basis_apply, real_inner_comm]

/-- On the orthogonal complement of the first `i` eigenvectors the energy is at least `β i`. -/
theorem le_energy (h : Q.IsSpectrum β e) {i : ℕ} {u : D}
    (hu : ∀ j < i, ⟪Q.ι u, Q.ι (e j)⟫ = 0) : β i * ‖Q.ι u‖ ^ 2 ≤ Q.a u u := by
  refine hasSum_le_of_sum_le ((h.hasSum_inner_sq (Q.ι u)).mul_left (β i)) fun s =>
    (Finset.sum_le_sum fun j _ => ?_).trans (h.sum_le_energy u s)
  rcases lt_or_ge j i with hj | hj
  · rw [hu j hj]; simp
  · exact mul_le_mul_of_nonneg_right (h.mono hj) (sq_nonneg _)

/-- Test space bound: `β i ≤ M` if the Rayleigh quotient is at most `M` on a subspace of dimension
greater than `i`. -/
theorem le_of_finrank (h : Q.IsSpectrum β e) {i : ℕ} {W : Submodule ℝ D}
    (hW : i < Module.finrank ℝ W) {M : ℝ} (hM : ∀ u ∈ W, Q.a u u ≤ M * ‖Q.ι u‖ ^ 2) :
    β i ≤ M := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hW)
  let L : W →ₗ[ℝ] Fin i → ℝ := LinearMap.pi fun j =>
    ((innerSL ℝ (Q.ι (e j)) : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ) ∘ₗ (Q.ι : D →ₗ[ℝ] H) ∘ₗ W.subtype
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hW)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hker
  have h1 (j : ℕ) (hj : j < i) : ⟪Q.ι (u : D), Q.ι (e j)⟫ = 0 := by
    rw [real_inner_comm]
    exact congrFun (LinearMap.mem_ker.1 hu) ⟨j, hj⟩
  have h2 := h.le_energy h1
  have h3 := hM u u.2
  have h4 : Q.ι (u : D) ≠ 0 := fun h0 => hu0 <| Subtype.ext <|
    Q.eq_zero_of_energy (by simpa [h0] using h3) h0
  have h5 : 0 < ‖Q.ι (u : D)‖ ^ 2 := by have := norm_pos_iff.2 h4; positivity
  exact le_of_mul_le_mul_right (h2.trans h3) h5

/-- Test space bound for a linearly independent family. -/
theorem le_of_family (h : Q.IsSpectrum β e) {i : ℕ} {f : Fin (i + 1) → D}
    (hf : LinearIndependent ℝ f) {M : ℝ}
    (hM : ∀ c : Fin (i + 1) → ℝ, Q.a (∑ j, c j • f j) (∑ j, c j • f j) ≤
      M * ‖Q.ι (∑ j, c j • f j)‖ ^ 2) : β i ≤ M := by
  refine h.le_of_finrank (W := Submodule.span ℝ (range f)) ?_ fun u hu => ?_
  · rw [finrank_span_eq_card hf]; simp
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    exact hM c

omit [CompleteSpace H] in
theorem linearIndependent (h : Q.IsSpectrum β e) : LinearIndependent ℝ e :=
  LinearIndependent.of_comp (Q.ι : D →ₗ[ℝ] H) h.orthonormal.linearIndependent

omit [CompleteSpace H] in
/-- The first `i + 1` eigenvectors span a space on which the Rayleigh quotient is at most `β i`. -/
theorem energy_le_of_mem_span (h : Q.IsSpectrum β e) {i : ℕ} {u : D}
    (hu : u ∈ Submodule.span ℝ (range fun j : Fin (i + 1) => e j)) :
    Q.a u u ≤ β i * ‖Q.ι u‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  let d : ℕ → ℝ := fun j => if hj : j < i + 1 then c ⟨j, hj⟩ else 0
  have hd : ∑ j, c j • e j = ∑ j ∈ Finset.range (i + 1), d j • e j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => d j • e j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : d j = c j := dite_eq_left j.2
    rw [h1]
  rw [hd, h.energy_sum, h.norm_sq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_right (h.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    (sq_nonneg _)

/-- **Courant–Fischer.** `β i` is the least bound for the Rayleigh quotient on a subspace of the
form domain of dimension `i + 1`; the minimum is attained. -/
theorem isLeast_minimax (h : Q.IsSpectrum β e) (i : ℕ) :
    IsLeast {M | ∃ W : Submodule ℝ D, Module.finrank ℝ W = i + 1 ∧
      ∀ u ∈ W, Q.a u u ≤ M * ‖Q.ι u‖ ^ 2} (β i) := by
  constructor
  · refine ⟨_, ?_, fun u hu => h.energy_le_of_mem_span hu⟩
    have h1 : LinearIndependent ℝ fun j : Fin (i + 1) => e j :=
      h.linearIndependent.comp _ Fin.val_injective
    rw [finrank_span_eq_card h1]; simp
  · rintro M ⟨W, hW, hM⟩
    exact h.le_of_finrank (by omega) hM

/-- The eigenvalues are determined by the form. -/
theorem eigenvalues_unique (h : Q.IsSpectrum β e) {β' : ℕ → ℝ} {e' : ℕ → D}
    (h' : Q.IsSpectrum β' e') : β = β' :=
  funext fun i => (h.isLeast_minimax i).unique (h'.isLeast_minimax i)

/-- The energy in terms of the coefficients, when the form domain embeds injectively. -/
theorem hasSum_energy [CompleteSpace D] (h : Q.IsSpectrum β e) (hi : Function.Injective Q.ι)
    (u : D) : HasSum (fun i => β i * ⟪Q.ι u, Q.ι (e i)⟫ ^ 2) (Q.a u u) := by
  set c : ℕ → ℝ := fun i => ⟪Q.ι u, Q.ι (e i)⟫ with hc
  let p : ℕ → D := fun n => ∑ i ∈ Finset.range n, c i • e i
  have h0 (i : ℕ) : 0 ≤ β i * c i ^ 2 := mul_nonneg (h.nonneg i) (sq_nonneg _)
  have hs1 : Summable fun i => β i * c i ^ 2 :=
    summable_of_sum_le h0 fun s => h.sum_le_energy u s
  have hs : Summable fun i => β i * c i ^ 2 + c i ^ 2 :=
    hs1.add (h.hasSum_inner_sq (Q.ι u)).summable
  let E : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (β i * c i ^ 2 + c i ^ 2)
  have hE : CauchySeq E := hs.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨k, hk, hco⟩ := Q.coercive
  have hp {m n : ℕ} (hmn : m ≤ n) : k * ‖p n - p m‖ ^ 2 ≤ E n - E m := by
    have h1 : p n - p m = ∑ i ∈ Finset.Ico m n, c i • e i :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    have h2 : E n - E m = ∑ i ∈ Finset.Ico m n, (β i * c i ^ 2 + c i ^ 2) :=
      (Finset.sum_Ico_eq_sub _ hmn).symm
    rw [h1, h2, Finset.sum_add_distrib, ← h.energy_sum, ← h.norm_sq_sum]
    exact hco _
  have hcau : CauchySeq p := by
    rw [Metric.cauchySeq_iff'] at hE ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hE (k * ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hp hn).trans_lt ((le_abs_self _).trans_lt (hN n hn))
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_mul_lt_mul_left h1 hk.le)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  have h1 : Tendsto (fun n => Q.ι (p n)) atTop (𝓝 (Q.ι u)) := by
    refine (h.hasSum_expansion (Q.ι u)).tendsto_sum_nat.congr fun n => ?_
    simp [p, c]
  have h2 : w = u := hi (tendsto_nhds_unique ((Q.ι.continuous.tendsto w).comp hw) h1)
  rw [h2] at hw
  refine (hasSum_iff_tendsto_nat_of_nonneg h0 _).2 ?_
  have h3 : Continuous fun x : D => Q.a x x := by fun_prop
  refine ((h3.tendsto u).comp hw).congr fun n => ?_
  exact h.energy_sum _ _

end Complete

section Heat

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [CompleteSpace D] {Q : ClosedForm H D}
  {β : ℕ → ℝ} {e : ℕ → D}

/-- Resolvents act on eigenvectors by `(α + β i)⁻¹`. -/
theorem res_eigenvector (h : Q.IsSpectrum β e) {α : ℝ} (hα : 0 < α) (i : ℕ) :
    Q.res α (Q.ι (e i)) = (α + β i)⁻¹ • Q.ι (e i) := by
  have h0 : α + β i ≠ 0 := by have := h.nonneg i; positivity
  have h1 : (α + β i)⁻¹ • e i = Q.sol α (Q.ι (e i)) := eq_sol hα fun v => by
    rw [map_smul, _root_.smul_apply, h.eigen, map_smul, real_inner_smul_left, smul_eq_mul]
    field_simp
    ring
  rw [res_apply, ← h1, map_smul]

/-- The coefficients of the semigroup decay exponentially. -/
theorem inner_heat (h : Q.IsSpectrum β e) (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H)
    (i : ℕ) : ⟪Q.heat t f, Q.ι (e i)⟫ = Real.exp (-(t * β i)) * ⟪f, Q.ι (e i)⟫ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [heat_zero hd]; simp
  let φ : ℝ → ℝ := fun s => Real.exp (s * β i) * ⟪Q.heat s f, Q.ι (e i)⟫
  have hcont : ContinuousOn φ (Icc 0 t) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ((continuousOn_heat hd f).mono Icc_subset_Ici_self).inner continuousOn_const
  have hder (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt φ 0 s := by
    obtain ⟨u, hu, hu'⟩ := heat_weak hd f hs.1
    have h1 : HasDerivAt (fun s => Real.exp (s * β i)) (Real.exp (s * β i) * β i) s := by
      simpa using ((hasDerivAt_id s).mul_const (β i)).exp
    refine (h1.mul (hu' (e i))).congr_deriv ?_
    rw [Q.symm, h.eigen, hu, real_inner_comm (Q.heat s f)]
    ring
  obtain ⟨s, hs, h1⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) ht hcont hder
  have h2 : φ t = φ 0 := by
    have h3 : t - 0 ≠ 0 := by linarith
    have h4 := (div_eq_zero_iff.1 h1.symm).resolve_right h3
    linarith
  have h3 : φ 0 = ⟪f, Q.ι (e i)⟫ := by simp [φ, heat_zero hd]
  rw [← h3, ← h2]
  simp only [φ]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- The semigroup acts on eigenvectors by `exp (-t β i)`. -/
theorem heat_eigenvector (h : Q.IsSpectrum β e) (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t)
    (i : ℕ) : Q.heat t (Q.ι (e i)) = Real.exp (-(t * β i)) • Q.ι (e i) := by
  refine ext_inner_left ℝ fun f => ?_
  rw [← heat_symm hd ht, h.inner_heat hd ht, real_inner_smul_right]

/-- Spectral expansion of the semigroup. -/
theorem hasSum_heat (h : Q.IsSpectrum β e) (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) (f : H) :
    HasSum (fun i => (Real.exp (-(t * β i)) * ⟪f, Q.ι (e i)⟫) • Q.ι (e i)) (Q.heat t f) :=
  (h.hasSum_expansion (Q.heat t f)).congr_fun fun i => by rw [h.inner_heat hd ht]

/-- Exponential decay on the orthogonal complement of the first `i` eigenvectors. -/
theorem norm_heat_le (h : Q.IsSpectrum β e) (hd : DenseRange Q.ι) {t : ℝ} (ht : 0 ≤ t) {i : ℕ}
    {f : H} (hf : ∀ j < i, ⟪f, Q.ι (e j)⟫ = 0) :
    ‖Q.heat t f‖ ≤ Real.exp (-(t * β i)) * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun j => ?_) (h.hasSum_inner_sq (Q.heat t f))
    ((h.hasSum_inner_sq f).mul_left (Real.exp (-(t * β i)) ^ 2))
  rw [h.inner_heat hd ht, mul_pow]
  rcases lt_or_ge j i with hj | hj
  · rw [hf j hj]; simp
  · have := h.mono hj
    gcongr

end Heat

end IsSpectrum

end ClosedForm

end ReflectedFiber.Neumann
