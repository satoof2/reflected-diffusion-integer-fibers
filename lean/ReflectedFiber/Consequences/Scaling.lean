import ReflectedFiber.Consequences.NoCutoff
import ReflectedFiber.Consequences.Scaling.Body
import ReflectedFiber.Consequences.Scaling.Fiber

/-!
# Which scale should be used?

The section of the same name in `paper/consequences.tex`.

* `bodyScaling` (`Scaling/Body.lean`): `Contract.BodyScaling K C` for a compact convex body with
  nonempty interior and a positive definite coefficient. Times are divided by `a²`, eigenvalues are
  multiplied by `a²`, the coefficient is unchanged.
* `scaleChange` (`Scaling/Fiber.lean`): `Contract.ScaleChange S`. Base points and span are unchanged.
* `rescaled_problem`: both together for the matrix of Theorem A. The matrix of the rescaled family
  is the same operator on the same span.
* `tendsto_mixTime_real`: the normalization by real numbers `r` with `r / L → a`.
* `accumulationValues`: `Contract.AccumulationValues F`. `mapClusterPt_iff` adds the converse, and
  `exists_subseq_tendsto` shows that no subsequence of the normalized times escapes to `0` or `∞`.

The scales of a `FiberFamily` are natural numbers. The largest coordinate range is one, see
`isMaxRange_rescale`. A proportional real scale is covered by `tendsto_hausdorffEDist_smul` and
`tendsto_mixTime_real`.

This file does not import `ReflectedFiber.Main`. It is not a `module` because
`ReflectedFiber.Kernel` is not one.
-/

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace ReflectedFiber.Scaling

open Body Contract

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-! ### The same operator on an equal subspace

`(rescaled S ..).V` and `S.V` are equal subspaces, but not by definition. -/

section Cast

variable {V V' : Submodule ℝ (E n)}

/-- The operator `C` on `V`, on an equal subspace `V'`. -/
noncomputable def castOp (h : V' = V) (C : V →L[ℝ] V) : V' →L[ℝ] V' :=
  ((LinearIsometryEquiv.ofEq V' V h).symm : V →L[ℝ] V') ∘L C ∘L
    (LinearIsometryEquiv.ofEq V' V h : V' →L[ℝ] V)

/-- `castOp h C` and `C` agree as maps of vectors of `ℝⁿ`. -/
theorem coe_castOp (h : V' = V) (C : V →L[ℝ] V) (v : V') :
    (castOp h C v : E n) = C ⟨v, h ▸ v.2⟩ := rfl

theorem castOp_rfl (C : V →L[ℝ] V) : castOp rfl C = C := by ext v; rfl

private theorem effective_cast (h : V' = V) {C : V →L[ℝ] V} {H : Finset (Fin n)}
    {Y : Finset (H → ℤ)} (hC : IsPosDef C)
    (hf : ∀ v, IsLeast (D.cellValues V H Y v) ⟪C v, v⟫) :
    IsPosDef (castOp h C) ∧ ∀ v, IsLeast (D.cellValues V' H Y v) ⟪castOp h C v, v⟫ := by
  subst h
  rw [castOp_rfl]
  exact ⟨hC, hf⟩

private theorem body_smul (K : Set (E n)) {a : ℝ} (ha : a ≠ 0) :
    {v : V | (v : E n) ∈ a⁻¹ • K} = a⁻¹ • {v : V | (v : E n) ∈ K} := by
  ext v
  refine (mem_inv_smul ha (x := (v : E n))).trans ?_
  exact (mem_inv_smul ha (K := {v : V | (v : E n) ∈ K}) (x := v)).symm

private theorem heatKernel_cast (h : V' = V) {C : V →L[ℝ] V} {K : Set (E n)} {a : ℝ} (ha : 0 < a)
    {q : ℝ → V → V → ℝ} (hq : IsHeatKernel {v : V | (v : E n) ∈ K} C q) :
    ∃ q', IsHeatKernel {v : V' | (v : E n) ∈ a⁻¹ • K} (castOp h C) q' ∧
      ∀ ε, mixTime {v : V' | (v : E n) ∈ a⁻¹ • K} q' ε =
        mixTime {v : V | (v : E n) ∈ K} q ε / a ^ 2 := by
  subst h
  rw [castOp_rfl, body_smul K ha.ne']
  exact ⟨_, isHeatKernel_smul ha hq, mixTime_smul ha q⟩

private theorem spectrum_cast (h : V' = V) {C : V →L[ℝ] V} {K : Set (E n)} {a : ℝ} (ha : 0 < a)
    {β : ℕ → ℝ} {u : ℕ → V → ℝ} (hs : IsSpectrum {v : V | (v : E n) ∈ K} C β u) :
    IsSpectrum {v : V' | (v : E n) ∈ a⁻¹ • K} (castOp h C) (fun i => a ^ 2 * β i)
      fun i x => u i (a • LinearIsometryEquiv.ofEq V' V h x) := by
  subst h
  rw [castOp_rfl, body_smul K ha.ne']
  exact isSpectrum_smul ha hs

end Cast

/-! ### The limiting problem in a proportional scale -/

section Rescaled

variable (S : ScalingLimit F) (Λ : BoundedLabels F) {C : S.V →L[ℝ] S.V}
  {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (ht : Tendsto s atTop atTop) {a : ℝ} (ha : 0 < a)
  (h : Tendsto (fun k => (s k : ℝ) / F.scale k) atTop (𝓝 a))

/-- `Contract.BodyScaling` for the body of a scaling limit. -/
theorem bodyScaling_body (hC : IsPosDef C) : BodyScaling S.body C :=
  bodyScaling S.isCompact_body (Profile.convex_body S) (Columns.interior_nonempty S) hC

/-- **Change of scale for the problem of Theorem A.** If `L̂ / L → a`, then in the scale `L̂`, with
the same base points,
* the effective matrix is the same operator on the same span,
* every limiting mixing time is divided by `a²`,
* the eigenvalues are multiplied by `a²`, and the eigenfunctions are composed with the dilation. -/
theorem rescaled_problem (hC : IsEffective S Λ C) :
    IsEffective (rescaled S s hs ht ha h) (rescaleLabels Λ s hs ht)
        (castOp (rescaled_V S s hs ht ha h) C) ∧
      (∀ q q', IsHeatKernel S.body C q →
        IsHeatKernel (rescaled S s hs ht ha h).body (castOp (rescaled_V S s hs ht ha h) C) q' →
        ∀ ε, mixTime (rescaled S s hs ht ha h).body q' ε = mixTime S.body q ε / a ^ 2) ∧
      ∀ β u, IsSpectrum S.body C β u →
        IsSpectrum (rescaled S s hs ht ha h).body (castOp (rescaled_V S s hs ht ha h) C)
          (fun i => a ^ 2 * β i)
          fun i x => u i (a • LinearIsometryEquiv.ofEq _ _ (rescaled_V S s hs ht ha h) x) := by
  have he := effective_cast (rescaled_V S s hs ht ha h) hC.toIsPosDef hC.formula
  refine ⟨⟨he.1, he.2⟩, fun q q' hq hq' ε => ?_, fun β u hu =>
    spectrum_cast (rescaled_V S s hs ht ha h) ha hu⟩
  obtain ⟨p, hp, e⟩ := heatKernel_cast (rescaled_V S s hs ht ha h) ha hq
  exact (mixTime_congr (ScalingLimit.isCompact_body _) (Profile.convex_body _) (Columns.interior_nonempty _)
    he.1 hq' hp ε).trans (e ε)

variable {S Λ}

/-- The mixing time divided by `r²`, for real numbers `r` with `r / L → a`. -/
theorem tendsto_mixTime_real (hC : IsEffective S Λ C) {q : ℝ → S.V → S.V → ℝ}
    (hq : IsHeatKernel S.body C q) {r : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : Tendsto (fun k => r k / F.scale k) atTop (𝓝 b)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (F.mixTime k ε : ℝ) / r k ^ 2) atTop (𝓝 (mixTime S.body q ε / b ^ 2)) := by
  refine ((NoCutoff.tendsto_mixTime hq (NoCutoff.kernelProperties hC hq)
    (Kernel.kernelLimit S Λ hC hq) h0 h1).div (hr.pow 2) (pow_ne_zero 2 hb.ne')).congr fun k => ?_
  change (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2 / (r k / F.scale k) ^ 2 = _
  rw [div_pow]
  exact div_div_div_cancel_right₀ (pow_pos (F.scale_cast_pos k) 2).ne' _ _

end Rescaled

/-! ### The largest coordinate range as the scale -/

section Accumulation

/-- The scale and the mixing time along a subsequence. -/
theorem ratio_subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) (k : ℕ) (ε : ℝ) :
    ((F.subseq φ hφ).mixTime k ε : ℝ) / ((F.subseq φ hφ).scale k : ℝ) ^ 2 =
      (F.mixTime (φ k) ε : ℝ) / (F.scale (φ k) : ℝ) ^ 2 := rfl

/-- The limiting problem of Theorem A and the limits of the normalized mixing times. -/
theorem exists_problem (S : ScalingLimit F) (Λ : BoundedLabels F) :
    ∃ (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ), IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧
      ∀ ε, 0 < ε → ε < 1 → 0 < mixTime S.body q ε ∧
        Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
          (𝓝 (mixTime S.body q ε)) := by
  obtain ⟨C, hC, -⟩ := Cell.theoremA S Λ
  obtain ⟨q, hq, hp⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef
  exact ⟨C, q, hC, hq, fun ε h0 h1 => ⟨(NoCutoff.mixTime_spec hq hp h0 h1).1,
    NoCutoff.tendsto_mixTime hq hp (Kernel.kernelLimit S Λ hC hq) h0 h1⟩⟩

/-- Convergent scaled fibers and classified labels along one subsequence. -/
theorem exists_data (h : IsMaxRange F) (base : ∀ k, F.State k) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (S : ScalingLimit (F.subseq φ hφ)),
      Nonempty (BoundedLabels (F.subseq φ hφ)) ∧ (∀ k, S.base k = base (φ k)) ∧
        1 ≤ Metric.diam S.K := by
  obtain ⟨φ, hφ, S, hb, hd⟩ := exists_scalingLimit h base
  obtain ⟨ψ, hψ, Λ⟩ := Cell.subsequenceExists (F.subseq φ hφ)
  exact ⟨φ ∘ ψ, hφ.comp hψ, S.subseq ψ hψ, Λ, fun k => hb (ψ k), hd⟩

/-- For every choice of feasible base points there are one subsequence and one limiting problem of
Theorem A, on a body of diameter at least one, that give the limit of the normalized mixing times at
every fixed accuracy. The limits are positive. -/
theorem exists_limit (h : IsMaxRange F) (base : ∀ k, F.State k) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (S : ScalingLimit (F.subseq φ hφ))
      (Λ : BoundedLabels (F.subseq φ hφ)) (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ),
      (∀ k, S.base k = base (φ k)) ∧ 1 ≤ Metric.diam S.K ∧
      IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧ ∀ ε, 0 < ε → ε < 1 →
        0 < mixTime S.body q ε ∧
        Tendsto (fun k => (F.mixTime (φ k) ε : ℝ) / (F.scale (φ k) : ℝ) ^ 2) atTop
          (𝓝 (mixTime S.body q ε)) := by
  obtain ⟨φ, hφ, S, ⟨Λ⟩, hb, hd⟩ := exists_data h base
  obtain ⟨C, q, hC, hq, hl⟩ := exists_problem S Λ
  refine ⟨φ, hφ, S, Λ, C, q, hb, hd, hC, hq, fun ε h0 h1 => ⟨(hl ε h0 h1).1, ?_⟩⟩
  simpa only [ratio_subseq] using (hl ε h0 h1).2

/-- Every subsequence of the normalized mixing times has a further subsequence with a positive
finite limit. -/
theorem exists_subseq_tendsto (h : IsMaxRange F) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε, 0 < ε → ε < 1 → ∃ τ, 0 < τ ∧
      Tendsto (fun k => (F.mixTime (ψ (φ k)) ε : ℝ) / (F.scale (ψ (φ k)) : ℝ) ^ 2) atTop (𝓝 τ) := by
  obtain ⟨φ, hφ, S, -, -, q, -, -, -, -, hl⟩ :=
    exists_limit (h.subseq ψ hψ) fun _ => Classical.arbitrary _
  refine ⟨φ, hφ, fun ε h0 h1 => ⟨_, (hl ε h0 h1).1, ?_⟩⟩
  simpa only [ratio_subseq] using (hl ε h0 h1).2

/-- **Accumulation values.** In the scale of the largest coordinate range, every accumulation value
of the normalized worst mixing time at a fixed accuracy is the mixing time of a limiting problem of
Theorem A along a subsequence. -/
theorem accumulationValues (F : FiberFamily D) : AccumulationValues F := by
  intro h ε τ h0 h1 hτ
  obtain ⟨ψ, hψ, hl⟩ := hτ.tendsto_subseq
  obtain ⟨φ, hφ, S, ⟨Λ⟩, -, -⟩ :=
    exists_data (IsMaxRange.subseq h ψ hψ) fun _ => Classical.arbitrary _
  let S' : ScalingLimit (F.subseq (ψ ∘ φ) (hψ.comp hφ)) := S
  let Λ' : BoundedLabels (F.subseq (ψ ∘ φ) (hψ.comp hφ)) := Λ
  obtain ⟨C, q, hC, hq, hφl⟩ := exists_problem S' Λ'
  refine ⟨ψ ∘ φ, hψ.comp hφ, S', Λ', C, q, hC, hq, ?_⟩
  have h2 := (hφl ε h0 h1).2
  simp only [ratio_subseq] at h2
  exact tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) h2

/-- The accumulation values are exactly the mixing times of the limiting problems of Theorem A along
subsequences. -/
theorem mapClusterPt_iff (h : IsMaxRange F) {ε τ : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    MapClusterPt τ atTop (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) ↔
      ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (S : ScalingLimit (F.subseq φ hφ))
        (Λ : BoundedLabels (F.subseq φ hφ)) (C : S.V →L[ℝ] S.V) (q : ℝ → S.V → S.V → ℝ),
        IsEffective S Λ C ∧ IsHeatKernel S.body C q ∧ τ = mixTime S.body q ε := by
  refine ⟨accumulationValues F h ε τ h0 h1, ?_⟩
  rintro ⟨φ, hφ, S, Λ, C, q, hC, hq, rfl⟩
  have hl := NoCutoff.tendsto_mixTime hq (NoCutoff.kernelProperties hC hq)
    (Kernel.kernelLimit S Λ hC hq) h0 h1
  simp only [ratio_subseq] at hl
  exact MapClusterPt.of_comp hφ.tendsto_atTop hl.mapClusterPt

end Accumulation

end ReflectedFiber.Scaling
