import ReflectedFiber.Applications.ThinMargins
import ReflectedFiber.Consequences.Asymptotics
import ReflectedFiber.Consequences.Period
import ReflectedFiber.Consequences.Scaling.Body

/-!
# Two chains with a common limit body

`paper/transport.tex`, "Ratios on a common body". If the effective matrices of two families are the
scalars `D₀`, `D₁` on isometric copies of one body, all times are inversely proportional to the
scalar. The worst starting point does not have to be located.

* `tendsto_mixTime`, `tendsto_relaxTime`: the limits of one family in terms of the unit speed heat
  flow on a fixed body `K`.
* `blockIso`: thin-margin families with the same surviving margins have a common body, whatever the
  numbers of additional rows and columns.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.UnitMargins

open Filter Topology Set Body Contract
open scoped RealInnerProductSpace

section Unit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isPosDef_smul {D : ℝ} (hD : 0 < D) : IsPosDef (D • ContinuousLinearMap.id ℝ V) where
  symm v w := by simp [real_inner_smul_left, real_inner_smul_right]
  pos v hv := by
    have := mul_pos hD (real_inner_self_pos.2 hv)
    simpa [real_inner_smul_left] using this

/-- Multiplying the generator by a scalar multiplies the eigenvalues. -/
theorem isSpectrum_time {C : V →L[ℝ] V} {β : ℕ → ℝ} {u : ℕ → V → ℝ} (h : IsSpectrum K C β u)
    {a : ℝ} (ha : 0 < a) : IsSpectrum K (a • C) (fun i => a * β i) u where
  mono _ _ hij := mul_le_mul_of_nonneg_left (h.mono hij) ha.le
  tendsto := h.tendsto.const_mul_atTop ha
  continuousOn := h.continuousOn
  eigen i := by
    obtain ⟨G, h1, h2⟩ := h.eigen i
    refine ⟨G, h1, fun v Gv hv => ?_⟩
    rw [mul_assoc, ← h2 v Gv hv, form, form, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
    exact real_inner_smul_left _ _ _
  orthonormal := h.orthonormal
  complete := h.complete

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {K' : Set W}

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
private theorem scalar_chart (e : V ≃ₗᵢ[ℝ] W) (D : ℝ) (w : W) :
    (D • ContinuousLinearMap.id ℝ W) w = e.toContinuousLinearEquiv
      ((D • ContinuousLinearMap.id ℝ V)
        ((e.toContinuousLinearEquiv : V →L[ℝ] W).adjoint w)) := by
  have h : (e.toContinuousLinearEquiv : V →L[ℝ] W).adjoint w = e.symm w := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (e.symm.inner_map_eq_flip w v).symm
  rw [h]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] in
private theorem chart_preimage (e : V ≃ₗᵢ[ℝ] W) (he : ∀ v, v ∈ K ↔ e v ∈ K') :
    Neumann.chart e.toContinuousLinearEquiv 0 ⁻¹' K' = K := by
  ext v
  simp [he v]

/-- The mixing times of `D Δ` on an isometric copy of `K` are those of `Δ` on `K` divided by `D`. -/
theorem mixTime_eq (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (e : V ≃ₗᵢ[ℝ] W) (he : ∀ v, v ∈ K ↔ e v ∈ K') {q : ℝ → V → V → ℝ} {q' : ℝ → W → W → ℝ}
    (hq : IsHeatKernel K (ContinuousLinearMap.id ℝ V) q) {D : ℝ} (hD : 0 < D)
    (hq' : IsHeatKernel K' (D • ContinuousLinearMap.id ℝ W) q') (ε : ℝ) :
    mixTime K' q' ε = mixTime K q ε / D := by
  have h1 := Neumann.isHeatKernel_comp_chart e.toContinuousLinearEquiv 0 (scalar_chart e D) hq'
  have h2 (t : ℝ) : worstTV K' q' t = worstTV K (fun t x y =>
      q' t (Neumann.chart e.toContinuousLinearEquiv 0 x)
        (Neumann.chart e.toContinuousLinearEquiv 0 y)) t := by
    have h3 := Neumann.tv_comp_chart e.toContinuousLinearEquiv 0 (K := K') q' t
    rw [chart_preimage e he] at h3
    have hs : Function.Surjective fun x : K => (⟨e x, (he x).1 x.2⟩ : K') := fun y =>
      ⟨⟨e.symm y, (he _).2 (by simp)⟩, Subtype.ext (by simp)⟩
    rw [worstTV, worstTV, ← hs.iSup_comp]
    refine iSup_congr fun x => ?_
    rw [h3]
    simp
  rw [chart_preimage e he] at h1
  rw [← Period.mixTime_smul hD, Scaling.mixTime_congr hK hc hi (isPosDef_smul hD)
    (Period.isHeatKernel_smul hq hD) h1]
  simp only [mixTime, h2]

/-- The eigenvalues of `D Δ` on an isometric copy of `K`. -/
theorem spectrum_eq (e : V ≃ₗᵢ[ℝ] W) (he : ∀ v, v ∈ K ↔ e v ∈ K') {β β' : ℕ → ℝ}
    {u : ℕ → V → ℝ} {u' : ℕ → W → ℝ} (h : IsSpectrum K (ContinuousLinearMap.id ℝ V) β u) {D : ℝ}
    (hD : 0 < D) (h' : IsSpectrum K' (D • ContinuousLinearMap.id ℝ W) β' u') (i : ℕ) :
    β' i = D * β i := by
  have h1 := Neumann.isSpectrum_comp_chart e.toContinuousLinearEquiv 0 (scalar_chart e D) h'
  rw [chart_preimage e he] at h1
  exact congrFun (Neumann.isSpectrum_unique (isPosDef_smul hD) h1 (isSpectrum_time h hD)) i

variable {m n : ℕ} {A : MoveData m n} {F : FiberFamily A} (S : ScalingLimit F)
  (Λ : BoundedLabels F) {D : ℝ} (hC : IsEffective S Λ (D • ContinuousLinearMap.id ℝ S.V))
  (e : V ≃ₗᵢ[ℝ] S.V) (he : ∀ v, v ∈ K ↔ e v ∈ S.body)

include hC in
theorem speed_pos : 0 < D := by
  have := Profile.nontrivial_V S
  obtain ⟨v, hv⟩ := exists_ne (0 : S.V)
  have h := hC.pos v hv
  have h1 : ⟪(D • ContinuousLinearMap.id ℝ S.V) v, v⟫ = D * ⟪v, v⟫ :=
    real_inner_smul_left (F := S.V) v v D
  rw [h1] at h
  exact pos_of_mul_pos_left h real_inner_self_nonneg

include hC he in
/-- **Fixed accuracy.** `T_L(ε) / L²` converges to the unit speed mixing time divided by `D`. -/
theorem tendsto_mixTime (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {q : ℝ → V → V → ℝ} (hq : IsHeatKernel K (ContinuousLinearMap.id ℝ V) q) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1) : Tendsto (fun k => (F.mixTime k ε : ℝ) / (F.scale k : ℝ) ^ 2) atTop
      (𝓝 (mixTime K q ε / D)) ∧ 0 < mixTime K q ε := by
  have hD := speed_pos S Λ hC
  obtain ⟨q', hq', hp⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S) hC.toIsPosDef
  have h2 := mixTime_eq hK hc hi e he hq hD hq' ε
  have h3 := NoCutoff.tendsto_mixTime hq' hp (Kernel.kernelLimit S Λ hC hq') h0 h1
  have h4 := (NoCutoff.mixTime_spec hq' hp h0 h1).1
  rw [h2] at h3 h4
  exact ⟨h3, (div_pos_iff_of_pos_right hD).1 h4⟩

include hC he in
/-- **Relaxation time.** `t_rel / L²` converges to `1 / (D β₁)`, where `β₁` is the first positive
eigenvalue at unit speed. -/
theorem tendsto_relaxTime {β : ℕ → ℝ} {u : ℕ → V → ℝ}
    (hs : IsSpectrum K (ContinuousLinearMap.id ℝ V) β u) :
    Tendsto (fun k => relaxTime F k / (F.scale k : ℝ) ^ 2) atTop (𝓝 ((β 1)⁻¹ / D)) ∧ 0 < β 1 := by
  have hD := speed_pos S Λ hC
  have := Profile.nontrivial_V S
  obtain ⟨β', u', hs'⟩ := Neumann.exists_isSpectrum hC.toIsPosDef S.isCompact_body
    (Profile.convex_body S) (Columns.interior_nonempty S)
  obtain ⟨h1, h2⟩ := Spectrum.first_eigenvalue S Λ hC hs'
  rw [spectrum_eq e he hs hD hs' 1] at h1 h2
  have h3 : 0 < β 1 := (mul_pos_iff_of_pos_left hD).1 h1
  refine ⟨?_, h3⟩
  have h4 := h2.inv₀ h1.ne'
  rw [mul_inv, mul_comm, ← div_eq_mul_inv] at h4
  refine h4.congr fun k => ?_
  have hL : (F.scale k : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (F.scale_cast_pos k).ne'
  rw [relaxTime, div_right_comm, div_self hL, one_div]

end Unit

/-! ### The common body of two thin-margin families -/

section Block

open ThinMargins ThinMargins.ThinMarginData

variable {r s : ℕ}

theorem sum_castLE {k n : ℕ} (h : k ≤ n) (f : Fin n → ℝ) (hf : ∀ i : Fin n, ¬i.1 < k → f i = 0) :
    ∑ i, f i = ∑ i : Fin k, f (Fin.castLE h i) := by
  symm
  refine Finset.sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn (by simp)
    (fun i _ hi => hf i fun h1 => hi ⟨⟨i.1, h1⟩, by simp, Fin.ext rfl⟩) fun _ _ => rfl

/-- Copy the `r × s` block of a table of size `R × S` to a table of size `R' × S'`. -/
def blockMap {R S : ℕ} (hr : r ≤ R) (hs : s ≤ S) (R' S' : ℕ) : E (R * S) →ₗ[ℝ] E (R' * S') where
  toFun x := WithLp.toLp 2 fun a =>
    if h : ((cellEquiv R' S').symm a).1.1 < r ∧ ((cellEquiv R' S').symm a).2.1 < s then
      x (cellEquiv R S (Fin.castLE hr ⟨_, h.1⟩, Fin.castLE hs ⟨_, h.2⟩)) else 0
  map_add' x y := by
    ext a
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c x := by
    ext a
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable {R S R' S' : ℕ} (hr : r ≤ R) (hs : s ≤ S) (hr' : r ≤ R') (hs' : s ≤ S')

theorem blockMap_block (x : E (R * S)) (i : Fin r) (j : Fin s) :
    blockMap hr hs R' S' x (cellEquiv R' S' (Fin.castLE hr' i, Fin.castLE hs' j)) =
      x (cellEquiv R S (Fin.castLE hr i, Fin.castLE hs j)) := by
  simp [blockMap, Fin.castLE]

theorem blockMap_out (x : E (R * S)) (i : Fin R') (j : Fin S') (h : ¬(i.1 < r ∧ j.1 < s)) :
    blockMap hr hs R' S' x (cellEquiv R' S' (i, j)) = 0 := by
  simp [blockMap, h]

/-- Vectors supported in the block are determined by the block. -/
theorem ext_block {x y : E (R * S)}
    (hx : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → x (cellEquiv R S (i, j)) = 0)
    (hy : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → y (cellEquiv R S (i, j)) = 0)
    (h : ∀ (i : Fin r) (j : Fin s), x (cellEquiv R S (Fin.castLE hr i, Fin.castLE hs j)) =
      y (cellEquiv R S (Fin.castLE hr i, Fin.castLE hs j))) : x = y := by
  ext a
  obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv R S).surjective a
  by_cases hij : i.1 < r ∧ j.1 < s
  · exact h ⟨i.1, hij.1⟩ ⟨j.1, hij.2⟩
  · rw [hx i j hij, hy i j hij]

theorem blockMap_blockMap {x : E (R * S)}
    (hx : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → x (cellEquiv R S (i, j)) = 0) :
    blockMap hr' hs' R S (blockMap hr hs R' S' x) = x :=
  ext_block hr hs (blockMap_out hr' hs' _) hx fun i j => by
    rw [blockMap_block hr' hs' hr hs, blockMap_block hr hs hr' hs']

include hr' hs' in
theorem blockMap_mem {x : E (R * S)} (hx : x ∈ blockZeroSubspace r R s S) :
    blockMap hr hs R' S' x ∈ blockZeroSubspace r R' s S' := by
  refine ⟨blockMap_out hr hs x, fun i => ?_, fun j => ?_⟩
  · by_cases hi : i.1 < r
    · rw [sum_castLE hs' _ fun j hj => blockMap_out hr hs x i j fun h => hj h.2,
        ← hx.2.1 (Fin.castLE hr ⟨i.1, hi⟩), sum_castLE hs _ fun j hj => hx.1 _ j fun h => hj h.2]
      exact Finset.sum_congr rfl fun j _ => blockMap_block hr hs hr' hs' x ⟨i.1, hi⟩ j
    · exact Finset.sum_eq_zero fun j _ => blockMap_out hr hs x i j fun h => hi h.1
  · by_cases hj : j.1 < s
    · rw [sum_castLE hr' _ fun i hi => blockMap_out hr hs x i j fun h => hi h.1,
        ← hx.2.2 (Fin.castLE hs ⟨j.1, hj⟩), sum_castLE hr _ fun i hi => hx.1 i _ fun h => hi h.1]
      exact Finset.sum_congr rfl fun i _ => blockMap_block hr hs hr' hs' x i ⟨j.1, hj⟩
    · exact Finset.sum_eq_zero fun i _ => blockMap_out hr hs x i j fun h => hj h.2

theorem norm_sq_block {x : E (R * S)}
    (hx : ∀ (i : Fin R) (j : Fin S), ¬(i.1 < r ∧ j.1 < s) → x (cellEquiv R S (i, j)) = 0) :
    ‖x‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin s,
      x (cellEquiv R S (Fin.castLE hr i, Fin.castLE hs j)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (cellEquiv R S).sum_comp, Fintype.sum_prod_type,
    sum_castLE hr]
  · refine Finset.sum_congr rfl fun i _ => sum_castLE hs _ fun j hj => ?_
    rw [hx _ j fun h => hj h.2, zero_pow two_ne_zero]
  · refine fun i hi => Finset.sum_eq_zero fun j _ => ?_
    rw [hx i j fun h => hi h.1, zero_pow two_ne_zero]

include hr' hs' in
theorem norm_blockMap {x : E (R * S)} (hx : x ∈ blockZeroSubspace r R s S) :
    ‖blockMap hr hs R' S' x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_block hr' hs' (blockMap_out hr hs x), norm_sq_block hr hs hx.1]
  simp only [blockMap_block hr hs hr' hs']

variable {M N M' N' : ℕ} (d : ThinMarginData r M R s N S) (d' : ThinMarginData r M' R' s N' S')

/-- The tangent spaces of two families with the same surviving block. -/
def blockIso : d.tailScalingLimit.V ≃ₗᵢ[ℝ] d'.tailScalingLimit.V where
  toFun v := ⟨blockMap d.hrR d.hsS R' S' v, by
    rw [tailScalingLimit_V_eq]
    exact blockMap_mem d.hrR d.hsS d'.hrR d'.hsS (d.tailScalingLimit_V_eq ▸ v.2)⟩
  invFun v := ⟨blockMap d'.hrR d'.hsS R S v, by
    rw [tailScalingLimit_V_eq]
    exact blockMap_mem d'.hrR d'.hsS d.hrR d.hsS (d'.tailScalingLimit_V_eq ▸ v.2)⟩
  map_add' u v := Subtype.ext (map_add _ _ _)
  map_smul' c v := Subtype.ext (map_smul _ _ _)
  left_inv v := Subtype.ext (blockMap_blockMap _ _ _ _
    (show (v : E (R * S)) ∈ blockZeroSubspace r R s S from d.tailScalingLimit_V_eq ▸ v.2).1)
  right_inv v := Subtype.ext (blockMap_blockMap _ _ _ _
    (show (v : E (R' * S')) ∈ blockZeroSubspace r R' s S' from d'.tailScalingLimit_V_eq ▸ v.2).1)
  norm_map' v := norm_blockMap d.hrR d.hsS d'.hrR d'.hsS (d.tailScalingLimit_V_eq ▸ v.2)

variable {d d'}

theorem blockMap_polytope (hα : d.α = d'.α) (hβ : d.β = d'.β) {x : E (R * S)}
    (hx : x ∈ d.transportPolytope) : blockMap d.hrR d.hsS R' S' x ∈ d'.transportPolytope := by
  refine ⟨fun a => ?_, blockMap_out _ _ x, fun i => ?_, fun j => ?_⟩
  · simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact hx.1 _
    · exact le_rfl
  · simp only [blockMap_block d.hrR d.hsS d'.hrR d'.hsS, hx.2.2.1, hα]
  · simp only [blockMap_block d.hrR d.hsS d'.hrR d'.hsS, hx.2.2.2, hβ]

theorem blockMap_interiorPoint (hα : d.α = d'.α) (hβ : d.β = d'.β) :
    blockMap d.hrR d.hsS R' S' d.interiorPoint = d'.interiorPoint :=
  ext_block d'.hrR d'.hsS (blockMap_out _ _ _) d'.interiorPoint_mem.2.1 fun i j => by
    rw [blockMap_block d.hrR d.hsS d'.hrR d'.hsS]
    simp [totalMass, hα, hβ]

private theorem mem_limitBody {x : E (R * S)} :
    x ∈ d.limitBody ↔ x + d.interiorPoint ∈ d.transportPolytope :=
  ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨_, h, add_sub_cancel_right _ _⟩⟩

private theorem blockIso_mem_aux (hα : d.α = d'.α) (hβ : d.β = d'.β) (v : d.tailScalingLimit.V)
    (h : v ∈ d.tailScalingLimit.body) : blockIso d d' v ∈ d'.tailScalingLimit.body := by
  have h1 := blockMap_polytope hα hβ (mem_limitBody.1 h)
  rw [map_add, blockMap_interiorPoint hα hβ] at h1
  exact mem_limitBody.2 (show (blockIso d d' v : E (R' * S')) + d'.interiorPoint ∈ _ from h1)

/-- **The common body.** The isometry identifies the two limiting domains as soon as the surviving
margins have the same limits. -/
theorem blockIso_mem (hα : d.α = d'.α) (hβ : d.β = d'.β) (v : d.tailScalingLimit.V) :
    v ∈ d.tailScalingLimit.body ↔ blockIso d d' v ∈ d'.tailScalingLimit.body := by
  refine ⟨blockIso_mem_aux hα hβ v, fun h => ?_⟩
  have h1 := blockIso_mem_aux hα.symm hβ.symm _ h
  have h2 : blockIso d' d (blockIso d d' v) = v := (blockIso d d').symm_apply_apply v
  rwa [h2] at h1

private theorem ratio_eq {a D D' : ℝ} (ha : 0 < a) (hD : 0 < D) (hD' : 0 < D') :
    a / D' / (a / D) = D / D' := by field_simp

theorem tendsto_of_tail {f : ℕ → ℝ} {a : ℝ} (k₀ : ℕ)
    (h : Tendsto (fun k => f (k + k₀)) atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) :=
  (tendsto_add_atTop_iff_nat k₀).1 h

variable {D D' : ℝ}
  (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels (D • ContinuousLinearMap.id ℝ _))
  (hC' : IsEffective d'.tailScalingLimit d'.tailBoundedLabels (D' • ContinuousLinearMap.id ℝ _))
  (hα : d.α = d'.α) (hβ : d.β = d'.β) (hL : d.scale = d'.scale)

include hC hC' hα hβ hL in
/-- **Ratio of the mixing times** at every fixed accuracy, for the full families. -/
theorem mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (d'.family.mixTime k ε : ℝ) / d.family.mixTime k ε) atTop (𝓝 (D / D')) := by
  let S := d.tailScalingLimit
  have hD := speed_pos _ _ hC
  have hD' := speed_pos _ _ hC'
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel S.isCompact_body (Profile.convex_body S)
    (Columns.interior_nonempty S)
    (show IsPosDef (ContinuousLinearMap.id ℝ S.V) by simpa using isPosDef_smul (V := S.V) one_pos)
  obtain ⟨a, h2⟩ := tendsto_mixTime _ _ hC (LinearIsometryEquiv.refl ℝ _) (fun _ => Iff.rfl)
    S.isCompact_body (Profile.convex_body S) (Columns.interior_nonempty S) hq h0 h1
  obtain ⟨a', -⟩ := tendsto_mixTime _ _ hC' (blockIso d d') (blockIso_mem hα hβ)
    S.isCompact_body (Profile.convex_body S) (Columns.interior_nonempty S) hq h0 h1
  have b : Tendsto (fun k => (d.family.mixTime k ε : ℝ) / (d.scale k : ℝ) ^ 2) atTop _ :=
    tendsto_of_tail d.tailIndex a
  have b' : Tendsto (fun k => (d'.family.mixTime k ε : ℝ) / (d'.scale k : ℝ) ^ 2) atTop _ :=
    tendsto_of_tail d'.tailIndex a'
  have h3 := b'.div b (div_pos h2 hD).ne'
  rw [ratio_eq h2 hD hD'] at h3
  refine h3.congr fun k => ?_
  rw [Pi.div_apply, ← hL]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (d.scale_pos k).ne')) _ _

include hC hC' hα hβ hL in
/-- **Ratio of the relaxation times.** -/
theorem relaxTime_ratio :
    Tendsto (fun k => relaxTime d'.family k / relaxTime d.family k) atTop (𝓝 (D / D')) := by
  let S := d.tailScalingLimit
  have hD := speed_pos _ _ hC
  have hD' := speed_pos _ _ hC'
  have := Profile.nontrivial_V S
  obtain ⟨β, u, hs⟩ := Neumann.exists_isSpectrum
    (show IsPosDef (ContinuousLinearMap.id ℝ S.V) by simpa using isPosDef_smul (V := S.V) one_pos)
    S.isCompact_body (Profile.convex_body S) (Columns.interior_nonempty S)
  obtain ⟨a, h2⟩ := tendsto_relaxTime _ _ hC (LinearIsometryEquiv.refl ℝ _) (fun _ => Iff.rfl) hs
  obtain ⟨a', -⟩ := tendsto_relaxTime _ _ hC' (blockIso d d') (blockIso_mem hα hβ) hs
  have b : Tendsto (fun k => relaxTime d.family k / (d.scale k : ℝ) ^ 2) atTop _ :=
    tendsto_of_tail d.tailIndex a
  have b' : Tendsto (fun k => relaxTime d'.family k / (d'.scale k : ℝ) ^ 2) atTop _ :=
    tendsto_of_tail d'.tailIndex a'
  have h3 := b'.div b (div_pos (inv_pos.2 h2) hD).ne'
  rw [ratio_eq (inv_pos.2 h2) hD hD'] at h3
  refine h3.congr fun k => ?_
  rw [Pi.div_apply, ← hL]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (d.scale_pos k).ne')) _ _

end Block

end ReflectedFiber.UnitMargins
