import ReflectedFiber.Applications.SquareMesh
import ReflectedFiber.Applications.ThinMargins
import ReflectedFiber.Applications.UniformThreshold
import ReflectedFiber.Applications.UnitMargins.Compare
import ReflectedFiber.Consequences.Period

/-! The boundary condition and the clock of the square tables (`paper/evolution.tex`, chapter 74).

`heat k` is the Neumann heat kernel of `Δ` on the Birkhoff polytope in the centered coordinates
`SquareBridge.V k`, relative to normalized volume. The effective matrix of the tables is
`d⁻¹ • id` with `d = (k-1)^2` (`effective`), so the walk at time `⌊n² t⌋` has the limit
`heat k (t/d)` (`kernel_identified`). -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open Filter Set MeasureTheory Topology ThinMargins SquareMesh
open SquareBridge (relativeBody translate center bodyUniform identity_mem)
open scoped RealInnerProductSpace

variable (k : ℕ) [Nontrivial (Fin k)]

theorem k_pos : 0 < k := by have := side k; omega

theorem d_pos : (0:ℝ) < SquareBridge.d k := SquareBridge.dim_pos (side k)

theorem d_cast : (SquareBridge.d k : ℝ) = ((k:ℝ)-1)*((k:ℝ)-1) := by
  have h : 1 ≤ k := k_pos k
  rw [SquareBridge.d, Nat.cast_pow, Nat.cast_sub h, Nat.cast_one, sq]

/-! ### The heat kernel on the polytope -/

theorem interior_nonempty : (interior (relativeBody k 1)).Nonempty :=
  ⟨0, SquareBridge.zero_mem_interior_relativeBody (k_pos k) one_pos⟩

theorem nontrivial_V : Nontrivial (SquareBridge.V k) := by
  apply Module.nontrivial_of_finrank_pos (R := ℝ)
  rw [SquareBridge.finrank_V]
  exact_mod_cast d_pos k

omit [Nontrivial (Fin k)] in
theorem isPosDef_id : Body.IsPosDef (ContinuousLinearMap.id ℝ (SquareBridge.V k)) := by
  simpa using UnitMargins.isPosDef_smul (V := SquareBridge.V k) one_pos

theorem exists_heat : ∃ q : ℝ → SquareBridge.V k → SquareBridge.V k → ℝ,
    Body.IsHeatKernel (relativeBody k 1) (ContinuousLinearMap.id ℝ _) q := by
  have := nontrivial_V k
  obtain ⟨q,hq,-⟩ := NeumannKernel.exists_heatKernel (SquareBridge.compact_relativeBody k 1)
    (SquareBridge.convex_relativeBody k 1) (interior_nonempty k) (isPosDef_id k)
  exact ⟨q,hq⟩

/-- The heat kernel of `Δ` with normal reflection on the polytope, relative to normalized volume. -/
def heat : ℝ → SquareBridge.V k → SquareBridge.V k → ℝ := (exists_heat k).choose

theorem heat_spec : Body.IsHeatKernel (relativeBody k 1) (ContinuousLinearMap.id ℝ _) (heat k) :=
  (exists_heat k).choose_spec

/-- The choice in `heat` is irrelevant. -/
theorem heat_unique {q : ℝ → SquareBridge.V k → SquareBridge.V k → ℝ}
    (hq : Body.IsHeatKernel (relativeBody k 1) (ContinuousLinearMap.id ℝ _) q) {t : ℝ} (ht : 0 < t)
    {x y : SquareBridge.V k} (hx : x ∈ relativeBody k 1) (hy : y ∈ relativeBody k 1) :
    q t x y = heat k t x y :=
  hq.eq (SquareBridge.compact_relativeBody k 1) (SquareBridge.convex_relativeBody k 1)
    (interior_nonempty k) (isPosDef_id k) (heat_spec k) ht hx hy

/-- Centered coordinates of a point of the polytope; the projection only matters outside. -/
def rel (x : SquareBridge.E k) : SquareBridge.V k :=
  (SquareBridge.V k).orthogonalProjectionOnto (x - center k 1)

omit [Nontrivial (Fin k)] in
theorem continuous_rel : Continuous (rel k) :=
  (ContinuousLinearMap.continuous _).comp (continuous_id.sub continuous_const)

omit [Nontrivial (Fin k)] in
@[simp] theorem rel_translate (v : SquareBridge.V k) : rel k (translate 1 v) = v := by
  rw [rel, coe_translate, add_sub_cancel_left]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v

omit [Nontrivial (Fin k)] in
theorem translate_rel {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    translate 1 (rel k x) = x := by
  rw [← SquareBridge.translate_image] at hx
  obtain ⟨v,-,rfl⟩ := hx
  rw [rel_translate]

omit [Nontrivial (Fin k)] in
theorem rel_mem {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    rel k x ∈ relativeBody k 1 := by
  change translate 1 (rel k x) ∈ SquareBridge.Body k 1
  rwa [translate_rel k hx]

/-- The density `h_t(x,y)` of chapter 74 at points of the polytope. -/
def heatE (t : ℝ) (x y : SquareBridge.E k) : ℝ := heat k t (rel k x) (rel k y)

/-! ### The effective matrix -/

private theorem symm_eq_smul_id {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C : V →L[ℝ] V} (hsymm : ∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫)
    {D : ℝ} (hquad : ∀ v, ⟪C v, v⟫ = D * ‖v‖ ^ 2) : C = D • ContinuousLinearMap.id ℝ V := by
  have hsym : ((C - D • ContinuousLinearMap.id ℝ V : V →L[ℝ] V) : V →ₗ[ℝ] V).IsSymmetric := by
    intro v w
    simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hsymm v w]
  have h0 := hsym.inner_map_self_eq_zero.1 fun v => by
    simp [inner_sub_left, real_inner_smul_left, hquad v]
  exact sub_eq_zero.1 (ContinuousLinearMap.coe_injective h0)

variable {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)

/-- **The clock.** The effective matrix of the square tables is `d⁻¹ • id` in the Frobenius
metric. -/
theorem effective : IsEffective (limit k hN hlim) (labels k hN hlim)
    ((SquareBridge.d k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (limit k hN hlim).V) := by
  have h0 : ∀ g ∈ (data k).moves, restr (labels k hN hlim).H g = 0 := fun g _ => by
    funext ⟨a,ha⟩
    exact absurd ha (Finset.notMem_empty a)
  obtain ⟨C,hC,hloop⟩ := loopFormula (limit k hN hlim) (labels k hN hlim) h0
  suffices h : C = (SquareBridge.d k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (limit k hN hlim).V from h ▸ hC
  refine symm_eq_smul_id hC.symm fun v => ?_
  obtain ⟨u,hu,huv⟩ : (v : E (k*k)) ∈ (SquareBridge.V k).map
      (coords k).toLinearEquiv.toLinearMap := by rw [← limit_V k hN hlim]; exact v.2
  have huv : coords k u = v := huv
  have hrow (i : Fin k) : ∑ j, (v : E (k*k)) (cellEquiv k k (i,j)) = 0 := by
    simp only [← huv, coords_apply]; exact hu.1 i
  have hcol (j : Fin k) : ∑ i, (v : E (k*k)) (cellEquiv k k (i,j)) = 0 := by
    simp only [← huv, coords_apply]; exact hu.2 j
  have hf := tableMoves_frame_sum (side k) (side k) (v : E (k*k)) hrow hcol
  rw [hloop v (by rw [hf]; exact (limit k hN hlim).V.smul_mem _ v.2),
    tableMoves_sum_sq (side k) (side k) (v : E (k*k)) hrow hcol, tableMoveData_prob, d_cast]
  have h1 : (k:ℝ) ≠ 0 := by exact_mod_cast (k_pos k).ne'
  have h2 : (k:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast side k
    linarith
  change _ * (_ * ‖(v : E (k*k))‖^2) = _ * ‖(v : E (k*k))‖^2
  field_simp

/-! ### Transport to the body of the scaling limit -/

/-- The affine isometry from the limit space to the centered coordinates. -/
def unshift : (limit k hN hlim).V ≃ₜ SquareBridge.V k :=
  Neumann.chart (iso k hN hlim).symm.toContinuousLinearEquiv
    (-⟨_, sub_mem_V k (center_mem k) (identity_mem k)⟩)

theorem unshift_shiftIso (u : SquareBridge.V k) :
    unshift k hN hlim (shiftIso k hN hlim u) = u := by
  rw [unshift, Neumann.chart_apply]
  change _ + (iso k hN hlim).symm (iso k hN hlim _) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  abel

theorem unshift_preimage : unshift k hN hlim ⁻¹' relativeBody k 1 = (limit k hN hlim).body := by
  ext v
  obtain ⟨u,rfl⟩ : ∃ u, shiftIso k hN hlim u = v :=
    ⟨unshift k hN hlim v, (unshift k hN hlim).injective (unshift_shiftIso k hN hlim _)⟩
  rw [mem_preimage, unshift_shiftIso, ← shiftIso_preimage k hN hlim, mem_preimage]

theorem unshift_fwd {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    unshift k hN hlim (fwd k hN hlim x) = rel k x := by
  have h : shiftIso k hN hlim (rel k x) = fwd k hN hlim x := by
    have hm : shiftIso k hN hlim (rel k x) ∈ (limit k hN hlim).body := by
      have := rel_mem k hx
      rwa [← shiftIso_preimage k hN hlim] at this
    rw [← fwd_back k hN hlim hm, back_shiftIso, translate_rel k hx]
  rw [← h, unshift_shiftIso]

/-- The heat kernel with generator `d⁻¹ Δ` on the body of the scaling limit. -/
def limitHeat (t : ℝ) (x y : (limit k hN hlim).V) : ℝ :=
  heat k ((SquareBridge.d k : ℝ)⁻¹ * t) (unshift k hN hlim x) (unshift k hN hlim y)

theorem limitHeat_spec : Body.IsHeatKernel (limit k hN hlim).body
    ((SquareBridge.d k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (limit k hN hlim).V)
    (limitHeat k hN hlim) := by
  have h := Period.isHeatKernel_smul (heat_spec k) (inv_pos.2 (d_pos k))
  have h' := Neumann.isHeatKernel_comp_chart (iso k hN hlim).symm.toContinuousLinearEquiv
    (-⟨_, sub_mem_V k (center_mem k) (identity_mem k)⟩)
    (C' := (SquareBridge.d k : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (limit k hN hlim).V)
    (fun w => ?_) h
  · have e := unshift_preimage k hN hlim
    rw [unshift] at e
    rw [e] at h'
    exact h'
  · have ha : ((iso k hN hlim).symm.toContinuousLinearEquiv :
        (limit k hN hlim).V →L[ℝ] SquareBridge.V k).adjoint w = iso k hN hlim w := by
      refine ext_inner_right ℝ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact ((iso k hN hlim).inner_map_eq_flip w v).symm
    rw [ha]
    simp

theorem limitHeat_fwd (t : ℝ) {x y : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1)
    (hy : y ∈ SquareBridge.Body k 1) :
    limitHeat k hN hlim t (fwd k hN hlim x) (fwd k hN hlim y) =
      heatE k (t / SquareBridge.d k) x y := by
  rw [limitHeat, unshift_fwd k hN hlim hx, unshift_fwd k hN hlim hy, heatE, inv_mul_eq_div]

theorem tv_limitHeat (t : ℝ) (x : (limit k hN hlim).V) :
    Body.tv (limit k hN hlim).body (limitHeat k hN hlim) t x =
      Body.tv (relativeBody k 1) (heat k) (t / SquareBridge.d k) (unshift k hN hlim x) := by
  have h := Neumann.tv_comp_chart (iso k hN hlim).symm.toContinuousLinearEquiv
    (-⟨_, sub_mem_V k (center_mem k) (identity_mem k)⟩)
    (K := relativeBody k 1) (fun s => heat k ((SquareBridge.d k : ℝ)⁻¹ * s)) t x
  have e := unshift_preimage k hN hlim
  rw [unshift] at e
  rw [e] at h
  rw [← inv_mul_eq_div]
  exact h

/-! ### The conclusions of chapter 74 -/

/-- The weak Neumann equation for `P_{t/d} f`, tested with every element of `H¹`. No boundary
condition is imposed on the test function; this is the condition of normal reflection. -/
theorem weak_neumann {f : SquareBridge.V k → ℝ} (hf : ContinuousOn f (relativeBody k 1)) :
    ∃ G : ℝ → SquareBridge.V k → SquareBridge.V k,
      (∀ t, 0 < t → Body.HasWeakGrad (relativeBody k 1)
        (Body.heatOp (relativeBody k 1) (heat k) (t / SquareBridge.d k) f) (G t)) ∧
      ∀ v Gv, Body.HasWeakGrad (relativeBody k 1) v Gv → ∀ t, 0 < t →
        HasDerivAt (fun s => ∫ x, Body.heatOp (relativeBody k 1) (heat k)
            (s / SquareBridge.d k) f x * v x ∂Body.vol (relativeBody k 1))
          (-(1 / (SquareBridge.d k : ℝ) *
            ∫ x, ⟪G t x, Gv x⟫ ∂Body.vol (relativeBody k 1))) t := by
  obtain ⟨G,h1,h2⟩ :=
    (Period.isHeatKernel_smul (heat_spec k) (inv_pos.2 (d_pos k))).weak f hf
  simp only [inv_mul_eq_div] at h1 h2
  refine ⟨G,h1,fun v Gv hv t ht => (h2 v Gv hv t ht).congr_deriv ?_⟩
  rw [Body.form, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact (real_inner_smul_left (F := SquareBridge.V k) (G t x) (Gv x) _).trans
    (by rw [one_div])

/-- **Identification of the kernel**, the last display of chapter 74, uniformly in all `t ≥ a`.
Rows starting on any face are included. -/
theorem kernel_identified (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < n), ∀ t ≥ a, ∀ x y : Point k n,
      |SquareMesh.density k hn ⌊(n:ℝ)^2*t⌋₊ x y -
        heatE k (t / SquareBridge.d k) (scaled k x) (scaled k y)| < ε := by
  have hN (m : ℕ) : 0 < m+1 := m.succ_pos
  have hlim := tendsto_add_atTop_nat 1
  obtain ⟨m₀,h⟩ := eventually_atTop.1 (pull_tendsto k hN hlim (effective k hN hlim)
    (limitHeat_spec k hN hlim) a ha ε hε)
  filter_upwards [eventually_ge_atTop (m₀+1)] with n hn' hn t ht x y
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have := h m (by omega) t ht x y
  rwa [pull, limitHeat_fwd k hN hlim t (scaled_mem k hn x) (scaled_mem k hn y), mul_comm t] at this

end ReflectedFiber.SquareProfile
