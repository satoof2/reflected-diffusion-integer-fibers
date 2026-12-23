import ReflectedFiber.Applications.SquareMesh.Family
import ReflectedFiber.Applications.SquareBridge
import ReflectedFiber.CompactContract
import ReflectedFiber.Kernel
import ReflectedFiber.Cell

/-! The scaling limit of the square tables and the weak convergence of `lem:lattice`
(meshes.tex 4–24). The limit body is `Body k 1`, translated by the identity matrix. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix.Rect Finset Filter Set MeasureTheory Topology ThinMargins
open SquareBridge (identityTable identity_mem compact_body closed_body convex_body bodyUniform
  relativeUniform relativeBody translate)

variable (k : ℕ)

/-- Reindexing of the coordinates by `Fin (k*k)`. -/
def coords : SquareBridge.E k ≃ₗᵢ[ℝ] E (k*k) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cellEquiv k k)

@[simp] theorem coords_apply (x : SquareBridge.E k) (p : Fin k × Fin k) :
    coords k x (cellEquiv k k p) = x p := by
  change x ((cellEquiv k k).symm (cellEquiv k k p)) = x p
  rw [Equiv.symm_apply_apply]

/-- The limit body in the coordinates of `ScalingLimit`. -/
def limitSet : Set (E (k*k)) := (fun x => coords k (x - identityTable k)) '' SquareBridge.Body k 1

theorem continuous_chart : Continuous fun x => coords k (x - identityTable k) :=
  (coords k).continuous.comp (continuous_id.sub continuous_const)

theorem isCompact_limitSet : IsCompact (limitSet k) :=
  (compact_body k 1).image (continuous_chart k)

theorem convex_limitSet : Convex ℝ (limitSet k) := by
  have h := ((convex_body k 1).translate (-identityTable k)).linear_image (coords k).toLinearMap
  convert h using 1
  ext v
  simp only [limitSet, mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, ⟨x,hx,rfl⟩, by simp [sub_eq_neg_add]⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx, by simp [sub_eq_neg_add]⟩

variable [Nontrivial (Fin k)]

theorem nontrivial_limitSet : (limitSet k).Nontrivial := by
  obtain ⟨l,rfl⟩ : ∃ l, k = l+2 := ⟨k-2, by have := side k; omega⟩
  have h := scaled_mem (l+2) one_pos (permTable (l+2) 1 (finRotate _))
  refine ⟨_, ⟨_, h, rfl⟩, _, ⟨_, identity_mem _, rfl⟩, fun e => ?_⟩
  have e1 := sub_left_inj.1 ((coords (l+2)).injective e)
  have e2 := congrArg (fun x : SquareBridge.E (l+2) => x (0,0)) e1
  simp [scaled, permTable, identityTable, finRotate_apply] at e2

section Family
variable {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)

/-- The state `n I`. -/
def corner (m : ℕ) : (family k N N hN hlim).State m := (toPoint k m).symm (permTable k (N m) 1)

theorem corner_scaled (m : ℕ) : scaled k (toPoint k m (corner k hN hlim m)) = identityTable k := by
  have h : (N m : ℝ) ≠ 0 := by exact_mod_cast (hN m).ne'
  rw [corner, Equiv.apply_symm_apply]
  ext p
  change (((if (1 : Equiv.Perm (Fin k)) p.1 = p.2 then (N m : ℤ) else 0 : ℤ) : ℝ))/N m =
    if p.1 = p.2 then 1 else 0
  by_cases hp : p.1 = p.2
  · rw [ite_eq_left hp, ite_eq_left (by simpa using hp)]; simp [h]
  · rw [ite_eq_right hp, ite_eq_right (by simpa using hp)]; simp

theorem scaled_chart (m : ℕ) (z : (family k N N hN hlim).State m) :
    ((N m : ℕ) : ℝ)⁻¹ • (toE z.1 - toE (corner k hN hlim m).1) =
      coords k (scaled k (toPoint k m z) - identityTable k) := by
  rw [← corner_scaled k hN hlim m]
  ext a
  obtain ⟨p,rfl⟩ := (cellEquiv k k).surjective a
  rw [coords_apply]
  change ((N m : ℕ) : ℝ)⁻¹ * ((z.1 (cellEquiv k k p) : ℝ) - ((corner k hN hlim m).1 _ : ℝ)) =
    (z.1 (cellEquiv k k p) : ℝ)/N m - ((corner k hN hlim m).1 _ : ℝ)/N m
  ring

/-- The square tables satisfy the hypotheses of chapter 4, with the Birkhoff polytope as limit. -/
def limit : ScalingLimit (family k N N hN hlim) where
  base := corner k hN hlim
  K := limitSet k
  isCompact := isCompact_limitSet k
  nontrivial := nontrivial_limitSet k
  tendsto_hausdorffEDist := by
    have h0 : Tendsto (fun m => ENNReal.ofReal ((k:ℝ)^2 / N m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hlim))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      fun m => ?_
    refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, ⟨_, scaled_mem k (hN m) (toPoint k m z), (scaled_chart k hN hlim m z).symm⟩,
        (edist_self _).trans_le bot_le⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := covering k (N m) (hN m) x hx
      refine ⟨_, ⟨(toPoint k m).symm y, rfl⟩, ?_⟩
      change edist _ (((N m : ℕ) : ℝ)⁻¹ • _) ≤ _
      rw [scaled_chart, Equiv.apply_symm_apply, (coords k).edist_map, edist_sub_right, edist_comm,
        edist_dist]
      exact ENNReal.ofReal_le_ofReal hy

@[simp] theorem limit_K : (limit k hN hlim).K = limitSet k := rfl

/-- The projection `X_m` is the scaling itself: every scaled table lies in the body. -/
theorem limit_X (m : ℕ) (z : (family k N N hN hlim).State m) :
    (limit k hN hlim).X m z = coords k (scaled k (toPoint k m z) - identityTable k) := by
  have h : (limit k hN hlim).scaled m z = coords k (scaled k (toPoint k m z) - identityTable k) :=
    scaled_chart k hN hlim m z
  have hm : (limit k hN hlim).scaled m z ∈ (limit k hN hlim).K := by
    rw [h]; exact ⟨_, scaled_mem k (hN m) _, rfl⟩
  rw [← h]
  exact nearestPoint_eq_of_convex (isCompact_limitSet k) (convex_limitSet k) hm fun w _ => by
    rw [dist_self]; exact dist_nonneg

/-- No coordinate stays bounded, so there is nothing to record. -/
def labels : BoundedLabels (family k N N hN hlim) where
  H := ∅
  bounded i hi := absurd hi (Finset.notMem_empty i)
  diverging i _ := by
    refine tendsto_atTop_mono (fun m => ?_) (tendsto_natCast_atTop_atTop.comp hlim)
    obtain ⟨p,rfl⟩ := (cellEquiv k k).surjective i
    obtain ⟨x,hx⟩ := exists_cell_eq_upper (r := margin k (N m)) (c := margin k (N m))
      (N := k * N m) (by simp [margin]) (by simp [margin]) p.1 p.2
    let e : (family k N N hN hlim).State m ≃ Point k (N m) := toPoint k m
    refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun z : (family k N N hN hlim).State m =>
      z.1 (cellEquiv k k p)) (Finset.mem_univ (e.symm x)))
    change (N m : ℤ) = (e (e.symm x)).val p
    rw [Equiv.apply_symm_apply, hx]
    simp [margin]
  Y := {0}
  shift _ := 0
  image_eq m := by
    classical
    have hs : Subsingleton ((∅ : Finset (Fin (k*k))) → ℤ) := inferInstance
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, exists_eq_left]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨corner k hN hlim m, Subsingleton.elim _ _⟩⟩

/-! ### The body measure -/

omit [Nontrivial (Fin k)] in
theorem coe_translate (u : SquareBridge.V k) :
    translate 1 u = SquareBridge.center k 1 + (u : SquareBridge.E k) := rfl

theorem center_mem : SquareBridge.center k 1 ∈ SquareBridge.Body k 1 := by
  have h : (0 : SquareBridge.V k) ∈ relativeBody k 1 := interior_subset
    (SquareBridge.zero_mem_interior_relativeBody (by have := side k; omega) one_pos)
  have h' : translate 1 (0 : SquareBridge.V k) ∈ SquareBridge.Body k 1 := h
  simpa [coe_translate] using h'

omit [Nontrivial (Fin k)] in
theorem sub_mem_V {x y : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1)
    (hy : y ∈ SquareBridge.Body k 1) : x - y ∈ SquareBridge.V k := by
  constructor
  · intro i
    have a : ∑ j, x (i,j) = 1 := hx.2.1 i
    have b : ∑ j, y (i,j) = 1 := hy.2.1 i
    simp [sum_sub_distrib, a, b]
  · intro j
    have a : ∑ i, x (i,j) = 1 := hx.2.2 j
    have b : ∑ i, y (i,j) = 1 := hy.2.2 j
    simp [sum_sub_distrib, a, b]

theorem limit_V : (limit k hN hlim).V =
    (SquareBridge.V k).map (coords k).toLinearEquiv.toLinearMap := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, sub_mem_V k hx (identity_mem k), rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    have hnh := SquareBridge.zero_mem_interior_relativeBody
      (k := k) (a := 1) (by have := side k; omega) one_pos
    have ht : Tendsto (fun ε : ℝ => ε • (⟨v,hv⟩ : SquareBridge.V k)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε • (⟨v,hv⟩ : SquareBridge.V k)) (𝓝 0) (𝓝 ((0:ℝ) • _)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε,hε,hε0⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 hnh)).and
      self_mem_nhdsWithin).exists
    have hε0' : (0:ℝ) < ε := hε0
    have h1 : translate 1 (ε • (⟨v,hv⟩ : SquareBridge.V k)) ∈ SquareBridge.Body k 1 := hε
    have a := (limit k hN hlim).K_subset_V ⟨_, h1, rfl⟩
    have b := (limit k hN hlim).K_subset_V ⟨_, center_mem k, rfl⟩
    have c := (limit k hN hlim).V.smul_mem ε⁻¹ ((limit k hN hlim).V.sub_mem a b)
    convert c using 1
    dsimp only
    rw [← map_sub, coe_translate, ← map_smul]
    change coords k v = _
    congr 1
    simp [smul_smul, inv_mul_cancel₀ hε0'.ne']

/-- The direction spaces, identified isometrically. -/
def iso : SquareBridge.V k ≃ₗᵢ[ℝ] (limit k hN hlim).V :=
  ((coords k).submoduleMap (SquareBridge.V k)).trans
    (LinearIsometryEquiv.ofEq _ _ (limit_V k hN hlim).symm)

@[simp] theorem iso_coe (u : SquareBridge.V k) :
    ((iso k hN hlim u : (limit k hN hlim).V) : E (k*k)) = coords k u := rfl

/-- The table of a point of the limit space. -/
def back (v : (limit k hN hlim).V) : SquareBridge.E k := identityTable k + (coords k).symm v

theorem continuous_back : Continuous (back k hN hlim) :=
  continuous_const.add ((coords k).symm.continuous.comp continuous_subtype_val)

/-- The point of the limit space of a table; the projection only matters outside the body. -/
def fwd (x : SquareBridge.E k) : (limit k hN hlim).V :=
  (limit k hN hlim).V.orthogonalProjectionOnto (coords k (x - identityTable k))

theorem continuous_fwd : Continuous (fwd k hN hlim) :=
  (ContinuousLinearMap.continuous _).comp (continuous_chart k)

theorem fwd_coe {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    ((fwd k hN hlim x : (limit k hN hlim).V) : E (k*k)) = coords k (x - identityTable k) := by
  have h : coords k (x - identityTable k) ∈ (limit k hN hlim).V :=
    (limit k hN hlim).K_subset_V ⟨x,hx,rfl⟩
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_,h⟩ : (limit k hN hlim).V))

theorem fwd_mem {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    fwd k hN hlim x ∈ (limit k hN hlim).body := by
  change ((fwd k hN hlim x : (limit k hN hlim).V) : E (k*k)) ∈ limitSet k
  rw [fwd_coe k hN hlim hx]
  exact ⟨x,hx,rfl⟩

theorem back_fwd {x : SquareBridge.E k} (hx : x ∈ SquareBridge.Body k 1) :
    back k hN hlim (fwd k hN hlim x) = x := by
  rw [back, fwd_coe k hN hlim hx]
  simp

theorem back_mem {v : (limit k hN hlim).V} (hv : v ∈ (limit k hN hlim).body) :
    back k hN hlim v ∈ SquareBridge.Body k 1 := by
  obtain ⟨x,hx,e⟩ : (v : E (k*k)) ∈ limitSet k := hv
  rw [back, ← e]
  simpa using hx

theorem fwd_back {v : (limit k hN hlim).V} (hv : v ∈ (limit k hN hlim).body) :
    fwd k hN hlim (back k hN hlim v) = v := by
  apply Subtype.ext
  rw [fwd_coe k hN hlim (back_mem k hN hlim hv)]
  simp [back]

theorem pos_eq (m : ℕ) (z : (family k N N hN hlim).State m) :
    (limit k hN hlim).pos m z = fwd k hN hlim (scaled k (toPoint k m z)) := by
  apply Subtype.ext
  rw [fwd_coe k hN hlim (scaled_mem k (hN m) _)]
  exact limit_X k hN hlim m z

/-- The affine isometry carrying the relative body to the body of the scaling limit. -/
def shiftIso (u : SquareBridge.V k) : (limit k hN hlim).V :=
  iso k hN hlim (u + ⟨_, sub_mem_V k (center_mem k) (identity_mem k)⟩)

theorem back_shiftIso (u : SquareBridge.V k) :
    back k hN hlim (shiftIso k hN hlim u) = translate 1 u := by
  rw [back, shiftIso, iso_coe, LinearIsometryEquiv.symm_apply_apply, coe_translate]
  push_cast
  abel

theorem measurePreserving_shiftIso : MeasurePreserving (shiftIso k hN hlim) volume volume :=
  (iso k hN hlim).measurePreserving.comp (measurePreserving_add_right volume _)

theorem shiftIso_preimage : shiftIso k hN hlim ⁻¹' (limit k hN hlim).body = relativeBody k 1 := by
  ext u
  change _ ↔ translate 1 u ∈ SquareBridge.Body k 1
  rw [← back_shiftIso k hN hlim u]
  refine ⟨back_mem k hN hlim, fun h => ?_⟩
  change ((shiftIso k hN hlim u : (limit k hN hlim).V) : E (k*k)) ∈ limitSet k
  exact ⟨_, h, by simp [back]⟩

/-- Integrals over the Birkhoff polytope and over the body of the scaling limit agree. -/
theorem integral_body (f : SquareBridge.E k → ℝ) :
    ∫ x, f x ∂bodyUniform k 1 = ∫ v, f (back k hN hlim v) ∂Body.vol (limit k hN hlim).body := by
  have hbm : MeasurableSet (limit k hN hlim).body := (limit k hN hlim).isCompact_body.measurableSet
  have hmp := measurePreserving_shiftIso k hN hlim
  have hr := hmp.restrict_preimage hbm
  rw [shiftIso_preimage] at hr
  have hv : volume (limit k hN hlim).body = volume (relativeBody k 1) := by
    rw [← shiftIso_preimage k hN hlim, hmp.measure_preimage hbm.nullMeasurableSet]
  have e1 : MeasurableEmbedding (translate (k := k) 1) := by
    refine (Topology.IsClosedEmbedding.measurableEmbedding ?_)
    refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun u v => ?_)
    rw [coe_translate, coe_translate, dist_add_left]; rfl
  have e2 : MeasurableEmbedding (shiftIso k hN hlim) := by
    refine (Topology.IsClosedEmbedding.measurableEmbedding ?_)
    refine Isometry.isClosedEmbedding ((iso k hN hlim).isometry.comp (isometry_add_right _))
  rw [bodyUniform, e1.integral_map, relativeUniform, integral_smul_measure, Body.vol,
    ProbabilityTheory.cond, integral_smul_measure, hv, ← hr.map_eq, e2.integral_map]
  simp only [back_shiftIso]

end Family

/-- **Weak convergence in `lem:lattice`.** The equally weighted averages over the scaled tables
converge to the average over the Birkhoff polytope, for every function continuous on it. -/
theorem weak_seq {N : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hlim : Tendsto N atTop atTop)
    {f : SquareBridge.E k → ℝ} (hf : ContinuousOn f (SquareBridge.Body k 1)) :
    Tendsto (fun m => (Fintype.card (Point k (N m)) : ℝ)⁻¹ * ∑ x : Point k (N m), f (scaled k x))
      atTop (𝓝 (∫ x, f x ∂bodyUniform k 1)) := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq (closed_body k 1)
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩
  have hgf {x} (hx : x ∈ SquareBridge.Body k 1) : g x = f x :=
    congrArg (fun h : C(SquareBridge.Body k 1, ℝ) => h ⟨x,hx⟩) hg
  have h := Compact.measureLimit (limit k hN hlim) (fun v => g (back k hN hlim v))
    (g.continuous.comp (continuous_back k hN hlim))
  rw [← integral_body k hN hlim g] at h
  have e : ∫ x, g x ∂bodyUniform k 1 = ∫ x, f x ∂bodyUniform k 1 := by
    rw [integral_body k hN hlim g, integral_body k hN hlim f, Body.vol, ProbabilityTheory.cond,
      integral_smul_measure, integral_smul_measure]
    congr 1
    exact setIntegral_congr_fun (limit k hN hlim).isCompact_body.measurableSet fun v hv =>
      hgf (back_mem k hN hlim hv)
  rw [e] at h
  refine h.congr fun m => ?_
  rw [toPoint_card, ← (toPoint k m).sum_comp]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [pos_eq, back_fwd k hN hlim (scaled_mem k (hN m) _), hgf (scaled_mem k (hN m) _)]

theorem weak {f : SquareBridge.E k → ℝ} (hf : ContinuousOn f (SquareBridge.Body k 1)) :
    Tendsto (fun n => (Fintype.card (Point k n) : ℝ)⁻¹ * ∑ x : Point k n, f (scaled k x))
      atTop (𝓝 (∫ x, f x ∂bodyUniform k 1)) :=
  (tendsto_add_atTop_iff_nat 1).1
    (weak_seq k (N := fun m => m+1) (fun m => m.succ_pos) (tendsto_add_atTop_nat 1) hf)

end ReflectedFiber.SquareMesh
