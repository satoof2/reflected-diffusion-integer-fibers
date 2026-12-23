import ReflectedFiber.Applications.SquareMesh.Limit

/-! The segment `x(u)` of `prop:segment` and its normalized volume. -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open Set MeasureTheory SquareMesh
open SquareBridge (relativeBody translate bodyUniform)

/-- `x(u) = ((u, 1-u), (1-u, u))`. -/
def seg (u : ℝ) : SquareBridge.E 2 := WithLp.toLp 2 fun p => if p.1 = p.2 then u else 1-u

theorem seg_mem {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : seg u ∈ SquareBridge.Body 2 1 := by
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · change 0 ≤ if p.1 = p.2 then u else 1-u
    split_ifs <;> linarith [hu.1, hu.2]
  · fin_cases i <;> simp [SquareBridge.rowSum, seg, Fin.sum_univ_two]
  · fin_cases j <;> simp [SquareBridge.colSum, seg, Fin.sum_univ_two]

theorem seg_one : seg 1 = SquareBridge.identityTable 2 := by
  ext p
  simp [seg, SquareBridge.identityTable]

/-- The parameter has speed two, so the segment has length two. -/
theorem dist_seg (u v : ℝ) : dist (seg u) (seg v) = 2 * |u-v| := by
  rw [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, seg, Real.dist_eq, sq_abs]
  norm_num
  rw [show (u-v)^2 + (v-u)^2 + ((v-u)^2 + (u-v)^2) = (2*(u-v))^2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_two]

theorem continuous_seg : Continuous seg := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun u v => ?_).continuous
  rw [dist_seg, Real.dist_eq]
  rfl

/-! ### The normalized volume in the parameter `u` -/

private def dir : SquareBridge.V 2 := ⟨WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else -1, by
  constructor <;> intro i <;> fin_cases i <;> simp [Fin.sum_univ_two]⟩

private def coord : SquareBridge.V 2 ≃L[ℝ] ℝ := by
  let e : SquareBridge.V 2 ≃ₗ[ℝ] ℝ := {
    toFun := fun v => v.val (0,0)
    invFun := fun s => s • dir
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    right_inv := by intro s; change s * (if (0:Fin 2) = 0 then (1:ℝ) else -1) = s; simp
    left_inv := by
      intro v
      have a := v.2.1 0
      have b := v.2.1 1
      have c := v.2.2 0
      simp only [Fin.sum_univ_two] at a b c
      apply Subtype.ext
      ext ⟨i,j⟩
      change v.val (0,0) * (if i = j then (1:ℝ) else -1) = v.val (i,j)
      fin_cases i <;> fin_cases j <;> simp <;> linarith }
  exact e.toContinuousLinearEquiv

private theorem translate_coord (v : SquareBridge.V 2) : translate 1 v = seg (coord v + 1/2) := by
  have h : coord v • dir = v := coord.symm_apply_apply v
  ext p
  change 1/((2:ℕ):ℝ) + v.val p = if p.1 = p.2 then coord v + 1/2 else 1 - (coord v + 1/2)
  rw [← congrArg (fun w : SquareBridge.V 2 => w.val p) h]
  change _ + coord v * (if p.1 = p.2 then (1:ℝ) else -1) = _
  split_ifs <;> norm_num <;> ring

private theorem relative_eq : relativeBody 2 1 = coord ⁻¹' Icc (-(1/2)) (1/2) := by
  ext v
  change translate 1 v ∈ SquareBridge.Body 2 1 ↔ _
  rw [translate_coord, mem_preimage]
  constructor
  · intro h
    have a := h.1 (0,0)
    have b := h.1 (0,1)
    simp only [seg] at a b
    norm_num at a b
    constructor <;> linarith
  · rintro ⟨a,b⟩
    exact seg_mem ⟨by linarith, by linarith⟩

private theorem coord_vol : (SquareBridge.relativeUniform 2 1).map coord =
    volume.restrict (Icc (-(1/2)) (1/2)) := by
  have hm := coord.continuous.measurable
  have hhaar : ((volume : Measure (SquareBridge.V 2)).map coord).IsAddHaarMeasure :=
    coord.toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (SquareBridge.V 2)).map coord) volume
  rw [← Measure.coe_nnreal_smul] at h
  obtain ⟨c,hc⟩ : ∃ c : ENNReal, (SquareBridge.relativeUniform 2 1).map coord =
      c • volume.restrict (Icc (-(1/2)) (1/2)) := by
    unfold SquareBridge.relativeUniform
    rw [Measure.map_smul _ hm.aemeasurable, relative_eq,
      ← Measure.restrict_map hm measurableSet_Icc, h, Measure.restrict_smul, smul_smul]
    exact ⟨_, rfl⟩
  have hp := SquareBridge.relativeUniform_prob (k := 2) (a := 1) two_pos one_pos
  have ht := congrArg (fun μ : Measure ℝ => μ univ) hc
  norm_num [Measure.map_apply hm, Real.volume_Icc] at ht
  rw [hc, ← ht, one_smul]

/-- The normalized volume of the segment is the uniform measure in `u`. -/
theorem integral_seg (f : SquareBridge.E 2 → ℝ) :
    ∫ x, f x ∂bodyUniform 2 1 = ∫ u in (0:ℝ)..1, f (seg u) := by
  have e1 : MeasurableEmbedding (translate (k := 2) 1) := by
    refine Topology.IsClosedEmbedding.measurableEmbedding ?_
    refine Isometry.isClosedEmbedding (Isometry.of_dist_eq fun u v => ?_)
    rw [coe_translate, coe_translate, dist_add_left]; rfl
  have e2 : MeasurableEmbedding coord := coord.toHomeomorph.measurableEmbedding
  rw [bodyUniform, e1.integral_map]
  simp only [translate_coord]
  rw [← e2.integral_map (g := fun s => f (seg (s+1/2))), coord_vol, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_add_right (fun s => f (seg s))]
  norm_num

/-- Every point of the polytope for `k = 2` is some `x(u)`. -/
theorem exists_seg {x : SquareBridge.E 2} (hx : x ∈ SquareBridge.Body 2 1) :
    ∃ u ∈ Icc (0:ℝ) 1, x = seg u := by
  have a : x (0,0) + x (0,1) = 1 := by simpa [SquareBridge.rowSum, Fin.sum_univ_two] using hx.2.1 0
  have b : x (1,0) + x (1,1) = 1 := by simpa [SquareBridge.rowSum, Fin.sum_univ_two] using hx.2.1 1
  have c : x (0,0) + x (1,0) = 1 := by simpa [SquareBridge.colSum, Fin.sum_univ_two] using hx.2.2 0
  refine ⟨x (0,0), ⟨hx.1 _, by linarith [hx.1 (0,1)]⟩, ?_⟩
  ext ⟨i,j⟩
  change x (i,j) = if i = j then x (0,0) else 1 - x (0,0)
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end ReflectedFiber.SquareProfile
