import ReflectedFiber.Applications.BoxHeat.Model
import ReflectedFiber.Applications.BoxHeat.Fold
import ReflectedFiber.Consequences.Formulas

/-!
# The limiting problem of a box

* `effective`: the matrix of Theorem A is `(1 / (2 d)) I` in the paired coordinates, for every
  choice of bounded and diverging coordinates. In the free coordinates this is `1 / (4 d)` in every
  direction (`form_eq`), because the paired tangent vectors have squared length two. A collapsed
  coordinate only contributes to the number `4 d` of proposals.
* `chart`: the coordinates `v i / a i` of the noncollapsed directions. They map the body to the unit
  cube (`body_eq`) and normalized volume to uniform probability (`map_vol`).
-/

namespace ReflectedFiber.Applications.BoxHeat

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

variable {d : ℕ} [NeZero d] (B : Boxes d)

/-! ### The coefficient -/

/-- The coefficient in the paired coordinates. -/
noncomputable def coeff : B.limit.V →L[ℝ] B.limit.V :=
  (1 / (2 * d) : ℝ) • ContinuousLinearMap.id ℝ B.limit.V

theorem d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)

/-- In the free coordinates the coefficient is `1 / (4 d)` in every direction: the functional
`v ↦ v i` has squared length `1 / 2`, so that a covector `∑ y i dv i` is represented by the vector
with coordinates `y i / 2`. -/
theorem form_eq (v w : B.limit.V) :
    ⟪coeff B v, w⟫ = 1 / (4 * d) * ∑ i, (2 * v.1 (lo i)) * (2 * w.1 (lo i)) := by
  obtain ⟨x, -, hx⟩ := B.mem_V.1 v.2
  obtain ⟨y, -, hy⟩ := B.mem_V.1 w.2
  have hd := d_pos (d := d)
  have h : ⟪coeff B v, w⟫ = 1 / (2 * d) * ⟪(v : E (d + d)), (w : E (d + d))⟫ :=
    real_inner_smul_left v w _
  rw [h, hx, hy, inner_pt]
  simp only [pt_lo, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

theorem coeff_pos : Body.IsPosDef (coeff B) where
  symm v w := (real_inner_smul_left v w _).trans (real_inner_smul_right v w _).symm
  pos v hv := (mul_pos (by have := d_pos (d := d); positivity)
    (real_inner_self_pos.2 hv)).trans_eq (real_inner_smul_left v v _).symm

/-- **The matrix of Theorem A**, including collapsed coordinates of bounded or diverging width. -/
theorem effective (Λ : BoundedLabels B.family) : IsEffective B.limit Λ (coeff B) where
  toIsPosDef := coeff_pos B
  formula v := by
    classical
    have hp := (data d).prob_pos
    have hcard : (0 : ℝ) < Λ.Y.card := Nat.cast_pos.2 (Finset.card_pos.2 Λ.Y_nonempty)
    obtain ⟨x, hx, hv⟩ := B.mem_V.1 v.2
    have hform : ⟪coeff B v, v⟫ = (data d).prob / Λ.Y.card *
        ∑ g ∈ (data d).moves, Λ.Y.card * ⟪(v : E (d + d)), toE g⟫ ^ 2 := by
      rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hcard.ne', sum_moves, form_eq, prob_eq]
      simp only [hv, inner_move, pt_lo, sq]
    -- a move belongs to `V` or is orthogonal to it
    have hmove : ∀ g ∈ (data d).moves, toE g ∈ B.limit.V ∨ ⟪(v : E (d + d)), toE g⟫ = 0 := by
      intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      by_cases hi : B.a i = 0
      · right
        rw [hv, inner_move, hx i hi, mul_zero]
      · left
        rw [toE_move]
        refine B.mem_V.2 ⟨_, fun j hj => ?_, rfl⟩
        exact Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _
    have hrestr (g : Fin (d + d) → ℤ) (hg : toE g ∈ B.limit.V) : restr Λ.H g = 0 := by
      funext i
      have h := Consequences.apply_eq_zero_of_mem_H B.limit Λ hg i.2
      rw [toE_apply] at h
      exact_mod_cast h
    rw [hform]
    constructor
    · refine ⟨v, 0, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, ?_⟩
      congr 1
      refine Finset.sum_congr rfl fun g hg => ?_
      simp only [Pi.zero_apply, add_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
      rcases hmove g hg with h | h
      · simp [hrestr g h]
      · simp [h]
    · rintro _ ⟨l, f, hl, rfl⟩
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg => ?_) (by positivity)
      rcases hmove g hg with h | h
      · have e : ⟪(v : E (d + d)), toE g⟫ = ⟪l, toE g⟫ := by
          rw [← hl]
          exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := B.limit.V)
            ⟨_, h⟩ l
        simp [hrestr g h, e]
      · rw [h]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### The noncollapsed coordinates -/

/-- The directions of positive limiting length. -/
abbrev Active := {i : Fin d // 0 < B.a i}

omit [NeZero d] in
theorem eq_zero_of_not_pos {i : Fin d} (h : ¬ 0 < B.a i) : B.a i = 0 :=
  le_antisymm (not_lt.1 h) (B.a_nonneg i)

open Classical in
/-- The rescaled coordinates `v i / a i`. -/
noncomputable def chart : B.limit.V ≃L[ℝ] (Active B → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i => v.1 (lo i.1) / B.a i.1
      map_add' := fun v w => funext fun i => add_div _ _ _
      map_smul' := fun c v => funext fun i => mul_div_assoc _ _ _
      invFun := fun u => ⟨pt fun i => if h : 0 < B.a i then B.a i * u ⟨i, h⟩ else 0,
        B.mem_V.2 ⟨_, fun i hi => by simp [hi], rfl⟩⟩
      left_inv := fun v => by
        obtain ⟨x, hx, hv⟩ := B.mem_V.1 v.2
        apply Subtype.ext
        simp only [hv, pt_lo]
        congr 1
        funext i
        split_ifs with h
        · exact mul_div_cancel₀ _ h.ne'
        · exact (hx i (eq_zero_of_not_pos B h)).symm
      right_inv := fun u => funext fun i => by
        simp only [pt_lo, i.2, dite_true]
        exact mul_div_cancel_left₀ _ i.2.ne' }

theorem chart_apply (v : B.limit.V) (i : Active B) : chart B v i = v.1 (lo i.1) / B.a i.1 := rfl

theorem mem_body {v : B.limit.V} : v ∈ B.limit.body ↔ ∀ i, v.1 (lo i) ∈ Icc 0 (B.a i) := by
  constructor
  · rintro ⟨x, hx, h⟩ i
    have h : pt x = (v : E (d + d)) := h
    rw [← h, pt_lo]
    exact ⟨hx.1 i, hx.2 i⟩
  · intro h
    obtain ⟨x, -, hv⟩ := B.mem_V.1 v.2
    refine ⟨x, ⟨fun i => ?_, fun i => ?_⟩, hv.symm⟩ <;>
      · have := h i
        rw [hv, pt_lo] at this
        first | exact this.1 | exact this.2

theorem body_eq : B.limit.body = chart B ⁻¹' Icc 0 1 := by
  ext v
  rw [mem_body]
  constructor
  · intro h
    exact ⟨fun i => div_nonneg (h i).1 i.2.le, fun i => (div_le_one i.2).2 (h i).2⟩
  · intro h i
    by_cases hi : 0 < B.a i
    · have h1 : 0 ≤ v.1 (lo i) / B.a i := h.1 ⟨i, hi⟩
      have h2 : v.1 (lo i) / B.a i ≤ 1 := h.2 ⟨i, hi⟩
      exact ⟨by simpa [hi.ne'] using mul_nonneg h1 hi.le, (div_le_one hi).1 h2⟩
    · obtain ⟨x, hx, hv⟩ := B.mem_V.1 v.2
      have h0 := eq_zero_of_not_pos B hi
      rw [hv, pt_lo, hx i h0, h0]
      exact ⟨le_rfl, le_rfl⟩

/-- Normalized volume becomes uniform probability on the unit cube. -/
theorem map_vol : (Body.vol B.limit.body).map (chart B) = cube (Active B) := by
  rw [cube_eq]
  have hm := (chart B).continuous.measurable
  have hhaar : ((volume : Measure B.limit.V).map (chart B)).IsAddHaarMeasure :=
    (chart B).toContinuousAddEquiv.isAddHaarMeasure_map volume
  have h := Measure.isAddLeftInvariant_eq_smul ((volume : Measure B.limit.V).map (chart B)) volume
  rw [← Measure.coe_nnreal_smul] at h
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, (Body.vol B.limit.body).map (chart B) =
      c • volume.restrict (Icc 0 1) := by
    unfold Body.vol ProbabilityTheory.cond
    rw [Measure.map_smul _ hm.aemeasurable, body_eq, ← Measure.restrict_map hm measurableSet_Icc, h,
      Measure.restrict_smul, smul_smul]
    exact ⟨_, rfl⟩
  have hp := Body.isProbabilityMeasure_vol B.limit.isCompact_body (Columns.interior_nonempty B.limit)
  have ht := congrArg (fun μ : Measure (Active B → ℝ) => μ univ) hc
  have h1 : (volume.restrict (Icc (0 : Active B → ℝ) 1)) univ = 1 := by
    rw [← cube_eq]; exact measure_univ
  simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ,
    smul_apply, h1, smul_eq_mul, mul_one] at ht
  rw [hc, ← ht, one_smul]

end ReflectedFiber.Applications.BoxHeat
