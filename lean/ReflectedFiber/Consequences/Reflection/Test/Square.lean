module

public import ReflectedFiber.Consequences.Reflection.Local
import ReflectedFiber.NeumannKernel.Existence
import Mathlib.Tactic.FinCases

/-!
# Test: the unit square with a coefficient which is not isotropic

`K = [0, 1]²` and `C = !![2, 1; 1, 2]`. At the point `(0, 1/2)` the inward normal is `(1, 0)`, and the
direction of reflection is `C n = (2, 1)`: it points inwards and is not normal to the face. The corner
is not a smooth face for any choice of the normal.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.Reflection.Test

@[expose] def square : Set (E 2) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}

@[expose] noncomputable def coef : E 2 →L[ℝ] E 2 := LinearMap.toContinuousLinearMap
  { toFun := fun y => WithLp.toLp 2 ![2 * y 0 + y 1, y 0 + 2 * y 1]
    map_add' := fun x y => by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := fun r y => by
      ext i
      fin_cases i <;> simp <;> ring }

@[expose] noncomputable def edge : E 2 := WithLp.toLp 2 ![0, 1 / 2]

@[expose] noncomputable def normal : E 2 := WithLp.toLp 2 ![1, 0]

theorem inner_two (v w : E 2) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem coef_zero (y : E 2) : coef y 0 = 2 * y 0 + y 1 := by simp [coef]

theorem coef_one (y : E 2) : coef y 1 = y 0 + 2 * y 1 := by simp [coef]

theorem isPosDef_coef : Body.IsPosDef coef where
  symm v w := by
    rw [inner_two, inner_two, coef_zero, coef_one, coef_zero, coef_one]
    ring
  pos v hv := by
    rw [inner_two, coef_zero, coef_one]
    by_contra! h
    refine hv ?_
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem isCompact_square : IsCompact square := by
  have h : square = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' Icc 0 1 := by
    ext y
    simp [square, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2 isCompact_Icc

theorem convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · have := (hx i).1
    have := (hy i).1
    positivity
  · nlinarith [(hx i).2, (hy i).2]

theorem interior_square : (interior square).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], mem_interior_iff_mem_nhds.2 ?_⟩
  have hc (i : Fin 2) : Continuous fun y : E 2 => y i := by fun_prop
  refine eventually_all.2 fun i => ?_
  have h : (WithLp.toLp 2 ![1 / 2, 1 / 2] : E 2) i ∈ Ioo (0 : ℝ) 1 := by
    fin_cases i <;> norm_num
  exact ((hc i).continuousAt.eventually (isOpen_Ioo.mem_nhds h)).mono fun y hy =>
    ⟨hy.1.le, hy.2.le⟩

/-- The midpoint of the left side lies on a smooth face with inward normal `(1, 0)`. -/
theorem isSmoothFace_edge : IsSmoothFace square edge normal where
  norm_eq_one := by simp [EuclideanSpace.norm_eq, normal, Fin.sum_univ_two]
  eventually_mem_iff := by
    have hc (i : Fin 2) : Continuous fun y : E 2 => y i := by fun_prop
    filter_upwards [(hc 0).continuousAt.eventually (gt_mem_nhds (show edge 0 < 1 by simp [edge])),
      (hc 1).continuousAt.eventually (isOpen_Ioo.mem_nhds (show edge 1 ∈ Ioo (0 : ℝ) 1 by
        norm_num [edge]))] with y h0 h1
    rw [inner_two]
    simp only [normal, edge, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      one_mul, zero_mul, add_zero]
    refine ⟨fun h => (h 0).1, fun h i => ?_⟩
    fin_cases i
    · exact ⟨h, h0.le⟩
    · exact ⟨h1.1.le, h1.2.le⟩

/-- The direction of reflection `(2, 1)`: inwards, and oblique. -/
theorem coef_normal : coef normal = WithLp.toLp 2 ![2, 1] := by
  ext i
  fin_cases i <;> simp [coef, normal]

theorem coef_normal_ne (r : ℝ) : coef normal ≠ r • normal := fun h => by
  rw [coef_normal] at h
  have := congrArg (fun v : E 2 => v 1) h
  simp [normal] at this

/-- The corner does not lie on a smooth face. -/
theorem not_isSmoothFace_corner (n : E 2) : ¬ IsSmoothFace square 0 n := by
  intro h
  let w : E 2 := WithLp.toLp 2 ![-n 1, n 0]
  have hw : ⟪n, w⟫ = 0 := by
    rw [inner_two]
    simp [w]
    ring
  have ht (u : E 2) : Tendsto (fun s : ℝ => s • u) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s • u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, h1, h2, hs⟩ := (((ht w).eventually h.eventually_mem_iff).and
    (((ht (-w)).eventually h.eventually_mem_iff).and self_mem_nhdsWithin)).exists
  have hs : 0 < s := hs
  have h1 := h1.2 (by simp [inner_smul_right, hw])
  have h2 := h2.2 (by simp [inner_smul_right, hw])
  have key (i : Fin 2) : w i = 0 := by
    have a := (h1 i).1
    have b := (h2 i).1
    simp only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at a b
    nlinarith
  have h3 : n = 0 := by
    ext i
    fin_cases i
    · simpa [w] using key 1
    · simpa [w] using key 0
  simpa [h3] using h.norm_eq_one

/-- The reflected process on the square exists, and from the midpoint of the left side its mean
displacement points in the limit in the direction `(2, 1)`. -/
theorem square_direction : ∃ q, Body.IsHeatKernel square coef q ∧
    Tendsto (fun t => ‖mean square q t edge‖⁻¹ • mean square q t edge) (𝓝[>] 0)
      (𝓝 (‖(WithLp.toLp 2 ![2, 1] : E 2)‖⁻¹ • WithLp.toLp 2 ![2, 1])) := by
  obtain ⟨q, hq, hp⟩ := NeumannKernel.exists_heatKernel isCompact_square convex_square
    interior_square isPosDef_coef
  refine ⟨q, hq, ?_⟩
  rw [← coef_normal]
  exact tendsto_direction isCompact_square convex_square interior_square isPosDef_coef hq hp
    isSmoothFace_edge

end ReflectedFiber.Reflection.Test
