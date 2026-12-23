module

public import ReflectedFiber.Contracts
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Vertices of the slope body of a totally unimodular matrix

The last paragraph of "Stabilization" in `paper/arithmetic.tex`: the columns in the support of a
vertex are independent, so the vertex solves a square system with determinant `±1`.
-/

public section

open Filter Set Topology

namespace ReflectedFiber.Period

open Contract

variable {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ}

/-- The columns in the support of a vertex are linearly independent. -/
theorem eq_zero_of_extreme {v : E n} (hv : v ∈ extremePoints ℝ (slopeBody D b)) {u : E n}
    (hu : ∀ i, ∑ j, (D.A i j : ℝ) * u j = 0) (hs : ∀ j, v j = 0 → u j = 0) : u = 0 := by
  obtain ⟨⟨h0, hA⟩, hext⟩ := mem_extremePoints.1 hv
  have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j, e * |u j| ≤ v j := eventually_all.2 fun j => by
    rcases (h0 j).eq_or_lt with h | h
    · exact .of_forall fun e => by simp [hs j h.symm, ← h]
    · have : Tendsto (fun e : ℝ => e * |u j|) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun e : ℝ => e * |u j|) (𝓝 0) (𝓝 (0 * |u j|)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (this.eventually_lt_const h).mono fun _ => le_of_lt
  obtain ⟨e, he, he0⟩ := (h1.and self_mem_nhdsWithin).exists
  have he0 : 0 < e := he0
  have key (σ : ℝ) (hσ : |σ| = e) : v + σ • u ∈ slopeBody D b := by
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have h2 := neg_abs_le (σ * u j)
      rw [abs_mul, hσ] at h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [he j]
    · calc ∑ j, (D.A i j : ℝ) * (v + σ • u) j
          = ∑ j, (D.A i j : ℝ) * v j + σ * ∑ j, (D.A i j : ℝ) * u j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by simp; ring
        _ = b i := by rw [hA, hu, mul_zero, add_zero]
  have h2 := hext _ (key e (abs_of_pos he0)) _ (key (-e) (by rw [abs_neg, abs_of_pos he0]))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have h3 : v + e • u = v := h2.1
  exact (smul_eq_zero.1 (add_eq_left.1 h3)).resolve_left he0.ne'

/-- A square submatrix of full rank inside a matrix with independent columns. -/
theorem exists_rows {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix (Fin m) σ ℝ)
    (hM : ∀ g, M.mulVec g = 0 → g = 0) : ∃ f : σ → Fin m, (M.submatrix f id).det ≠ 0 := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ M.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have inj : ∀ g : σ → ℝ, (M.submatrix a id).mulVec g = 0 → g = 0 := fun g hg => by
    refine hM g (funext fun i => ?_)
    have hle : Submodule.span ℝ (range M.row) ≤
        LinearMap.ker ((dotProductBilin ℝ ℝ).flip g : (σ → ℝ) →ₗ[ℝ] ℝ) := by
      rw [← hspan]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      exact congrFun hg x
    exact hle (Submodule.subset_span ⟨i, rfl⟩)
  have c1 : Fintype.card κ ≤ Fintype.card σ := by
    simpa using hli.fintype_card_le_finrank
  have c2 : Fintype.card σ ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (M.submatrix a id).mulVecLin)
      ((injective_iff_map_eq_zero _).2 inj)
    simpa using this
  let e : σ ≃ κ := Fintype.equivOfCardEq (le_antisymm c2 c1)
  refine ⟨a ∘ e, fun h => ?_⟩
  obtain ⟨g, hg, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hg (inj g (funext fun x => ?_))
  have := congrFun h0 (e.symm x)
  simpa [Matrix.mulVec, dotProduct] using this

/-- **The vertices are integral when `A` is totally unimodular.** -/
theorem integral_of_unimodular (hA : D.A.IsTotallyUnimodular) {v : E n}
    (hv : v ∈ extremePoints ℝ (slopeBody D b)) (i : Fin n) : ∃ z : ℤ, v i = z := by
  classical
  let σ := {j // v j ≠ 0}
  let Mt : Matrix (Fin m) σ ℝ := fun i j => D.A i j
  have ext0 (g : σ → ℝ) (i : Fin m) :
      ∑ j, (D.A i j : ℝ) * (if h : v j ≠ 0 then g ⟨j, h⟩ else 0) = ∑ j : σ, (D.A i j : ℝ) * g j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j ≠ 0),
      Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ v j ≠ 0) (fun j hj => by
        rw [dite_eq_right (Finset.mem_filter.1 hj).2, mul_zero]), add_zero,
      ← Finset.sum_subtype_of_mem _ (p := fun j => v j ≠ 0) fun j hj => (Finset.mem_filter.1 hj).2]
    refine Finset.sum_bij' (fun j _ => j) (fun j _ => j) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [σ]
  have hM (g : σ → ℝ) (hg : Mt.mulVec g = 0) : g = 0 := by
    have h1 := eq_zero_of_extreme hv
      (u := WithLp.toLp 2 fun j => if h : v j ≠ 0 then g ⟨j, h⟩ else 0)
      (fun i => (ext0 g i).trans (congrFun hg i)) (fun j hj => by simp [hj])
    funext j
    have h2 := congrArg (fun x : E n => x j) h1
    simpa [j.2] using h2
  obtain ⟨f, hf⟩ := exists_rows Mt hM
  let Q : Matrix σ σ ℤ := D.A.submatrix f Subtype.val
  have hQ : Mt.submatrix f id = Q.map (Int.castRingHom ℝ) := rfl
  have hdet : IsUnit Q.det := by
    have h1 : Q.det ≠ 0 := fun h => hf (by
      rw [hQ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero])
    obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff_fintype _).1 hA σ f Subtype.val
    change (s : ℤ) = Q.det at hs
    rcases s with _ | _ | _
    · exact absurd hs.symm h1
    · exact Int.isUnit_iff.2 (.inr hs.symm)
    · exact Int.isUnit_iff.2 (.inl hs.symm)
  let z : σ → ℤ := Q⁻¹.mulVec fun x => b (f x)
  have hz : Q.mulVec z = fun x => b (f x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hd : (fun j : σ => (z j : ℝ) - v j) = 0 := by
    by_contra hne
    refine hf (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, funext fun x => ?_⟩)
    have h1 : ∑ j : σ, (D.A (f x) j : ℝ) * z j = b (f x) := by
      have := congrFun hz x
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply] at this
      exact_mod_cast this
    have h2 : ∑ j : σ, (D.A (f x) j : ℝ) * v j = b (f x) := by
      rw [← ext0 (fun j => v j) (f x), ← hv.1.2 (f x)]
      exact Finset.sum_congr rfl fun j _ => by by_cases h : v j = 0 <;> simp [h]
    change ∑ j : σ, (D.A (f x) j : ℝ) * ((z j : ℝ) - v j) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  by_cases h : v i = 0
  · exact ⟨0, by simp [h]⟩
  · exact ⟨z ⟨i, h⟩, (sub_eq_zero.1 (congrFun hd ⟨i, h⟩)).symm⟩

end ReflectedFiber.Period
