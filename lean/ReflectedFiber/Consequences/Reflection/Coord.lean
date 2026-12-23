module

public import ReflectedFiber.Consequences.Formulas
public import ReflectedFiber.Consequences.Reflection.Face

/-!
# Coordinate faces and explicit matrices

* `isSmoothFace_coord`: a point of the body at which exactly one coordinate constraint is active lies
  on a smooth face. The inward normal is the normalized projection of the unit vector to `V`.
* `coe_apply_nondegenerate`, `coe_apply_face`: `C v = p ∑ ⟪v, g⟫ g` in the two situations of the
  first section of Chapter 6. With `v = n` this is the direction of reflection.
-/

public section

open Filter Finset Topology
open ReflectedFiber.Columns ReflectedFiber.Reflection
open scoped RealInnerProductSpace

namespace ReflectedFiber.Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D} {S : ScalingLimit F}
  {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V}

/-! ### Coordinate faces -/

/-- The inward unit normal in `V` of the constraint `z_i ≥ 0`. -/
@[expose] noncomputable def coordNormal (S : ScalingLimit F) (i : Fin n) : S.V :=
  ‖S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ))‖⁻¹ •
    S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ))

theorem inner_proj_single (S : ScalingLimit F) (i : Fin n) (v : S.V) :
    ⟪S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ)), v⟫ = (v : E n) i := by
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := S.V) v
    (EuclideanSpace.single i (1 : ℝ))
  rw [h]
  simp [EuclideanSpace.inner_single_left]

/-- **Smooth coordinate faces.** Let `x₀` be a point of the body at which the constraint `z_i ≥ 0` is
active in the limit and every other constraint which does not vanish identically has a positive
scaled slack. Then `x₀` lies on a smooth face, with inward normal the projection of `e_i`. -/
theorem isSmoothFace_coord {x₀ : S.V} (hx : x₀ ∈ S.body) {i : Fin n} (hi : i ∉ tight S)
    (hact : ¬ ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k i + (x₀ : E n) i)
    (hoth : ∀ j ∉ tight S, j ≠ i → ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k j + (x₀ : E n) j) :
    IsSmoothFace S.body x₀ (coordNormal S i) := by
  have he : S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
    intro h0
    refine hi ((mem_tight S).2 fun x hxK => ?_)
    have := inner_proj_single S i ⟨x, S.K_subset_V hxK⟩
    rw [h0, inner_zero_left] at this
    exact this.symm
  refine ⟨norm_smul_inv_norm he, ?_⟩
  have hnear : ∀ᶠ y : S.V in 𝓝 x₀, ∀ j, j ∉ tight S → j ≠ i →
      ∃ c > 0, ∀ᶠ k in atTop, c ≤ offset S k j + (y : E n) j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j ∉ tight S ∧ j ≠ i
    · obtain ⟨c, hc, h⟩ := hoth j hj.1 hj.2
      have hcont : Continuous fun y : S.V => (y : E n) j := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds
        (show (x₀ : E n) j - c / 2 < (x₀ : E n) j by linarith))] with y hy _ _
      exact ⟨c / 2, half_pos hc, h.mono fun k hk => by linarith⟩
    · exact .of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ hj
  filter_upwards [hnear] with y hy
  have hxw := weak_of_mem_K S hx
  have hsign : 0 ≤ ⟪coordNormal S i, y - x₀⟫ ↔ (x₀ : E n) i ≤ (y : E n) i := by
    have h1 : ⟪coordNormal S i, y - x₀⟫ =
        ‖S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ))‖⁻¹ *
          ⟪S.V.orthogonalProjectionOnto (EuclideanSpace.single i (1 : ℝ)), y - x₀⟫ := by
      rw [coordNormal, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        ← Submodule.coe_inner]
    rw [h1, inner_proj_single,
      mul_nonneg_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 he)), Submodule.coe_sub,
      PiLp.sub_apply, sub_nonneg]
  rw [hsign]
  constructor
  · intro hyK
    by_contra! hlt
    refine hact ⟨((x₀ : E n) i - (y : E n) i) / 2, by linarith, ?_⟩
    filter_upwards [weak_of_mem_K S hyK i (((x₀ : E n) i - (y : E n) i) / 2) (by linarith)]
      with k hk
    linarith
  · intro hle
    refine (mem_K_iff S).2 ⟨V_eq_W S ▸ y.2, fun j ε hε => ?_⟩
    by_cases hj : j ∈ tight S
    · have h1 : (y : E n) j = 0 := ((mem_W S).1 (V_eq_W S ▸ y.2)).2 j hj
      have h2 : (x₀ : E n) j = 0 := (mem_tight S).1 hj _ hx
      filter_upwards [hxw j ε hε] with k hk
      rwa [h1, ← h2]
    · by_cases hji : j = i
      · subst hji
        filter_upwards [hxw j ε hε] with k hk
        linarith
      · obtain ⟨c, hc, h⟩ := hy j hj hji
        filter_upwards [h] with k hk
        linarith

/-! ### The explicit matrices -/

/-- If `V = ker A`, then `C v = p ∑ ⟪v, g⟫ g`. -/
theorem coe_apply_nondegenerate (hker : ∀ v : E n, v ∈ S.V ↔ ∀ i, ∑ j, (D.A i j : ℝ) * v j = 0)
    (hC : IsEffective S Λ C) (v : S.V) :
    (C v : E n) = D.prob • ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ • toE g := by
  have hmem : D.prob • ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ • toE g ∈ S.V :=
    S.V.smul_mem _ (S.V.sum_mem fun g hg =>
      S.V.smul_mem _ ((hker _).2 (sum_move_eq_zero hg)))
  have h : C v = ⟨_, hmem⟩ := ext_inner_right ℝ fun w => by
    rw [nondegenerateFormula S Λ hker C hC v w, Submodule.coe_inner, real_inner_smul_left, sum_inner]
    refine congrArg _ (sum_congr rfl fun g _ => ?_)
    rw [real_inner_smul_left, real_inner_comm (toE g) (w : E n)]
  rw [h]

/-- On a coordinate face `C v = p ∑ ⟪v, g⟫ g`, summed over the moves with `g_J = 0`. -/
theorem coe_apply_face {J : Finset (Fin n)} (hJ : ∀ i ∈ J, ∀ k (z : F.State k), z.1 i = 0)
    (hdiv : ∀ i ∉ J, Tendsto (fun k => F.coordMax k i) atTop atTop)
    (hV : ∀ v : E n, v ∈ S.V ↔ (∀ i, ∑ j, (D.A i j : ℝ) * v j = 0) ∧ ∀ i ∈ J, v i = 0)
    (hC : IsEffective S Λ C) (v : S.V) :
    (C v : E n) = D.prob • ∑ g ∈ D.moves with ∀ i ∈ J, g i = 0, ⟪(v : E n), toE g⟫ • toE g := by
  have hmem : D.prob • ∑ g ∈ D.moves with ∀ i ∈ J, g i = 0, ⟪(v : E n), toE g⟫ • toE g ∈ S.V :=
    S.V.smul_mem _ (S.V.sum_mem fun g hg => S.V.smul_mem _
      (face_move_mem_V S hV (mem_filter.1 hg).1 (mem_filter.1 hg).2))
  have h : C v = ⟨_, hmem⟩ := ext_inner_right ℝ fun w => by
    rw [faceFormula S Λ J hJ hdiv hV C hC v w, Submodule.coe_inner, real_inner_smul_left, sum_inner]
    refine congrArg _ (sum_congr rfl fun g _ => ?_)
    rw [real_inner_smul_left, real_inner_comm (toE g) (w : E n)]
  rw [h]

end ReflectedFiber.Consequences
