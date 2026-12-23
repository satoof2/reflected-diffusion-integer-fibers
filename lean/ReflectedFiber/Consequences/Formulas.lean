module

public import ReflectedFiber.Columns
public import ReflectedFiber.Contracts

/-!
# The nondegenerate formula and the formula on a coordinate face

The first section of Chapter 6 (`paper/consequences.tex`, "The nondegenerate formula").

* `nondegenerateFormula`: if `V = ker A`, then `C = p ∑ g gᵀ` on `V`, summed over all moves.
* `faceFormula`: on the coordinate face `J` only the moves with `g_J = 0` enter. The factor
  `p = 1 / (4 s)` keeps the number `s` of all moves.
* `face_H_eq`, `face_Y_eq`, `face_move_mem_V`: "Then `H = J₀` and `Y = {0}`" (up to the translation
  allowed in Theorem A), and each remaining move belongs to `V`.
* `mem_V_iff_of_positive`: a strictly positive feasible point after scaling gives `V = ker A`.
* `nondegenerateFormula_of_positive`: the first formula under that hypothesis.
* `faceFormula_empty`: the case of an empty `J`.

Both formulas follow from `inner_effective`. If no edge of `Y` has a nonzero displacement, the
potential `f` cancels, and a move in `V` pairs with every admissible covector exactly as `v` does.
-/

public section

open Filter Finset Topology
open ReflectedFiber.Columns
open scoped RealInnerProductSpace

namespace ReflectedFiber.Consequences

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

/-! ### The cell problem without transverse edges -/

/-- If every edge of `Y` has displacement zero, the potential cancels. -/
theorem cellCost_eq {H : Finset (Fin n)} {Y : Finset (H → ℤ)}
    (hY : ∀ g ∈ D.moves, ∀ y ∈ Y, y + restr H g ∈ Y → restr H g = 0) (l : E n)
    (f : (H → ℤ) → ℝ) :
    D.cellCost H Y l f = #Y * ∑ g ∈ D.moves with restr H g = 0, ⟪l, toE g⟫ ^ 2 := by
  rw [MoveData.cellCost, sum_filter, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  split_ifs with h
  · simp only [h, add_zero, filter_mem_eq_inter, inter_self, add_sub_cancel_right, sum_const,
      nsmul_eq_mul]
  · rw [filter_false_of_mem fun y hy hyg => h (hY g hg y hy hyg), sum_empty, mul_zero]

/-- The effective matrix when every edge of `Y` has displacement zero and every move with `g_H = 0`
belongs to `V`. -/
theorem inner_effective {S : ScalingLimit F} {Λ : BoundedLabels F} {C : S.V →L[ℝ] S.V}
    (hC : IsEffective S Λ C)
    (hY : ∀ g ∈ D.moves, ∀ y ∈ Λ.Y, y + restr Λ.H g ∈ Λ.Y → restr Λ.H g = 0)
    (hV : ∀ g ∈ D.moves, restr Λ.H g = 0 → toE g ∈ S.V) (v w : S.V) :
    ⟪C v, w⟫ = D.prob * ∑ g ∈ D.moves with restr Λ.H g = 0,
      ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫ := by
  have hcard : (#Λ.Y : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 Λ.Y_nonempty).ne'
  have quad (v : S.V) : ⟪C v, v⟫ =
      D.prob * ∑ g ∈ D.moves with restr Λ.H g = 0, ⟪(v : E n), toE g⟫ ^ 2 := by
    obtain ⟨l, f, hl, h⟩ := (hC.formula v).1
    rw [h, cellCost_eq hY, ← mul_assoc, div_mul_cancel₀ _ hcard]
    congr 1
    refine sum_congr rfl fun g hg => ?_
    have hg' := hV g (mem_filter.1 hg).1 (mem_filter.1 hg).2
    have e : ⟪((S.V.orthogonalProjectionOnto l : S.V) : E n), toE g⟫ = ⟪l, toE g⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := S.V) ⟨_, hg'⟩ l
    rw [← hl, e]
  -- polarization
  have h := quad (v + w)
  have hs : ⟪C w, v⟫ = ⟪C v, w⟫ := by rw [hC.symm w v, real_inner_comm]
  have e : ∑ g ∈ D.moves with restr Λ.H g = 0, ⟪((v + w : S.V) : E n), toE g⟫ ^ 2 =
      ∑ g ∈ D.moves with restr Λ.H g = 0, ⟪(v : E n), toE g⟫ ^ 2 +
      ∑ g ∈ D.moves with restr Λ.H g = 0, ⟪(w : E n), toE g⟫ ^ 2 +
      2 * ∑ g ∈ D.moves with restr Λ.H g = 0, ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫ := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [Submodule.coe_add, inner_add_left]
    ring
  rw [e, map_add, inner_add_left, inner_add_right, inner_add_right, quad v, quad w, hs] at h
  linarith

/-! ### Bounded coordinates -/

/-- A coordinate with bounded maximum vanishes on `K`. -/
theorem mem_tight_of_mem_H (S : ScalingLimit F) (Λ : BoundedLabels F) {i : Fin n} (hi : i ∈ Λ.H) :
    i ∈ tight S := by
  obtain ⟨B, hB⟩ := Λ.bounded i hi
  refine (mem_tight S).2 fun x hx => ?_
  have hle (k : ℕ) (z : F.State k) : (z.1 i : ℝ) ≤ B := by
    exact_mod_cast (le_sup' (fun z : F.State k => z.1 i) (mem_univ z)).trans (hB k)
  have hnn (k : ℕ) (z : F.State k) : (0 : ℝ) ≤ z.1 i := by exact_mod_cast z.2.1 i
  refine abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨k, hk, hk'⟩ := ((eventually_exists_scaled_near S (half_pos hε)).and
    (((tendsto_scale_real (F := F)).const_div_atTop (B : ℝ)).eventually_lt_const
      (half_pos hε))).exists
  obtain ⟨z, hz⟩ := hk x hx
  have h1 := (abs_apply_sub_le _ _ i).trans_lt hz
  have h2 : |S.scaled k z i| ≤ B / F.scale k := by
    rw [S.scaled_apply, abs_div, abs_of_pos (F.scale_cast_pos k)]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (F.scale_cast_pos k).le <;>
      linarith [hle k z, hle k (S.base k), hnn k z, hnn k (S.base k)]
  rw [abs_sub_comm] at h1
  have h3 := abs_sub_abs_le_abs_sub (x i) (S.scaled k z i)
  linarith

/-- A coordinate with bounded maximum vanishes on `V`. -/
theorem apply_eq_zero_of_mem_H (S : ScalingLimit F) (Λ : BoundedLabels F) {v : E n} (hv : v ∈ S.V)
    {i : Fin n} (hi : i ∈ Λ.H) : v i = 0 :=
  ((mem_W S).1 (V_eq_W S ▸ hv)).2 i (mem_tight_of_mem_H S Λ hi)

theorem sum_move_eq_zero {g : Fin n → ℤ} (hg : g ∈ D.moves) (r : Fin m) :
    ∑ j, (D.A r j : ℝ) * toE g j = 0 := by
  have h := congrFun (D.mulVec_eq_zero g hg) r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  simp only [toE_apply]
  exact_mod_cast h

/-! ### The nondegenerate formula -/

/-- **The nondegenerate formula.** If `V = ker A`, then `C = p ∑ g gᵀ` on `V`. -/
theorem nondegenerateFormula (S : ScalingLimit F) (Λ : BoundedLabels F) :
    Contract.NondegenerateFormula S Λ := by
  intro hker C hC v w
  have hV (g) (hg : g ∈ D.moves) : toE g ∈ S.V := (hker _).2 (sum_move_eq_zero hg)
  have hH (g) (hg : g ∈ D.moves) : restr Λ.H g = 0 := by
    funext i
    have h := apply_eq_zero_of_mem_H S Λ (hV g hg) i.2
    rw [toE_apply] at h
    exact_mod_cast h
  rw [inner_effective hC (fun g hg _ _ _ => hH g hg) (fun g hg _ => hV g hg),
    filter_true_of_mem hH]

/-! ### A strictly positive feasible point -/

/-- Rounding to a lattice with an error that is uniform over its span. -/
theorem exists_round_uniform (Γ : AddSubgroup (Fin n → ℤ)) :
    ∃ c, ∀ x ∈ Submodule.span ℝ (toE '' (Γ : Set (Fin n → ℤ))), ∃ u ∈ Γ, ‖toE u - x‖ ≤ c := by
  let b := Module.finBasis ℝ (Submodule.span ℝ (toE '' (Γ : Set (Fin n → ℤ))))
  choose c hc using fun t => exists_round Γ (b t).2
  refine ⟨∑ t, c t, fun x hx => ?_⟩
  choose u hu h using fun t => hc t (b.repr ⟨x, hx⟩ t)
  refine ⟨∑ t, u t, sum_mem fun t _ => hu t, ?_⟩
  have h1 : toE (∑ t, u t) = ∑ t, toE (u t) := by
    ext i
    simp [Finset.sum_apply]
  have h2 : x = ∑ t, b.repr ⟨x, hx⟩ t • (b t : E n) := by
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  have h3 : toE (∑ t, u t) - x = ∑ t, (toE (u t) - b.repr ⟨x, hx⟩ t • (b t : E n)) := by
    rw [sum_sub_distrib, ← h1, ← h2]
  rw [h3]
  exact norm_sum_le_of_le _ fun t _ => h t

/-- "A strictly positive feasible point after scaling": for infinitely many `L`, the real polytope
`{x : A x = b_L / L}` has a point whose coordinates are at least a fixed `δ > 0`. -/
@[expose] def PositivePoint (F : FiberFamily D) : Prop :=
  ∃ δ > 0, ∃ᶠ k in atTop, ∃ x : E n, (∀ i, δ ≤ x i) ∧
    ∀ r, ∑ i, (D.A r i : ℝ) * x i = F.rhs k r / F.scale k

/-- A strictly positive feasible point excludes collapse in the kernel: `V = ker A`. -/
theorem mem_V_iff_of_positive (S : ScalingLimit F) (hpos : PositivePoint F) (v : E n) :
    v ∈ S.V ↔ ∀ r, ∑ j, (D.A r j : ℝ) * v j = 0 := by
  rw [V_eq_W S, mem_W]
  refine ⟨And.left, fun hv => ⟨hv, fun i hi => ?_⟩⟩
  obtain ⟨δ, hδ, hfreq⟩ := hpos
  let Γ : AddSubgroup (Fin n → ℤ) :=
    { carrier := {z | ∀ r, ∑ i, D.A r i * z i = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy r => by simp [mul_add, sum_add_distrib, hx r, hy r]
      neg_mem' := fun {x} hx r => by simp [hx r] }
  obtain ⟨R, hR⟩ := exists_round_uniform Γ
  -- a real feasible point with positive slack is close to a state
  have round (k : ℕ) (hk : R / F.scale k < δ / 2) (p : E n) (hp : ∀ j, δ / 2 ≤ p j)
      (hA : ∀ r, ∑ j, (D.A r j : ℝ) * p j = F.rhs k r / F.scale k) :
      ∃ z : F.State k, ∀ j, |(z.1 j : ℝ) / F.scale k - p j| ≤ R / F.scale k := by
    have hL := F.scale_cast_pos k
    have hbase (r) : ∑ j, (D.A r j : ℝ) * (S.base k).1 j = F.rhs k r := by
      have h := congrFun (S.base k).2.2 r
      simp only [Matrix.mulVec, dotProduct] at h
      exact_mod_cast h
    obtain ⟨u, hu, hur⟩ := hR ((F.scale k : ℝ) • p - toE (S.base k).1)
      (mem_span_int_solutions D.A _ fun r => by
        have e : ∑ j, (D.A r j : ℝ) * ((F.scale k : ℝ) • p - toE (S.base k).1) j =
            F.scale k * ∑ j, (D.A r j : ℝ) * p j - ∑ j, (D.A r j : ℝ) * (S.base k).1 j := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply]
          ring
        rw [e, hA, hbase, mul_div_cancel₀ _ hL.ne', sub_self])
    have hj (j) : |(((S.base k).1 + u) j : ℝ) / F.scale k - p j| ≤ R / F.scale k := by
      have h1 := (PiLp.norm_apply_le (toE u - ((F.scale k : ℝ) • p - toE (S.base k).1)) j).trans hur
      have e : (((S.base k).1 + u) j : ℝ) / F.scale k - p j =
          (toE u - ((F.scale k : ℝ) • p - toE (S.base k).1)) j / F.scale k := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toE_apply, Pi.add_apply,
          Int.cast_add]
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right h1 hL.le
    refine ⟨⟨(S.base k).1 + u, fun j => ?_, ?_⟩, hj⟩
    · have h1 := (abs_le.1 (hj j)).1
      have h2 : 0 < (((S.base k).1 + u) j : ℝ) / F.scale k := by linarith [hp j]
      have h3 := (div_pos_iff_of_pos_right hL).1 h2
      exact_mod_cast h3.le
    · rw [Matrix.mulVec_add, (S.base k).2.2]
      funext r
      have := hu r
      simp [Matrix.mulVec, dotProduct, this]
  let c := δ / (2 * (‖v‖ + 1))
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  have hc : 0 < c := by positivity
  have hcv (j) : c * |v j| ≤ δ / 2 := by
    have h1 : |v j| ≤ ‖v‖ + 1 := (PiLp.norm_apply_le v j).trans (by linarith)
    calc c * |v j| ≤ c * (‖v‖ + 1) := by gcongr
      _ = δ / 2 := by simp only [c]; field_simp
  have hzero : c * |v i| = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (by positivity)
    obtain ⟨k, ⟨x, hx, hxA⟩, ⟨hk1, hk2⟩, hk3⟩ := (hfreq.and_eventually
      ((((tendsto_scale_real (F := F)).const_div_atTop R).eventually_lt_const (half_pos hδ)).and
        (((tendsto_scale_real (F := F)).const_div_atTop R).eventually_lt_const
          (show 0 < ε / 4 by positivity)) |>.and
        (S.eventually_dist_scaled_X_lt (show 0 < ε / 4 by positivity)))).exists
    obtain ⟨z, hz⟩ := round k hk1 x (fun j => by linarith [hx j]) hxA
    obtain ⟨w, hw⟩ := round k hk1 (x + c • v)
      (fun j => by
        have h1 : |c * v j| ≤ δ / 2 := by rw [abs_mul, abs_of_pos hc]; exact hcv j
        have h2 := (abs_le.1 h1).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [hx j])
      (fun r => by
        have e : ∑ j, (D.A r j : ℝ) * (x + c • v) j =
            ∑ j, (D.A r j : ℝ) * x j + c * ∑ j, (D.A r j : ℝ) * v j := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [e, hv, mul_zero, add_zero, hxA])
    have small (y : F.State k) : |S.scaled k y i| < ε / 4 := by
      have h1 := (abs_apply_sub_le (S.scaled k y) (S.X k y) i).trans_lt (hk3 y)
      rwa [(mem_tight S).1 hi _ (S.X_mem_K k y), sub_zero] at h1
    have h1 := abs_le.1 (hz i)
    have h2 := abs_le.1 (hw i)
    rw [← offset_add_scaled S] at h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    have h3 := abs_lt.1 (small z)
    have h4 := abs_lt.1 (small w)
    have h5 : |c * v i| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hc] at h5
    rwa [zero_add]
  exact abs_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hc.ne')

/-- The nondegenerate formula for a family with a strictly positive feasible point after scaling. -/
theorem nondegenerateFormula_of_positive (S : ScalingLimit F) (Λ : BoundedLabels F)
    (hpos : PositivePoint F) {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) (v w : S.V) :
    ⟪C v, w⟫ = D.prob * ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫ :=
  nondegenerateFormula S Λ (mem_V_iff_of_positive S hpos) C hC v w

/-! ### Coordinate faces -/

/-- "Then `H = J₀`." -/
theorem face_H_eq (Λ : BoundedLabels F) {J : Finset (Fin n)}
    (hJ : ∀ i ∈ J, ∀ k (z : F.State k), z.1 i = 0)
    (hdiv : ∀ i ∉ J, Tendsto (fun k => F.coordMax k i) atTop atTop) : Λ.H = J := by
  ext i
  constructor
  · intro hi
    by_contra h
    obtain ⟨B, hB⟩ := Λ.bounded i hi
    obtain ⟨k, hk⟩ := ((hdiv i h).eventually_gt_atTop B).exists
    exact (hB k).not_gt hk
  · intro hi
    by_contra h
    obtain ⟨k, hk⟩ := ((Λ.diverging i h).eventually_gt_atTop 0).exists
    obtain ⟨z, -, hz⟩ := exists_mem_eq_sup' (univ_nonempty (α := F.State k)) fun z => z.1 i
    exact hk.ne' (hz.trans (hJ i hi k z))

/-- "And `Y = {0}`", up to the translation allowed in Theorem A. -/
theorem face_Y_eq (Λ : BoundedLabels F) (hH : ∀ i ∈ Λ.H, ∀ k (z : F.State k), z.1 i = 0) (k : ℕ) :
    Λ.Y = {-Λ.shift k} := by
  classical
  refine Λ.Y_nonempty.subset_singleton_iff.1 fun y hy => mem_singleton.2 ?_
  have h : y + Λ.shift k ∈ univ.image fun z : F.State k => restr Λ.H z.1 := by
    rw [Λ.image_eq k]
    exact mem_image_of_mem _ hy
  obtain ⟨z, -, hz⟩ := mem_image.1 h
  have h0 : restr Λ.H z.1 = 0 := funext fun i => hH i i.2 k z
  exact eq_neg_of_add_eq_zero_left (hz.symm.trans h0)

/-- "Each belongs to `V`": the moves that keep the face. -/
theorem face_move_mem_V (S : ScalingLimit F) {J : Finset (Fin n)}
    (hV : ∀ v : E n, v ∈ S.V ↔ (∀ i, ∑ j, (D.A i j : ℝ) * v j = 0) ∧ ∀ i ∈ J, v i = 0)
    {g : Fin n → ℤ} (hg : g ∈ D.moves) (h : ∀ i ∈ J, g i = 0) : toE g ∈ S.V :=
  (hV _).2 ⟨sum_move_eq_zero hg, fun i hi => by rw [toE_apply, h i hi, Int.cast_zero]⟩

/-- **The formula on a coordinate face.** -/
theorem faceFormula (S : ScalingLimit F) (Λ : BoundedLabels F) : Contract.FaceFormula S Λ := by
  intro J hJ hdiv hV C hC v w
  have hH := face_H_eq Λ hJ hdiv
  have hY := face_Y_eq Λ (fun i hi => hJ i (hH ▸ hi)) 0
  have hr (g : Fin n → ℤ) : restr Λ.H g = 0 ↔ ∀ i ∈ J, g i = 0 := by
    rw [← hH]
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.2⟩
  rw [inner_effective hC (fun g _ y hy hyg => ?_)
    fun g hg h => face_move_mem_V S hV hg ((hr g).1 h)]
  · simp only [hr]
  · rw [hY, mem_singleton] at hy hyg
    exact add_eq_left.1 (hyg.trans hy.symm)

/-- The empty face: all coordinate maxima diverge, `V = ker A` and every move enters. -/
theorem faceFormula_empty (S : ScalingLimit F) (Λ : BoundedLabels F)
    (hdiv : ∀ i, Tendsto (fun k => F.coordMax k i) atTop atTop)
    (hV : ∀ v : E n, v ∈ S.V ↔ ∀ i, ∑ j, (D.A i j : ℝ) * v j = 0)
    {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) (v w : S.V) :
    ⟪C v, w⟫ = D.prob * ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ * ⟪(w : E n), toE g⟫ := by
  simpa using faceFormula S Λ ∅ (by simp) (fun i _ => hdiv i) (by simpa using hV) C hC v w

end ReflectedFiber.Consequences
