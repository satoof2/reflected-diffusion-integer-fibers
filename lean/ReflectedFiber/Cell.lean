module

public import ReflectedFiber.Cell.Labels
import ReflectedFiber.Cell.LeastSquares

/-!
# Theorem A: classification of the effective matrix

* `exists_form`: the minimum in Theorem A is attained and is a quadratic form in `v`.
* `cellCost_pos`: the form is positive definite. An admissible pair of cost zero gives a function
  that is constant on every fiber, so the covector vanishes on `K`.
* `widthForm_eq`: the finite cell problem in the lattice coordinates of a chart.
* `tendsto_widthForm`: convergence of the finite cell minima.
* `theoremA`: **Theorem A**, for the family on which the coordinate maxima are classified.
* `subsequenceExists`: every family has such a subsequence.

No auxiliary subsequence is extracted: `Cell.LabelSystem` holds for the family itself.
-/

@[expose] public section

open Filter Finset Topology
open ReflectedFiber.Columns ReflectedFiber.Geometry
open scoped RealInnerProductSpace

namespace ReflectedFiber.Cell

variable {m n : ℕ} {D : MoveData m n}

/-! ### The minimum over covectors and layer potentials -/

theorem cellCost_nonneg (H : Finset (Fin n)) (Y : Finset (H → ℤ)) (l : E n) (f : (H → ℤ) → ℝ) :
    0 ≤ D.cellCost H Y l f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The vector of residuals, indexed by all pairs; it vanishes at pairs that are not edges. -/
private noncomputable def residual (D : MoveData m n) (H : Finset (Fin n)) (Y : Finset (H → ℤ)) :
    (E n × ((H → ℤ) → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (D.moves × Y) where
  toFun p := WithLp.toLp 2 fun e => if e.2.1 + restr H e.1.1 ∈ Y then
    ⟪p.1, toE e.1.1⟫ + p.2 (e.2.1 + restr H e.1.1) - p.2 e.2.1 else 0
  map_add' p q := by
    ext e
    simp only [PiLp.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
    split_ifs <;> ring
  map_smul' r p := by
    ext e
    simp only [PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, real_inner_smul_left,
      smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem norm_residual (H : Finset (Fin n)) (Y : Finset (H → ℤ)) (l : E n)
    (f : (H → ℤ) → ℝ) : ‖residual D H Y (l, f)‖ ^ 2 = D.cellCost H Y l f := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, MoveData.cellCost,
    ← sum_coe_sort D.moves]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_filter, ← sum_coe_sort Y]
  refine sum_congr rfl fun y _ => ?_
  change (if _ then _ else _) ^ 2 = _
  split_ifs <;> simp

/-- The minimum in Theorem A is attained and is the quadratic form of a symmetric operator. -/
theorem exists_form (D : MoveData m n) (V : Submodule ℝ (E n)) (H : Finset (Fin n))
    (Y : Finset (H → ℤ)) : ∃ C : V →L[ℝ] V, (∀ v w, ⟪C v, w⟫ = ⟪v, C w⟫) ∧
      ∀ v, IsLeast (D.cellValues V H Y v) ⟪C v, v⟫ := by
  obtain ⟨C, hs, hC⟩ := exists_schur
    (residual D H Y ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ V.subtype)
    (residual D H Y ∘ₗ LinearMap.prodMap Vᗮ.subtype LinearMap.id)
  have hp : 0 ≤ D.prob / #Y := div_nonneg D.prob_pos.le (Nat.cast_nonneg _)
  have key (v : V) (u : Vᗮ) (f : (H → ℤ) → ℝ) :
      ‖(residual D H Y ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ V.subtype) v +
        (residual D H Y ∘ₗ LinearMap.prodMap Vᗮ.subtype LinearMap.id) (u, f)‖ ^ 2 =
        D.cellCost H Y (v + u) f := by
    rw [← norm_residual]
    simp only [LinearMap.comp_apply, ← map_add]
    simp
  refine ⟨(D.prob / #Y) • C, fun v w => ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, hs]
  · obtain ⟨⟨u, f⟩, h⟩ := (hC v).1
    dsimp only at h
    rw [key] at h
    refine ⟨v + u, f, ?_, ?_⟩
    · rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal u.2, add_zero]
    · rw [smul_apply, real_inner_smul_left, h]
  · rintro _ ⟨l, f, hl, rfl⟩
    have hu : l - v ∈ Vᗮ := by
      rw [← hl]
      exact V.sub_starProjection_mem_orthogonal l
    have h := (hC v).2 ⟨(⟨l - v, hu⟩, f), rfl⟩
    dsimp only at h
    rw [key, add_sub_cancel] at h
    rw [smul_apply, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left h hp

/-! ### Positivity -/

variable {F : FiberFamily D} (S : ScalingLimit F) (Λ : BoundedLabels F)

/-- A pair of cost zero has a covector that vanishes on `K`. -/
theorem inner_eq_zero_of_cellCost {l : E n} {f : (Λ.H → ℤ) → ℝ}
    (h : D.cellCost Λ.H Λ.Y l f = 0) {x : E n} (hx : x ∈ S.K) : ⟪l, x⟫ = 0 := by
  have h0 : ∀ g ∈ D.moves, ∀ y ∈ Λ.Y, y + restr Λ.H g ∈ Λ.Y →
      ⟪l, toE g⟫ + f (y + restr Λ.H g) - f y = 0 := by
    intro g hg y hy hyg
    have h1 := (sum_eq_zero_iff_of_nonneg fun g _ => sum_nonneg fun _ _ => sq_nonneg _).1 h g hg
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 y (mem_filter.2 ⟨hy, hyg⟩))
  -- the corrected coordinate is constant on every fiber
  let ψ (k : ℕ) (z : F.State k) : ℝ := ⟪l, toE z.1⟫ + f (restr Λ.H z.1 - Λ.shift k)
  have hstep (k : ℕ) (z w : F.State k) (hg : w.1 - z.1 ∈ D.moves) : ψ k w = ψ k z := by
    have e1 : restr Λ.H z.1 - Λ.shift k + restr Λ.H (w.1 - z.1) = restr Λ.H w.1 - Λ.shift k := by
      funext i
      simp only [restr, Pi.add_apply, Pi.sub_apply]
      ring
    have h1 := h0 _ hg _ (restr_sub_shift_mem Λ z) (e1 ▸ restr_sub_shift_mem Λ w)
    rw [e1, Columns.toE_sub, inner_sub_right] at h1
    simp only [ψ]
    linarith
  have hconst (k : ℕ) (z w : F.State k) : ψ k z = ψ k w := by
    obtain ⟨p⟩ := F.preconnected k z w
    induction p with
    | nil => rfl
    | cons hzw _ ih => exact (hzw.elim (hstep k _ _) fun h => (hstep k _ _ h).symm).symm.trans ih
  let M := ∑ y ∈ Λ.Y, |f y|
  have hM (k : ℕ) (z : F.State k) : |f (restr Λ.H z.1 - Λ.shift k)| ≤ M :=
    single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (restr_sub_shift_mem Λ z)
  have hscaled (k : ℕ) (z : F.State k) : |⟪l, S.scaled k z⟫| ≤ 2 * M / F.scale k := by
    rw [ScalingLimit.scaled, real_inner_smul_right, abs_mul, abs_of_pos
      (inv_pos.2 (F.scale_cast_pos k)), div_eq_inv_mul, inner_sub_right]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (F.scale_cast_pos k)).le
    have h1 := hconst k z (S.base k)
    simp only [ψ] at h1
    have h2 := abs_le.1 (hM k z)
    have h3 := abs_le.1 (hM k (S.base k))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine abs_nonpos_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  have hl : 0 < ‖l‖ + 1 := by positivity
  obtain ⟨k, hk, hk'⟩ := ((eventually_exists_scaled_near S (div_pos (half_pos hε) hl)).and
    (((tendsto_scale_real (F := F)).const_div_atTop (2 * M)).eventually_lt_const
      (half_pos hε))).exists
  obtain ⟨z, hz⟩ := hk x hx
  have h1 : |⟪l, x - S.scaled k z⟫| < ε / 2 := by
    refine (abs_real_inner_le_norm _ _).trans_lt ?_
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ hl] at hz
    nlinarith [norm_nonneg l, norm_nonneg (x - S.scaled k z)]
  have h2 := hscaled k z
  have h3 := abs_add_le ⟪l, x - S.scaled k z⟫ ⟪l, S.scaled k z⟫
  rw [← inner_add_right, sub_add_cancel] at h3
  linarith

/-- The minimum is positive for `v ≠ 0`. -/
theorem cellCost_pos {l : E n} {f : (Λ.H → ℤ) → ℝ}
    (hl : S.V.orthogonalProjectionOnto l ≠ 0) : 0 < D.cellCost Λ.H Λ.Y l f := by
  refine lt_of_le_of_ne (cellCost_nonneg _ _ _ _) fun h => hl ?_
  refine Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal ?_
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [real_inner_comm]
  induction hx using Submodule.span_induction with
  | mem x hx => exact inner_eq_zero_of_cellCost S Λ h.symm hx
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul r x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- The matrix of Theorem A exists. -/
theorem exists_isEffective : ∃ C, IsEffective S Λ C := by
  obtain ⟨C, hs, hC⟩ := exists_form D S.V Λ.H Λ.Y
  refine ⟨C, ⟨⟨hs, fun v hv => ?_⟩, hC⟩⟩
  obtain ⟨l, f, hl, h⟩ := (hC v).1
  rw [h]
  exact mul_pos (div_pos D.prob_pos (Nat.cast_pos.2 (card_pos.2 Λ.Y_nonempty)))
    (cellCost_pos S Λ (by rwa [hl]))

/-! ### Covectors and functionals of the label -/

variable {S} (c : Chart S)

/-- The longitudinal increments `⟪v, g⟫`. -/
noncomputable def incr (v : E n) (g : Fin n → ℤ) : ℝ := ⟪v, toE g⟫

theorem inner_eq_of_mem_orthogonal {u : E n} (hu : u ∈ S.Vᗮ) {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    ⟪u, toE g⟫ = ⟪u, toE (comb c.U (sigma c g))⟫ := by
  obtain ⟨r, hr⟩ := exists_move_eq c hg
  nth_rw 1 [hr]
  have hB : toE (comb c.B r) ∈ S.V := V_eq_W S ▸ (toE_mem_W_iff S).2 (c.comb_B_mem_intW r)
  rw [Columns.toE_add, inner_add_right, real_inner_comm, (Submodule.mem_orthogonal _ _).1 hu _ hB,
    zero_add]

/-- Every linear functional of the label is given by a covector orthogonal to `V`. -/
theorem exists_covector (μ : (Fin c.e → ℤ) →+ ℝ) :
    ∃ u ∈ S.Vᗮ, ∀ a, ⟪u, toE (comb c.U a)⟫ = μ a := by
  obtain ⟨_, G, hG⟩ := c.exists_inverse
  let φ : E n →L[ℝ] ℝ := ∑ t, μ (Pi.single t 1) • (ContinuousLinearMap.proj t ∘L G)
  have hφ (x) : φ x = ∑ t, μ (Pi.single t 1) * G x t := by simp [φ]
  refine ⟨(InnerProductSpace.toDual ℝ (E n)).symm φ, ?_, fun a => ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, hφ]
    have h := (hG (c.equivV.symm ⟨v, hv⟩) 0).2
    rw [map_zero, add_zero, c.realComb_equivV_symm] at h
    rw [h]
    simp
  · rw [InnerProductSpace.toDual_symm_apply, hφ]
    have h := (hG 0 (grid 1 a)).2
    rw [map_zero, zero_add, realComb_grid, inv_one, one_smul] at h
    rw [h]
    have h1 : a = ∑ t, a t • Pi.single t (1 : ℤ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1, map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_zsmul, zsmul_eq_mul, grid, inv_one, one_mul, mul_comm]

/-- The reduced energy of the abstract classification is the sum in Theorem A. -/
theorem energy_eq_cellCost (v u : E n) (μ : (Fin c.e → ℤ) →+ ℝ) (hu : u ∈ S.Vᗮ)
    (hμ : ∀ a, ⟪u, toE (comb c.U a)⟫ = μ a) (f : (Λ.H → ℤ) → ℝ) :
    energy D.moves (proj c Λ.H ∘ sigma c) Λ.Y (fun g => incr v g + μ (sigma c g)) f =
      D.cellCost Λ.H Λ.Y (v + u) f := by
  rw [energy, MoveData.cellCost]
  refine sum_congr rfl fun g hg => ?_
  simp only [Function.comp_apply, proj_sigma c Λ hg]
  refine sum_congr rfl fun y _ => ?_
  rw [inner_add_left, inner_eq_of_mem_orthogonal c hu hg, hμ, incr]

/-! ### The finite cell problem in coordinates -/

/-- The class modulo `V` of the states with label `a`. -/
noncomputable def cls (k : ℕ) (a : Fin c.e → ℤ) : E n ⧸ S.V :=
  S.label (S.base k).1 + S.label (comb c.U a)

theorem label_add (z w : Fin n → ℤ) : S.label (z + w) = S.label z + S.label w := by
  rw [ScalingLimit.label, Columns.toE_add, Submodule.Quotient.mk_add]
  rfl

theorem label_comb_B (j : Fin c.d → ℤ) : S.label (comb c.B j) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (V_eq_W S ▸ (toE_mem_W_iff S).2 (c.comb_B_mem_intW j))

theorem cls_lab (k : ℕ) (z : F.State k) : cls c k (c.lab k z) = S.label z.1 := by
  conv_rhs => rw [← c.point_col_lab k z, Chart.point, label_add, label_add, label_comb_B, add_zero]
  rfl

theorem cls_add (k : ℕ) (a : Fin c.e → ℤ) {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    cls c k (a + sigma c g) = cls c k a + S.label g := by
  obtain ⟨r, hr⟩ := exists_move_eq c hg
  have : S.label g = S.label (comb c.U (sigma c g)) := by
    conv_lhs => rw [hr, label_add, label_comb_B, zero_add]
  rw [this, cls, cls, comb_add, label_add, add_assoc]

theorem cls_injective (k : ℕ) : Function.Injective (cls c k) := by
  intro a a' h
  have h1 := (Submodule.Quotient.eq S.V).1 (add_left_cancel h)
  rw [← Columns.toE_sub, ← comb_sub, V_eq_W, toE_mem_W_iff, c.comb_U_mem_intW_iff] at h1
  exact sub_eq_zero.1 h1

theorem labels_eq (k : ℕ) : S.labels k = (c.labels k).map ⟨cls c k, cls_injective c k⟩ := by
  classical
  ext x
  simp only [ScalingLimit.labels, mem_image, mem_univ, true_and, Finset.mem_map, c.mem_labels,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, cls_lab c k z⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (cls_lab c k z).symm⟩

theorem card_labels (k : ℕ) : #(S.labels k) = #(c.labels k) := by
  rw [labels_eq c, card_map]

theorem widthCost_eq (k : ℕ) (v : S.V) (χ : E n ⧸ S.V → ℝ) :
    S.widthCost k v χ = energy D.moves (sigma c) (c.labels k) (incr v) (χ ∘ cls c k) := by
  classical
  rw [ScalingLimit.widthCost, energy]
  refine sum_congr rfl fun g hg => ?_
  rw [labels_eq c, sum_filter, sum_map, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have e : cls c k a + S.label g ∈ (c.labels k).map ⟨cls c k, cls_injective c k⟩ ↔
      a + sigma c g ∈ c.labels k := by
    rw [← cls_add c k a hg]
    exact mem_map' ⟨cls c k, cls_injective c k⟩
  simp only [Function.Embedding.coeFn_mk, e, Function.comp_apply, cls_add c k a hg, incr]

/-- The finite cell problem in the coordinates of a chart. -/
theorem widthForm_eq (k : ℕ) (v : S.V) : S.widthForm k v = D.prob *
    ((⨅ χ, energy D.moves (sigma c) (c.labels k) (incr v) χ) / #(c.labels k)) := by
  rw [ScalingLimit.widthForm, card_labels c, div_mul_eq_mul_div, mul_div_assoc]
  congr 2
  simp only [widthCost_eq c]
  exact (cls_injective c k).surjective_comp_right.iInf_comp
    (g := fun χ => energy D.moves (sigma c) (c.labels k) (incr v) χ)

/-! ### Theorem A -/

variable (S)

/-- **Convergence of the finite cell minima**, along the given family. -/
theorem tendsto_widthForm {C : S.V →L[ℝ] S.V} (hC : IsEffective S Λ C) (v : S.V) :
    Tendsto (fun k => S.widthForm k v) atTop (𝓝 ⟪C v, v⟫) := by
  obtain ⟨c⟩ := nonempty_chart S
  have h := labelSystem c Λ
  have hp := D.prob_pos
  obtain ⟨⟨l, f, hl, hlf⟩, hmin⟩ := hC.formula v
  have hY : (0 : ℝ) < #Λ.Y := Nat.cast_pos.2 (card_pos.2 Λ.Y_nonempty)
  let r := (#Λ.Y : ℝ)⁻¹ * D.cellCost Λ.H Λ.Y l f
  have hr : ⟪C v, v⟫ = D.prob * r := by rw [hlf]; simp only [r]; ring
  rw [hr, funext fun k => widthForm_eq c k v]
  refine Tendsto.const_mul _ ?_
  have bdd (k : ℕ) : BddBelow (Set.range fun χ =>
      energy D.moves (sigma c) (c.labels k) (incr v) χ) :=
    ⟨0, by rintro _ ⟨χ, rfl⟩; exact energy_nonneg _ _ _ _ _⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    have hlow := h.lower (incr v) (m := r) (fun μ f' => ?_) Λ.Y_nonempty (half_pos (sub_pos.2 ha))
    · filter_upwards [hlow] with k hk
      have hpos := h.cast_card_pos Λ.Y_nonempty k
      have h1 : (r - (r - a) / 2) * #(c.labels k) ≤
          ⨅ χ, energy D.moves (sigma c) (c.labels k) (incr v) χ :=
        le_ciInf fun χ => (le_div_iff₀ hpos).1 (hk χ)
      have h2 := (le_div_iff₀ hpos).2 h1
      linarith
    · obtain ⟨u, hu, hμ⟩ := exists_covector c μ
      rw [energy_eq_cellCost Λ c v u μ hu hμ]
      have h1 := hmin ⟨v + u, f', by
        rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu, add_zero], rfl⟩
      rw [hr, div_mul_eq_mul_div, mul_div_assoc, div_eq_inv_mul] at h1
      exact le_of_mul_le_mul_left h1 hp
  · intro a ha
    have hu : l - v ∈ S.Vᗮ := by
      rw [← hl]
      exact S.V.sub_starProjection_mem_orthogonal l
    let μ : (Fin c.e → ℤ) →+ ℝ := AddMonoidHom.mk' (fun a => ⟪l - v, toE (comb c.U a)⟫)
      fun a a' => by rw [comb_add, Columns.toE_add, inner_add_right]
    have hup := h.upper (incr v) μ f
    rw [energy_eq_cellCost Λ c v (l - v) μ hu fun _ => rfl, add_sub_cancel] at hup
    filter_upwards [hup.eventually_lt_const ha] with k hk
    refine lt_of_le_of_lt ?_ hk
    gcongr
    exact ciInf_le (bdd k) _

/-- **Theorem A.** -/
theorem theoremA : TheoremA S Λ := by
  obtain ⟨C, hC⟩ := exists_isEffective S Λ
  exact ⟨C, hC, tendsto_widthForm S Λ hC⟩

/-- Every family has a subsequence on which Theorem A applies. -/
theorem subsequenceExists (F : FiberFamily D) : SubsequenceExists F := by
  classical
  obtain ⟨φ, hφ, H, Y, h1, h2, h3⟩ := exists_subseq_labels F
  refine ⟨φ, hφ, ⟨⟨H, fun i hi => ?_, fun i hi => ?_, Y, 0, fun k => ?_⟩⟩⟩
  · obtain ⟨B, hB⟩ := h1 i hi
    exact ⟨B, fun k => sup'_le _ _ fun z _ => hB k z⟩
  · refine tendsto_atTop.2 fun B => (h2 i hi B).mono fun k ⟨z, hz⟩ => hz.trans ?_
    exact le_sup' (fun z : (F.subseq φ hφ).State k => z.1 i) (mem_univ z)
  · rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
    refine (h3 k).trans ?_
    simp

end ReflectedFiber.Cell
