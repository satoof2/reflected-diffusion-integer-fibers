module

public import ReflectedFiber.Cell.Labels
public import ReflectedFiber.Compact
import Mathlib.Algebra.Order.Chebyshev

/-!
# Averages over the edges of the fibers

The section "The two energy inequalities" of `paper/forms.tex` uses sums over the edges
`z → z + g` of a fiber, with weights that depend on the edge type `(g, a)`, where `a` is the label
of `z`.

* `edgeAvg`: the sum over the edges divided by the number `M` of states.
* `energy_eq_edgeAvg`: the accelerated energy is `p` times the average of `(L (f w - f z))²`.
* `xi`: the position of a state in `V`. Along an edge it moves by `L⁻¹` times the projection of `g`.
* `eventually_count`: counting with weights and a continuous function of the position. The error is
  uniform over all weights with a given average absolute value.
* `eventually_complete`: over a compact subset of the interior no edge type is missing.
-/

@[expose] public section

open Filter Finset MeasureTheory Topology
open ReflectedFiber.Columns ReflectedFiber.Cell
open scoped RealInnerProductSpace

namespace ReflectedFiber.Energy

variable {m n : ℕ} {D : MoveData m n}

/-! ### Edges -/

section Edges

variable (F : FiberFamily D) (k : ℕ)

open Classical in
/-- The edges `(g, z, w)` with `w = z + g`, one for each unoriented edge of the graph. -/
noncomputable def edges : Finset ((Fin n → ℤ) × F.State k × F.State k) :=
  (D.moves ×ˢ univ).filter fun e => e.2.2.1 = e.2.1.1 + e.1

variable {F k} in
theorem mem_edges {e : (Fin n → ℤ) × F.State k × F.State k} :
    e ∈ edges F k ↔ e.1 ∈ D.moves ∧ e.2.2.1 = e.2.1.1 + e.1 := by
  simp [edges]

/-- The sum over the edges divided by the number of states. -/
noncomputable def edgeAvg (Φ : (Fin n → ℤ) × F.State k × F.State k → ℝ) : ℝ :=
  (F.card k : ℝ)⁻¹ * ∑ e ∈ edges F k, Φ e

variable {F k}

theorem edgeAvg_congr {Φ Ψ : (Fin n → ℤ) × F.State k × F.State k → ℝ}
    (h : ∀ e ∈ edges F k, Φ e = Ψ e) : edgeAvg F k Φ = edgeAvg F k Ψ := by
  rw [edgeAvg, sum_congr rfl h, edgeAvg]

theorem edgeAvg_mono {Φ Ψ : (Fin n → ℤ) × F.State k × F.State k → ℝ}
    (h : ∀ e ∈ edges F k, Φ e ≤ Ψ e) : edgeAvg F k Φ ≤ edgeAvg F k Ψ :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (Compact.inv_card_pos F).le

theorem edgeAvg_nonneg {Φ : (Fin n → ℤ) × F.State k × F.State k → ℝ}
    (h : ∀ e ∈ edges F k, 0 ≤ Φ e) : 0 ≤ edgeAvg F k Φ :=
  mul_nonneg (Compact.inv_card_pos F).le (sum_nonneg h)

theorem edgeAvg_add (Φ Ψ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    edgeAvg F k (fun e => Φ e + Ψ e) = edgeAvg F k Φ + edgeAvg F k Ψ := by
  simp only [edgeAvg, sum_add_distrib, mul_add]

theorem edgeAvg_sub (Φ Ψ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    edgeAvg F k (fun e => Φ e - Ψ e) = edgeAvg F k Φ - edgeAvg F k Ψ := by
  simp only [edgeAvg, sum_sub_distrib, mul_sub]

theorem edgeAvg_mul_left (r : ℝ) (Φ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    edgeAvg F k (fun e => r * Φ e) = r * edgeAvg F k Φ := by
  simp only [edgeAvg, ← mul_sum]; ring

theorem edgeAvg_sum {ι : Type*} (s : Finset ι)
    (Φ : ι → (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    edgeAvg F k (fun e => ∑ i ∈ s, Φ i e) = ∑ i ∈ s, edgeAvg F k (Φ i) := by
  simp only [edgeAvg, mul_sum]
  exact sum_comm

theorem abs_edgeAvg_le (Φ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    |edgeAvg F k Φ| ≤ edgeAvg F k fun e => |Φ e| := by
  rw [edgeAvg, abs_mul, abs_of_pos (Compact.inv_card_pos F)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Compact.inv_card_pos F).le

/-- Cauchy–Schwarz. -/
theorem edgeAvg_mul_sq_le (Φ Ψ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    edgeAvg F k (fun e => Φ e * Ψ e) ^ 2 ≤
      edgeAvg F k (fun e => Φ e ^ 2) * edgeAvg F k fun e => Ψ e ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (edges F k) Φ Ψ
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (F.card k : ℝ)⁻¹)
  simp only [edgeAvg]
  linarith

open Classical in
theorem sum_edges (Φ : (Fin n → ℤ) × F.State k × F.State k → ℝ) :
    ∑ e ∈ edges F k, Φ e =
      ∑ z : F.State k, ∑ w : F.State k, if w.1 - z.1 ∈ D.moves then Φ (w.1 - z.1, z, w) else 0 := by
  rw [edges, sum_filter, sum_product, sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  have h (g : Fin n → ℤ) : (if w.1 = z.1 + g then Φ (g, z, w) else 0) =
      if w.1 - z.1 = g then Φ (w.1 - z.1, z, w) else 0 := by
    by_cases hg : w.1 - z.1 = g
    · subst hg; simp
    · rw [ite_eq_right hg, ite_eq_right fun e => hg (by rw [e, add_sub_cancel_left])]
  simp only [h, sum_ite_eq]

/-- **The energy as an average over the edges.** -/
theorem energy_eq_edgeAvg (f : F.State k → ℝ) : F.energy k f =
    D.prob * edgeAvg F k fun e => (F.scale k * (f e.2.2 - f e.2.1)) ^ 2 := by
  classical
  have h1 (z w : F.State k) : F.P k z w * (f z - f w) ^ 2 =
      D.prob * ((if w.1 - z.1 ∈ D.moves then (f w - f z) ^ 2 else 0) +
        if z.1 - w.1 ∈ D.moves then (f z - f w) ^ 2 else 0) := by
    by_cases h : z = w
    · subst h; simp
    · have hP := D.P_apply_of_ne h
      rw [MoveData.fiberGraph_adj] at hP
      change D.P (F.rhs k) z w * _ = _
      rw [hP]
      have := D.not_sub_mem_and_sub_mem z.1 w.1
      by_cases h1 : w.1 - z.1 ∈ D.moves <;> by_cases h2 : z.1 - w.1 ∈ D.moves <;>
        first | exact (this ⟨h1, h2⟩).elim | (simp only [h1, h2, or_false, false_or, or_self, ite_true, ite_false]; ring)
  have h2 : ∑ z : F.State k, ∑ w : F.State k, F.P k z w * (f z - f w) ^ 2 =
      2 * (D.prob * ∑ e ∈ edges F k, (f e.2.2 - f e.2.1) ^ 2) := by
    simp only [h1, ← mul_sum, sum_add_distrib]
    rw [sum_edges, sum_comm (f := fun z w : F.State k =>
      if z.1 - w.1 ∈ D.moves then (f z - f w) ^ 2 else 0)]
    ring
  rw [Compact.energy_eq, h2, edgeAvg]
  simp only [mul_pow, ← mul_sum]
  ring

/-- Every state is the initial point of at most `s` edges. -/
theorem edgeAvg_start_le {ψ : F.State k → ℝ} (hψ : ∀ z, 0 ≤ ψ z) :
    edgeAvg F k (fun e => ψ e.2.1) ≤ D.s * ((F.card k : ℝ)⁻¹ * ∑ z, ψ z) := by
  classical
  have h : ∑ e ∈ edges F k, ψ e.2.1 ≤ D.s * ∑ z, ψ z := by
    have e : ∑ e ∈ edges F k, ψ e.2.1 = ∑ p ∈ (edges F k).image
        (fun e : (Fin n → ℤ) × F.State k × F.State k => (e.1, e.2.1)), ψ p.2 := by
      rw [sum_image]
      rintro ⟨g, z, w⟩ he ⟨g', z', w'⟩ he' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : w = w' := Subtype.ext ((mem_edges.1 he).2.trans (mem_edges.1 he').2.symm)
      rw [this]
    rw [e]
    refine (sum_le_sum_of_subset_of_nonneg (t := D.moves ×ˢ univ) ?_ fun _ _ _ => hψ _).trans_eq ?_
    · intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨(mem_edges.1 he).1, mem_univ _⟩
    · rw [sum_product]
      change ∑ _g ∈ D.moves, ∑ z, ψ z = _
      rw [sum_const, nsmul_eq_mul]; rfl
  have := mul_le_mul_of_nonneg_left h (Compact.inv_card_pos F (k := k)).le
  rw [edgeAvg]
  linarith

/-- Every state is the final point of at most `s` edges. -/
theorem edgeAvg_end_le {ψ : F.State k → ℝ} (hψ : ∀ z, 0 ≤ ψ z) :
    edgeAvg F k (fun e => ψ e.2.2) ≤ D.s * ((F.card k : ℝ)⁻¹ * ∑ z, ψ z) := by
  classical
  have h : ∑ e ∈ edges F k, ψ e.2.2 ≤ D.s * ∑ z, ψ z := by
    have e : ∑ e ∈ edges F k, ψ e.2.2 = ∑ p ∈ (edges F k).image
        (fun e : (Fin n → ℤ) × F.State k × F.State k => (e.1, e.2.2)), ψ p.2 := by
      rw [sum_image]
      rintro ⟨g, z, w⟩ he ⟨g', z', w'⟩ he' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : z = z' := Subtype.ext
        (add_right_cancel ((mem_edges.1 he).2.symm.trans (mem_edges.1 he').2))
      rw [this]
    rw [e]
    refine (sum_le_sum_of_subset_of_nonneg (t := D.moves ×ˢ univ) ?_ fun _ _ _ => hψ _).trans_eq ?_
    · intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨(mem_edges.1 he).1, mem_univ _⟩
    · rw [sum_product]
      change ∑ _g ∈ D.moves, ∑ z, ψ z = _
      rw [sum_const, nsmul_eq_mul]; rfl
  have := mul_le_mul_of_nonneg_left h (Compact.inv_card_pos F (k := k)).le
  rw [edgeAvg]
  linarith

end Edges

/-! ### Positions -/

section Position

variable {F : FiberFamily D} (S : ScalingLimit F)

/-- The projection of the scaled state to `V`. It need not belong to `K`. -/
noncomputable def xi (k : ℕ) (z : F.State k) : S.V := S.V.orthogonalProjectionOnto (S.scaled k z)

/-- The projection of a move to `V`. -/
noncomputable def dir (g : Fin n → ℤ) : S.V := S.V.orthogonalProjectionOnto (toE g)

theorem inner_dir (v : S.V) (g : Fin n → ℤ) : ⟪(v : E n), toE g⟫ = ⟪v, dir S g⟫ :=
  (S.V.inner_orthogonalProjectionOnto_eq_of_mem_left v (toE g)).symm

theorem xi_step {k : ℕ} {z w : F.State k} {g : Fin n → ℤ} (h : w.1 = z.1 + g) :
    xi S k w = xi S k z + (F.scale k : ℝ)⁻¹ • dir S g := by
  rw [xi, xi, dir, ← map_smul, ← map_add, ScalingLimit.scaled, ScalingLimit.scaled, h, toE_add]
  congr 1
  module

theorem eventually_dist_xi_pos {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z : F.State k, dist (xi S k z) (S.pos k z) < ε := by
  filter_upwards [S.eventually_dist_scaled_X_lt hε] with k hk z
  refine lt_of_le_of_lt ?_ (hk z)
  have h : S.pos k z = S.V.orthogonalProjectionOnto (S.X k z) :=
    (S.V.orthogonalProjectionOnto_mem_subspace_eq_self (S.pos k z)).symm
  rw [h, xi, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _

/-- A continuous function takes nearly the same values at the states and at points close to them. -/
theorem exists_delta {φ : S.V → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, ∀ z : F.State k, ∀ x, dist x (S.pos k z) < δ → |φ x - φ (S.pos k z)| < ε := by
  have h := S.isCompact_body.uniformContinuousAt_of_continuousAt φ (fun x _ => hφ.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨δ, hδ, fun k z x hx => ?_⟩
  have h1 := h (a := S.pos k z) (b := x) (by rwa [dist_comm]) (S.pos_mem_body k z)
  have h2 : dist (φ (S.pos k z)) (φ x) < ε := h1
  rwa [dist_comm, Real.dist_eq] at h2

theorem eventually_abs_sub_pos {φ : S.V → ℝ} (hφ : Continuous φ) {p : ∀ k, F.State k → S.V}
    (hp : ∀ δ > 0, ∀ᶠ k in atTop, ∀ z : F.State k, dist (p k z) (S.pos k z) < δ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ z : F.State k, |φ (p k z) - φ (S.pos k z)| < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_delta S hφ hε
  filter_upwards [hp δ hδ] with k hk z using h k z _ (hk z)

end Position

/-! ### Counting -/

section Counting

variable {F : FiberFamily D} {S : ScalingLimit F} (c : Chart S)

/-- The longitudinal displacement of a move in the coordinates of the chart. -/
noncomputable def shift (g : Fin n → ℤ) : Fin c.d → ℤ := by
  classical exact if h : g ∈ D.moves then (exists_move_eq c h).choose else 0

theorem move_eq {g : Fin n → ℤ} (hg : g ∈ D.moves) :
    g = comb c.B (shift c g) + comb c.U (sigma c g) := by
  classical
  rw [shift, dite_eq_left hg]
  exact (exists_move_eq c hg).choose_spec

/-- The sum over the edge types `(g, a)` divided by the number of labels. -/
noncomputable def labelAvg (k : ℕ) (t : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ) : ℝ :=
  (#(c.labels k) : ℝ)⁻¹ *
    ∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k, t g a

theorem inv_card_labels_pos (k : ℕ) : 0 < (#(c.labels k) : ℝ)⁻¹ :=
  inv_pos.2 (Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k)))

theorem labelAvg_mono {k : ℕ} {t t' : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ}
    (h : ∀ g ∈ D.moves, ∀ a, t g a ≤ t' g a) : labelAvg c k t ≤ labelAvg c k t' :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun g hg => sum_le_sum fun a _ => h g hg a)
    (inv_card_labels_pos c k).le

theorem labelAvg_add (k : ℕ) (t t' : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ) :
    labelAvg c k (fun g a => t g a + t' g a) = labelAvg c k t + labelAvg c k t' := by
  simp only [labelAvg, sum_add_distrib, mul_add]

/-- A sum over the edges, sorted by edge type. -/
theorem sum_edges_label (k : ℕ) (t : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ)
    (f : (Fin c.d → ℤ) → ℝ) :
    ∑ e ∈ edges F k, t e.1 (c.lab k e.2.1) * f (c.col k e.2.1) =
      ∑ g ∈ D.moves, ∑ a ∈ c.labels k with a + sigma c g ∈ c.labels k,
        t g a * ∑ j ∈ c.edgeCols k a (shift c g) (a + sigma c g), f j := by
  classical
  simp only [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (i := fun e _ => ⟨⟨e.1, c.lab k e.2.1⟩, c.col k e.2.1⟩)
    (j := fun p hp => (p.1.1,
      ⟨_, c.mem_cols.1 (mem_filter.1 (mem_sigma.1 hp).2).1⟩,
      ⟨_, c.mem_cols.1 (mem_filter.1 (mem_sigma.1 hp).2).2⟩)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨g, z, w⟩ he
    obtain ⟨hg, hw⟩ := mem_edges.1 he
    have hl := lab_add c (z := z) (w := w) hg (by rw [hw, add_sub_cancel_left])
    have hp : c.point k (c.col k z + shift c g) (c.lab k z + sigma c g) = w.1 := by
      rw [← c.point_add, c.point_col_lab, ← move_eq c hg]; exact hw.symm
    refine mem_sigma.2 ⟨mem_sigma.2 ⟨hg, mem_filter.2 ⟨lab_mem c k z, hl ▸ lab_mem c k w⟩⟩,
      mem_filter.2 ⟨c.mem_cols.2 ?_, c.mem_cols.2 ?_⟩⟩
    · rw [c.point_col_lab]; exact z.2
    · rw [hp]; exact w.2
  · rintro ⟨⟨g, a⟩, j⟩ hp
    have hg := (mem_sigma.1 (mem_sigma.1 hp).1).1
    refine mem_edges.2 ⟨hg, ?_⟩
    change c.point k (j + shift c g) (a + sigma c g) = c.point k j a + g
    rw [← c.point_add, ← move_eq c hg]
  · rintro ⟨g, z, w⟩ he
    obtain ⟨hg, hw⟩ := mem_edges.1 he
    have hp : c.point k (c.col k z + shift c g) (c.lab k z + sigma c g) = w.1 := by
      rw [← c.point_add, c.point_col_lab, ← move_eq c hg]; exact hw.symm
    exact Prod.ext rfl (Prod.ext (Subtype.ext (c.point_col_lab k z)) (Subtype.ext hp))
  · rintro ⟨⟨g, a⟩, j⟩ hp
    have h := c.col_lab_of_point (k := k)
      (z := ⟨_, c.mem_cols.1 (mem_filter.1 (mem_sigma.1 hp).2).1⟩) rfl
    dsimp only
    rw [h.1, h.2]
  · rintro ⟨g, z, w⟩ _
    rfl

theorem tendsto_ratio : Tendsto (fun k => (#(c.labels k) : ℝ) * (F.scale k : ℝ) ^ c.d / F.card k)
    atTop (𝓝 (volume.real c.body)⁻¹) :=
  (c.tendsto_card.inv₀ c.volume_body_pos.ne').congr fun k => by rw [inv_div]; rfl

/-- Counting in the coordinates of the chart, uniformly over all weights. -/
theorem eventually_count_grid {f : (Fin c.d → ℝ) → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ,
      |edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) * f (grid (F.scale k) (c.col k e.2.1))) -
        labelAvg c k t * ((volume.real c.body)⁻¹ * ∫ x in c.body, f x)| ≤
          ε * labelAvg c k fun g a => |t g a| := by
  classical
  set I := ∫ x in c.body, f x
  set v := volume.real c.body
  have hv : 0 < v⁻¹ := inv_pos.2 c.volume_body_pos
  have hδ : 0 < ε / 2 / (v⁻¹ + 1) := by positivity
  have hδ' : 0 < min 1 (ε / 2 / (|I| + 1)) := by positivity
  filter_upwards [c.eventually_edge_count hf (D.moves.image (shift c)) hδ,
    (tendsto_ratio c).eventually (Metric.ball_mem_nhds _ hδ')] with k hk hρ t
  set ρ := (#(c.labels k) : ℝ) * (F.scale k : ℝ) ^ c.d / F.card k with hρd
  rw [Real.dist_eq, lt_min_iff] at hρ
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have hh : (0 : ℝ) < #(c.labels k) := Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k))
  have hL : (0 : ℝ) < (F.scale k : ℝ) ^ c.d := pow_pos (F.scale_cast_pos k) _
  let N (g : Fin n → ℤ) (a : Fin c.e → ℤ) : ℝ :=
    ∑ j ∈ c.edgeCols k a (shift c g) (a + sigma c g), f (grid (F.scale k) j)
  have hρ0 : |ρ| ≤ v⁻¹ + 1 := by
    have := abs_sub_abs_le_abs_sub ρ v⁻¹
    rw [abs_of_pos hv] at this
    linarith [hρ.1]
  have key (g) (hg : g ∈ D.moves) (a) (ha : a ∈ c.labels k ∧ a + sigma c g ∈ c.labels k) :
      |ρ * (N g a / (F.scale k : ℝ) ^ c.d) - v⁻¹ * I| ≤ ε := by
    have h1 := (hk a ha.1 _ ha.2 _ (mem_image_of_mem _ hg)).le
    have e : ρ * (N g a / (F.scale k : ℝ) ^ c.d) - v⁻¹ * I =
        ρ * (N g a / (F.scale k : ℝ) ^ c.d - I) + (ρ - v⁻¹) * I := by ring
    have h2 : |ρ| * |N g a / (F.scale k : ℝ) ^ c.d - I| ≤ ε / 2 := by
      refine (mul_le_mul hρ0 h1 (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ _ (by positivity)
    have h3 : |ρ - v⁻¹| * |I| ≤ ε / 2 := by
      refine (mul_le_mul hρ.2.le (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
        (by positivity)).trans_eq ?_
      field_simp
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith
  have e1 : edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) * f (grid (F.scale k) (c.col k e.2.1))) =
      labelAvg c k fun g a => t g a * (ρ * (N g a / (F.scale k : ℝ) ^ c.d)) := by
    rw [edgeAvg, sum_edges_label c k t fun j => f (grid (F.scale k) j), labelAvg, mul_sum, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [N, hρd]
    field_simp
  have e2 : labelAvg c k t * (v⁻¹ * I) = labelAvg c k fun g a => t g a * (v⁻¹ * I) := by
    simp only [labelAvg, ← sum_mul]; ring
  rw [e1, e2, labelAvg, labelAvg, labelAvg, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_pos (inv_card_labels_pos c k), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_card_labels_pos c k).le
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (key g hg a (mem_filter.1 ha)) (abs_nonneg _)

/-- Average weights of the edges are bounded by the average weights of the edge types. -/
theorem eventually_edgeAvg_le : ∀ᶠ k in atTop, ∀ t : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ,
    (∀ g a, 0 ≤ t g a) →
      edgeAvg F k (fun e => t e.1 (c.lab k e.2.1)) ≤ 2 * labelAvg c k t := by
  filter_upwards [eventually_count_grid c (continuous_const (y := (1 : ℝ))) one_pos] with k hk t ht
  have h := (abs_le.1 (hk t)).2
  have h1 : (volume.real c.body)⁻¹ * ∫ _ in c.body, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ c.volume_body_pos.ne']
  simp only [h1, mul_one, one_mul, abs_of_nonneg (ht _ _)] at h
  linarith

theorem integral_vol_eq (φ : S.V → ℝ) : ∫ x, φ x ∂Body.vol S.body =
    (volume.real c.body)⁻¹ * ∫ x in c.body, φ (c.equivV x) := c.integral_cond_eq φ

/-- **Counting with weights.** The average over the edges of a weight of the edge type times a
continuous function of the position. The error is uniform over all weights. -/
theorem eventually_count {φ : S.V → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ,
      |edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) * φ (xi S k e.2.1)) -
        labelAvg c k t * ∫ x, φ x ∂Body.vol S.body| ≤ ε * labelAvg c k fun g a => |t g a| := by
  have h4 : 0 < ε / 8 := by positivity
  filter_upwards [eventually_count_grid c (hφ.comp c.equivV.continuous) (half_pos hε),
    eventually_edgeAvg_le c,
    eventually_abs_sub_pos S hφ (fun δ hδ => eventually_dist_xi_pos S hδ) h4,
    eventually_abs_sub_pos S hφ (p := fun k z => c.equivV (grid (F.scale k) (c.col k z)))
      (fun δ hδ => c.eventually_dist_equivV_X hδ) h4] with k h1 h2 h3 h5 t
  have h6 := h1 t
  rw [integral_vol_eq c]
  have h7 : |edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) * φ (xi S k e.2.1)) -
      edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) *
        φ (c.equivV (grid (F.scale k) (c.col k e.2.1))))| ≤
      ε / 2 * labelAvg c k fun g a => |t g a| := by
    rw [← edgeAvg_sub]
    refine (abs_edgeAvg_le _).trans ?_
    have h8 : edgeAvg F k (fun e => |t e.1 (c.lab k e.2.1) * φ (xi S k e.2.1) -
        t e.1 (c.lab k e.2.1) * φ (c.equivV (grid (F.scale k) (c.col k e.2.1)))|) ≤
        edgeAvg F k fun e => ε / 4 * |t e.1 (c.lab k e.2.1)| := by
      refine edgeAvg_mono fun e _ => ?_
      rw [← mul_sub, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h9 := h3 e.2.1
      have h10 := h5 e.2.1
      have h11 := abs_sub_le (φ (xi S k e.2.1)) (φ (S.pos k e.2.1))
        (φ (c.equivV (grid (F.scale k) (c.col k e.2.1))))
      rw [abs_sub_comm (φ (S.pos k e.2.1))] at h11
      linarith
    rw [edgeAvg_mul_left] at h8
    have h9 := h2 (fun g a => |t g a|) fun _ _ => abs_nonneg _
    nlinarith
  have h8 := abs_sub_le (edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) * φ (xi S k e.2.1)))
    (edgeAvg F k (fun e => t e.1 (c.lab k e.2.1) *
        φ (c.equivV (grid (F.scale k) (c.col k e.2.1)))))
    (labelAvg c k t * ((volume.real c.body)⁻¹ * ∫ x in c.body, φ (c.equivV x)))
  simp only [Function.comp_apply] at h6
  linarith

/-- The same statement as a limit, for weights with bounded average absolute value. -/
theorem tendsto_edgeAvg {φ : S.V → ℝ} (hφ : Continuous φ)
    {t : ℕ → (Fin n → ℤ) → (Fin c.e → ℤ) → ℝ} {B τ : ℝ}
    (hB : ∀ᶠ k in atTop, labelAvg c k (fun g a => |t k g a|) ≤ B)
    (ht : Tendsto (fun k => labelAvg c k (t k)) atTop (𝓝 τ)) :
    Tendsto (fun k => edgeAvg F k (fun e => t k e.1 (c.lab k e.2.1) * φ (xi S k e.2.1))) atTop
      (𝓝 (τ * ∫ x, φ x ∂Body.vol S.body)) := by
  have h := ht.mul_const (∫ x, φ x ∂Body.vol S.body)
  refine h.congr_dist ?_
  rw [Metric.tendsto_atTop']
  suffices ∀ ε > 0, ∀ᶠ k in atTop, |labelAvg c k (t k) * ∫ x, φ x ∂Body.vol S.body -
      edgeAvg F k (fun e => t k e.1 (c.lab k e.2.1) * φ (xi S k e.2.1))| < ε by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (this ε hε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
    exact hN k hk.le
  intro ε hε
  have hB' : 0 < |B| + 1 := by positivity
  filter_upwards [eventually_count c hφ (div_pos hε hB'), hB] with k h1 h2
  rw [abs_sub_comm]
  refine (h1 (t k)).trans_lt ?_
  have h3 : ε / (|B| + 1) * labelAvg c k (fun g a => |t k g a|) ≤ ε / (|B| + 1) * |B| :=
    mul_le_mul_of_nonneg_left (h2.trans (le_abs_self B)) (by positivity)
  refine h3.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hB']
  nlinarith

/-- Averages over the states of a function of the label. -/
theorem eventually_state_avg_le : ∀ᶠ k in atTop, ∀ t : (Fin c.e → ℤ) → ℝ, (∀ a, 0 ≤ t a) →
    (F.card k : ℝ)⁻¹ * ∑ z : F.State k, t (c.lab k z) ≤
      2 * ((#(c.labels k) : ℝ)⁻¹ * ∑ a ∈ c.labels k, t a) := by
  classical
  have hv := c.volume_body_pos
  have hr : Tendsto (fun k => (#(c.labels k) : ℝ) * (F.scale k : ℝ) ^ c.d / F.card k *
      (volume.real c.body + volume.real c.body / 4)) atTop (𝓝 (5 / 4)) := by
    convert (tendsto_ratio c).mul_const (volume.real c.body + volume.real c.body / 4) using 2
    field_simp
    norm_num
  filter_upwards [c.eventually_edge_count (continuous_const (y := (1 : ℝ))) {0}
    (show 0 < volume.real c.body / 4 by positivity),
    hr.eventually_lt_const (show (5 / 4 : ℝ) < 2 by norm_num)] with k hk hρ t ht
  have hM : (0 : ℝ) < F.card k := Nat.cast_pos.2 (F.card_pos k)
  have hh : (0 : ℝ) < #(c.labels k) := Nat.cast_pos.2 (card_pos.2 (c.labels_nonempty k))
  have hL : (0 : ℝ) < (F.scale k : ℝ) ^ c.d := pow_pos (F.scale_cast_pos k) _
  have hN (a) (ha : a ∈ c.labels k) : (#(c.cols k a) : ℝ) ≤
      (volume.real c.body + volume.real c.body / 4) * (F.scale k : ℝ) ^ c.d := by
    have h := (abs_lt.1 (hk a ha a ha 0 (mem_singleton_self _))).2.le
    rw [c.edgeCols_self, sum_const, nsmul_eq_mul, mul_one, setIntegral_const, smul_eq_mul,
      mul_one, sub_le_iff_le_add', div_le_iff₀ hL] at h
    exact h
  have e : ∑ z : F.State k, t (c.lab k z) = ∑ a ∈ c.labels k, t a * #(c.cols k a) := by
    rw [← sum_fiberwise_of_maps_to (g := c.lab k) (t := c.labels k) fun z _ => lab_mem c k z]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2], sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Chart.cols, card_image_of_injOn]
    · congr 1; ext z; simp
    · intro z hz w hw h
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq] at hz hw
      apply Subtype.ext
      rw [← c.point_col_lab k z, ← c.point_col_lab k w, hz, hw, h]
  rw [e, ← mul_assoc, mul_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  calc (F.card k : ℝ)⁻¹ * (t a * #(c.cols k a))
      ≤ (F.card k : ℝ)⁻¹ * (t a *
          ((volume.real c.body + volume.real c.body / 4) * (F.scale k : ℝ) ^ c.d)) := by
        gcongr
        · exact ht a
        · exact hN a ha
    _ = (#(c.labels k) : ℝ) * (F.scale k : ℝ) ^ c.d / F.card k *
          (volume.real c.body + volume.real c.body / 4) * ((#(c.labels k) : ℝ)⁻¹ * t a) := by
        field_simp
    _ ≤ 2 * ((#(c.labels k) : ℝ)⁻¹ * t a) :=
        mul_le_mul_of_nonneg_right hρ.le (mul_nonneg (inv_card_labels_pos c k).le (ht a))
    _ = 2 * (#(c.labels k) : ℝ)⁻¹ * t a := by ring

/-- **Complete columns.** Over a compact subset of the interior a neighbor exists as soon as its
label occurs. -/
theorem eventually_complete {T : Set S.V} (hT : IsCompact T) (hTK : T ⊆ interior S.body) :
    ∀ᶠ k in atTop, ∀ z : F.State k, xi S k z ∈ T → ∀ g ∈ D.moves,
      (c.lab k z + sigma c g ∈ c.labels k → z.1 + g ∈ D.fiber (F.rhs k)) ∧
        (c.lab k z - sigma c g ∈ c.labels k → z.1 - g ∈ D.fiber (F.rhs k)) := by
  classical
  obtain ⟨δ, hδ, hδK⟩ := hT.exists_cthickening_subset_open isOpen_interior hTK
  have hT' : IsCompact (c.equivV ⁻¹' Metric.cthickening δ T) :=
    c.equivV.toHomeomorph.isCompact_preimage.2 hT.cthickening
  have hTD : c.equivV ⁻¹' Metric.cthickening δ T ⊆ interior c.body := by
    rw [c.interior_body]
    exact Set.preimage_mono hδK
  filter_upwards [c.eventually_complete_shift hT' hTD
      (D.moves.image (shift c) ∪ D.moves.image fun g => -shift c g),
    eventually_dist_xi_pos S (half_pos hδ), c.eventually_dist_equivV_X (half_pos hδ)]
    with k hk h1 h2 z hz g hg
  have hx : grid (F.scale k) (c.col k z) ∈ c.equivV ⁻¹' Metric.cthickening δ T := by
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ hz ?_
    have h3 : dist (c.equivV (grid (F.scale k) (c.col k z))) (S.pos k z) < δ / 2 := h2 z
    have h4 := h1 z
    rw [dist_comm] at h4
    linarith [dist_triangle (c.equivV (grid (F.scale k) (c.col k z))) (S.pos k z) (xi S k z)]
  constructor
  · intro h
    have h3 := hk _ hx _ (mem_union_left _ (mem_image_of_mem _ hg)) _ h
    rwa [← c.point_add, c.point_col_lab, ← move_eq c hg] at h3
  · intro h
    have h3 := hk _ hx _ (mem_union_right _ (mem_image_of_mem _ hg)) _ h
    have h4 := c.point_add k (c.col k z + -shift c g) (shift c g) (c.lab k z - sigma c g)
      (sigma c g)
    rw [neg_add_cancel_right, sub_add_cancel, c.point_col_lab, ← move_eq c hg] at h4
    rwa [← h4, add_sub_cancel_right]

end Counting

end ReflectedFiber.Energy
