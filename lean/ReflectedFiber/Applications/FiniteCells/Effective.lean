module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Applications.FiniteCells.Graph
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimality conditions for the minimum in Theorem A

* `isLeast_cellValues_iff`: an admissible pair `(λ, f)` attains the minimum in Theorem A if and
  only if its current is conserved at every label and the total displacement `∑ q_e g` lies in `V`.
  These are the two conservation laws of `paper/cells.tex`. No connectedness is used.
* `isLeast_cellValues_empty`: the empty projection. There is one label and every move is a loop.
* `cellEdges`, `cost_cellEdges`: for a fixed covector the sum in Theorem A is the objective of the
  anchored equations on the labels `Y`.
* `labelGraph_preconnected`, `isUnit_reduced_cellEdges`: for the families of Chapter 4 the label
  graph is connected, so the anchored matrix is always invertible.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace ReflectedFiber.FiniteCells

variable {m n : ℕ} (D : MoveData m n) (H : Finset (Fin n)) (Y : Finset (H → ℤ))

/-- The corrected increment of the edge `(y, g)`. -/
noncomputable def incr (l : E n) (f : (H → ℤ) → ℝ) (g : Fin n → ℤ) (y : H → ℤ) : ℝ :=
  ⟪l, toE g⟫ + f (y + restr H g) - f y

/-- A move with zero projection is a loop. The potential cancels, but the increment remains. -/
theorem incr_loop (l : E n) (f : (H → ℤ) → ℝ) {g : Fin n → ℤ} (hg : restr H g = 0) (y : H → ℤ) :
    incr H l f g y = ⟪l, toE g⟫ := by rw [incr, hg, add_zero, add_sub_cancel_right]

/-- The pairing of two corrected increments over all edges. -/
noncomputable def cross (l : E n) (f : (H → ℤ) → ℝ) (u : E n) (φ : (H → ℤ) → ℝ) : ℝ :=
  ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, incr H l f g y * incr H u φ g y

/-- The pairing of the current with a gradient on `Y`. -/
noncomputable def gradPair (l : E n) (f φ : (H → ℤ) → ℝ) : ℝ :=
  ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, incr H l f g y * (φ (y + restr H g) - φ y)

/-- The total displacement `∑ q_e g` of the current. -/
noncomputable def drift (l : E n) (f : (H → ℤ) → ℝ) : E n :=
  ∑ g ∈ D.moves, ∑ y ∈ Y with y + restr H g ∈ Y, incr H l f g y • toE g

theorem cellCost_eq_cross (l : E n) (f : (H → ℤ) → ℝ) :
    D.cellCost H Y l f = cross D H Y l f l f :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sq _

theorem cross_eq (l : E n) (f : (H → ℤ) → ℝ) (u : E n) (φ : (H → ℤ) → ℝ) :
    cross D H Y l f u φ = ⟪u, drift D H Y l f⟫ + gradPair D H Y l f φ := by
  simp only [cross, drift, gradPair, inner_sum, real_inner_smul_right, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => sum_congr rfl fun y _ => by
    rw [incr, incr]; ring

theorem cellCost_add (l : E n) (f : (H → ℤ) → ℝ) (u : E n) (φ : (H → ℤ) → ℝ) (t : ℝ) :
    D.cellCost H Y (l + t • u) (f + t • φ) =
      D.cellCost H Y l f + 2 * t * cross D H Y l f u φ + t ^ 2 * D.cellCost H Y u φ := by
  simp only [MoveData.cellCost, cross, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => sum_congr rfl fun y _ => ?_
  simp only [inner_add_left, real_inner_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, incr]
  ring

theorem cellCost_nonneg' (l : E n) (f : (H → ℤ) → ℝ) : 0 ≤ D.cellCost H Y l f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable {D H Y}

/-- **Optimality in Theorem A.** The first law is conservation at every label, tested against
arbitrary functions. The second is the condition that allows the covector to be changed in the
directions orthogonal to `V`. -/
theorem isLeast_cellValues_iff (hY : Y.Nonempty) (V : Submodule ℝ (E n)) {l : E n}
    {f : (H → ℤ) → ℝ} :
    IsLeast (D.cellValues V H Y (V.orthogonalProjectionOnto l))
        (D.prob / #Y * D.cellCost H Y l f) ↔
      (∀ φ, gradPair D H Y l f φ = 0) ∧ drift D H Y l f ∈ V := by
  have hp : 0 < D.prob / #Y := div_pos D.prob_pos (Nat.cast_pos.2 (card_pos.2 hY))
  constructor
  · intro h
    have key (u : E n) (hu : u ∈ Vᗮ) (φ : (H → ℤ) → ℝ) : cross D H Y l f u φ = 0 := by
      have h1 (t : ℝ) :
          0 ≤ 2 * t * cross D H Y l f u φ + t ^ 2 * D.cellCost H Y u φ := by
        have h2 := h.2 ⟨l + t • u, f + t • φ, by
          rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hu,
            smul_zero, add_zero], rfl⟩
        have h3 := le_of_mul_le_mul_left h2 hp
        rw [cellCost_add] at h3
        linarith
      set c := cross D H Y l f u φ
      have hq := cellCost_nonneg' D H Y u φ
      set q := D.cellCost H Y u φ
      have hq1 : 0 < q + 1 := by linarith
      have h2 := h1 (-c / (q + 1))
      have h3 : 2 * (-c / (q + 1)) * c + (-c / (q + 1)) ^ 2 * q =
          -(c ^ 2 * ((q + 2) / (q + 1) ^ 2)) := by
        field_simp
        ring
      rw [h3] at h2
      have h4 : 0 < (q + 2) / (q + 1) ^ 2 := by positivity
      by_contra hc
      have := mul_pos (pow_pos (abs_pos.2 hc) 2) h4
      rw [sq_abs] at this
      linarith
    constructor
    · intro φ
      have := key 0 (zero_mem _) φ
      rwa [cross_eq, inner_zero_left, zero_add] at this
    · rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal]
      intro u hu
      have := key u hu 0
      rw [cross_eq] at this
      simpa [gradPair] using this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨l, f, rfl, rfl⟩, ?_⟩
    rintro _ ⟨l', f', hl, rfl⟩
    have hu : l' - l ∈ Vᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, hl, sub_self]
    have h3 := cellCost_add D H Y l f (l' - l) (f' - f) 1
    rw [one_smul, one_smul, add_sub_cancel, add_sub_cancel, cross_eq, h1,
      real_inner_comm, (Submodule.mem_orthogonal _ _).1 hu _ h2] at h3
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    linarith [cellCost_nonneg' D H Y (l' - l) (f' - f)]

/-- The empty projection: every move is a loop. If the moves lie in `V`, no correction is possible
and the form is `p ∑ ⟪v, g⟫²`. -/
theorem isLeast_cellValues_empty {Y : Finset ((∅ : Finset (Fin n)) → ℤ)} (hY : Y.Nonempty)
    {V : Submodule ℝ (E n)} (hV : ∀ g ∈ D.moves, toE g ∈ V) (v : V) :
    IsLeast (D.cellValues V ∅ Y v) (D.prob * ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ ^ 2) := by
  have h0 (g : Fin n → ℤ) : restr (∅ : Finset (Fin n)) g = 0 := Subsingleton.elim _ _
  obtain ⟨y₀, hy₀⟩ := hY
  have hY1 : Y = {y₀} := eq_singleton_iff_unique_mem.2 ⟨hy₀, fun _ _ => Subsingleton.elim _ _⟩
  subst hY1
  have h1 : D.prob / #({y₀} : Finset ((∅ : Finset (Fin n)) → ℤ)) * D.cellCost ∅ {y₀} (v : E n) 0 =
      D.prob * ∑ g ∈ D.moves, ⟪(v : E n), toE g⟫ ^ 2 := by
    simp only [MoveData.cellCost, h0, add_zero, Pi.zero_apply, sub_zero, card_singleton,
      Nat.cast_one, div_one, filter_true_of_mem fun y hy => hy, sum_singleton]
  have h2 := (isLeast_cellValues_iff (D := D) (singleton_nonempty y₀) V (l := v) (f := 0)).2
    ⟨fun φ => by simp [gradPair, h0], sum_mem fun g hg => sum_mem fun y _ => V.smul_mem _ (hV g hg)⟩
  rwa [h1, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h2

/-! ### The label graph of Theorem A -/

variable (D H Y) in
/-- The pairs of a move and a label at which it stays in `Y`. -/
def cellPairs : Finset ((Fin n → ℤ) × Y) :=
  (D.moves ×ˢ (univ : Finset Y)).filter fun e => e.2.1 + restr H e.1 ∈ Y

theorem add_mem_of_mem_cellPairs {e : (Fin n → ℤ) × Y} (h : e ∈ cellPairs D H Y) :
    e.2.1 + restr H e.1 ∈ Y := (mem_filter.1 h).2

variable (D H Y) in
/-- The oriented edges `(y, y + g_H, ⟪λ, g⟫)`, one for each move and each label at which it stays
in `Y`. Loops and parallel edges are kept. -/
noncomputable def cellEdges (l : E n) : List (Y × Y × ℝ) :=
  (cellPairs D H Y).attach.toList.map
    fun e => (e.1.2, ⟨_, add_mem_of_mem_cellPairs e.2⟩, ⟪l, toE e.1.1⟫)

theorem mem_cellEdges {l : E n} {y y' : Y} {d : ℝ} :
    (y, y', d) ∈ cellEdges D H Y l ↔ ∃ g ∈ D.moves, y.1 + restr H g = y' ∧ ⟪l, toE g⟫ = d := by
  simp only [cellEdges, List.mem_map, mem_toList, mem_attach, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨g, z⟩, h⟩, rfl, rfl, rfl⟩
    exact ⟨g, (mem_product.1 (mem_filter.1 h).1).1, rfl, rfl⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨⟨(g, y), mem_filter.2 ⟨mem_product.2 ⟨hg, mem_univ _⟩, h1 ▸ y'.2⟩⟩, rfl,
      Subtype.ext h1, h2⟩

/-- For a fixed covector the sum in Theorem A is the objective of the anchored equations. -/
theorem cost_cellEdges (l : E n) (f : (H → ℤ) → ℝ) :
    cost (cellEdges D H Y l) (fun y => f y) = D.cellCost H Y l f := by
  rw [cost, cellEdges, List.map_map, sum_map_toList]
  refine (sum_attach (cellPairs D H Y) fun e =>
    (⟪l, toE e.1⟫ + f (e.2.1 + restr H e.1) - f e.2.1) ^ 2).trans ?_
  rw [cellPairs, sum_filter, sum_product, MoveData.cellCost]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_filter, ← sum_coe_sort Y]

theorem range_cost_cellEdges (l : E n) :
    Set.range (cost (cellEdges D H Y l)) = Set.range (D.cellCost H Y l) := by
  ext c
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun y => if h : y ∈ Y then f ⟨y, h⟩ else 0, ?_⟩
    rw [← cost_cellEdges]
    congr 1
    funext y
    simp
  · rintro ⟨f, rfl⟩
    exact ⟨_, cost_cellEdges l f⟩

/-- Projecting a walk in a fiber onto the bounded coordinates: the label graph is connected. -/
theorem labelGraph_preconnected {F : FiberFamily D} (Λ : BoundedLabels F) (l : E n) :
    (labelGraph (cellEdges D Λ.H Λ.Y l)).Preconnected := by
  classical
  have hmem (z : F.State 0) : restr Λ.H z.1 - Λ.shift 0 ∈ Λ.Y := by
    have h : restr Λ.H z.1 ∈ Λ.Y.image (· + Λ.shift 0) := by
      rw [← Λ.image_eq 0]; exact mem_image_of_mem _ (mem_univ z)
    obtain ⟨y, hy, h⟩ := mem_image.1 h
    rw [← h]
    simpa using hy
  let π (z : F.State 0) : Λ.Y := ⟨_, hmem z⟩
  have hsurj (y : Λ.Y) : ∃ z, π z = y := by
    have h : y.1 + Λ.shift 0 ∈ univ.image fun z : F.State 0 => restr Λ.H z.1 := by
      rw [Λ.image_eq 0]; exact mem_image_of_mem _ y.2
    obtain ⟨z, -, h⟩ := mem_image.1 h
    exact ⟨z, Subtype.ext (by simp only [π, h, add_sub_cancel_right])⟩
  have hstep (z w : F.State 0) (h : w.1 - z.1 ∈ D.moves) :
      (labelGraph (cellEdges D Λ.H Λ.Y l)).Reachable (π z) (π w) := by
    by_cases hne : π z = π w
    · rw [hne]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨_,
        mem_cellEdges.2 ⟨_, h, ?_, rfl⟩⟩⟩)
      funext i
      simp only [π, restr, Pi.add_apply, Pi.sub_apply]
      ring
  intro y y'
  obtain ⟨z, rfl⟩ := hsurj y
  obtain ⟨w, rfl⟩ := hsurj y'
  obtain ⟨p⟩ := F.preconnected 0 z w
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (h.elim (hstep _ _) fun h => (hstep _ _ h).symm).trans ih

/-- For the families of Chapter 4 the anchored matrix is invertible, whatever the covector. -/
theorem isUnit_reduced_cellEdges {F : FiberFamily D} (Λ : BoundedLabels F) (l : E n) (r : Λ.Y) :
    IsUnit (reduced (cellEdges D Λ.H Λ.Y l) r) :=
  (isUnit_reduced_iff r).2 (labelGraph_preconnected Λ l)

end ReflectedFiber.FiniteCells
