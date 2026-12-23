import ReflectedFiber.Geometry
import ReflectedFiber.Reuse.FiberGeometry

/-!
# Packing and overlap with the powers of the doubling constant

Chapter 22 of the paper, `paper/geometry.tex`, "Packing and overlap" (`le:pack` and the display
after it). `Q(x, r)` is `Geometry.graphBall x r`. Let `CV` be any doubling constant of the fiber and
let `C` be any `r`-separated set of centers, `r > 0`. Then

* `card_point_le`: a state lies in at most `CV ^ 4` of the balls `Q(c, 2 r)`, `c ∈ C`;
* `card_edge_le`: an edge lies in at most `CV ^ 4` of the subgraphs induced on these balls;
* `sum_sq_ball_le`: `∑ c ∈ C, (∑ x ∈ Q(c, r), a x) ^ 2 ≤ CV ^ 8 * (∑ x, a x) ^ 2` for `a ≥ 0`;
* `sum_edgeSum_le`: the energies of the balls `Q(c, 2 r)` add up to at most `CV ^ 4` times the
  energy of the fiber. This is how `paper/analysis.tex` uses the edge bound.

`exists_maximal`, `covers` and `disjoint_half` describe a maximal separated family: it exists, its
balls of radius `r` cover the fiber, and the balls of radius `r / 2` are disjoint. `overlapConstants`
collects everything with one constant that depends on the move data only.

The counting argument is the one of `FiberMix.overlap`, `FiberMix.overlap_edge`,
`FiberMix.sum_ball_pair_le` and `FiberMix.sum_sq_ball_le` for finite graphs. This file identifies the
balls, supplies the doubling hypothesis from `Geometry.graph_doubling`, treats edges as edges of
induced subgraphs, and allows every maximal family instead of one constructed family.

`Geometry.exists_net` gives a covering with bounded overlap, but its constant is existential and
only one family is produced. FiberMix is not a module, so this file has no `module` header.
-/

open Finset

namespace ReflectedFiber.OverlapConstants

open Geometry

variable {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ}

/-- Distinct centers are at graph distance greater than `r`. -/
def Separated (r : ℝ) (C : Finset (D.fiber b)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → r < (D.fiberGraph b).dist c c'

variable [Fintype (D.fiber b)]

variable (D b) in
/-- `CV` is a doubling constant for the graph balls of the fiber at all positive radii. -/
def Doubling (CV : ℝ) : Prop :=
  ∀ (x : D.fiber b) (r : ℝ), 0 < r →
    ((graphBall x (2 * r)).card : ℝ) ≤ CV * (graphBall x r).card

/-- The subgraph induced on the ball `Q(c, r)`. -/
noncomputable def ballGraph (c : D.fiber b) (r : ℝ) : (D.fiberGraph b).Subgraph :=
  (⊤ : (D.fiberGraph b).Subgraph).induce (graphBall c r : Set (D.fiber b))

theorem mem_edgeSet_ballGraph {c u v : D.fiber b} {r : ℝ} :
    s(u, v) ∈ (ballGraph c r).edgeSet ↔
      u ∈ graphBall c r ∧ v ∈ graphBall c r ∧ (D.fiberGraph b).Adj u v := by
  simp [ballGraph]

theorem graphBall_eq (x : D.fiber b) (r : ℝ) :
    graphBall x r = FiberMix.ball (D.fiberGraph b) x r := by
  ext y
  simp [graphBall, FiberMix.ball]

/-! ### Maximal separated families -/

/-- A maximal family exists, since the fiber is finite. -/
theorem exists_maximal (r : ℝ) : ∃ C : Finset (D.fiber b), Maximal (Separated r) C := by
  classical
  exact (Set.toFinite {C : Finset (D.fiber b) | Separated r C}).exists_maximal
    ⟨∅, by simp [Separated]⟩

/-- The balls of radius `r` about *any* maximal family cover the fiber. -/
theorem covers {r : ℝ} (hr : 0 ≤ r) {C : Finset (D.fiber b)} (hC : Maximal (Separated r) C)
    (x : D.fiber b) : ∃ c ∈ C, x ∈ graphBall c r := by
  classical
  by_contra! hx
  have hx' (c) (hc : c ∈ C) : r < (D.fiberGraph b).dist c x :=
    not_le.1 fun h => hx c hc (mem_graphBall.2 h)
  have hsep : Separated r (insert x C) := fun c hc c' hc' hne => by
    rcases mem_insert.1 hc with rfl | h1 <;> rcases mem_insert.1 hc' with rfl | h2
    · exact (hne rfl).elim
    · rw [SimpleGraph.dist_comm]; exact hx' c' h2
    · exact hx' c h1
    · exact hC.prop c h1 c' h2 hne
  exact hx x (hC.le_of_ge hsep (subset_insert x C) (mem_insert_self x C))
    (self_mem_graphBall x hr)

/-- The balls of radius `r / 2` about separated centers are disjoint. -/
theorem disjoint_half (hb : (D.fiberGraph b).Preconnected) {r : ℝ} {C : Finset (D.fiber b)}
    (hC : Separated r C) :
    (C : Set (D.fiber b)).PairwiseDisjoint fun c => graphBall c (r / 2) := by
  intro c hc c' hc' hne
  refine disjoint_left.2 fun y hy hy' => ?_
  have hG : (D.fiberGraph b).Connected := { preconnected := hb, nonempty := ⟨c⟩ }
  have h1 := hC c hc c' hc' hne
  have h2 : ((D.fiberGraph b).dist c c' : ℝ) ≤
      (D.fiberGraph b).dist c y + (D.fiberGraph b).dist y c' := by exact_mod_cast hG.dist_triangle
  have h3 := mem_graphBall.1 hy
  have h4 := mem_graphBall.1 hy'
  rw [SimpleGraph.dist_comm] at h4
  linarith

/-! ### Overlap for a given doubling constant -/

section Bounds

variable {CV r ρ : ℝ} {C : Finset (D.fiber b)}

theorem Doubling.fiberMix (hD : Doubling D b CV) (x : D.fiber b) (t : ℝ) (ht : 0 < t) :
    ((FiberMix.ball (D.fiberGraph b) x (2 * t)).card : ℝ) ≤
      CV * (FiberMix.ball (D.fiberGraph b) x t).card := by
  simpa only [graphBall_eq] using hD x t ht

open Classical in
/-- **`le:pack`.** A state lies in at most `CV ^ 4` of the balls of radius `ρ ≤ 2 r`. -/
theorem card_point_le (hb : (D.fiberGraph b).Preconnected) (hD : Doubling D b CV) (hr : 0 < r)
    (hρ : ρ ≤ 2 * r) (hC : Separated r C) (x : D.fiber b) :
    ((C.filter fun c => x ∈ graphBall c ρ).card : ℝ) ≤ CV ^ 4 := by
  simp only [graphBall_eq]
  exact FiberMix.overlap { preconnected := hb, nonempty := ⟨x⟩ } hr hρ hD.fiberMix hC x

open Classical in
/-- An edge lies in at most `CV ^ 4` of the subgraphs induced on the balls of radius `ρ ≤ 2 r`. -/
theorem card_edge_le (hb : (D.fiberGraph b).Preconnected) (hD : Doubling D b CV) (hr : 0 < r)
    (hρ : ρ ≤ 2 * r) (hC : Separated r C) (e : Sym2 (D.fiber b)) :
    ((C.filter fun c => e ∈ (ballGraph c ρ).edgeSet).card : ℝ) ≤ CV ^ 4 := by
  induction e using Sym2.ind with
  | _ u v =>
    refine le_trans (Nat.cast_le.2 (card_le_card fun c hc => ?_))
      (card_point_le hb hD hr hρ hC u)
    rw [mem_filter, mem_edgeSet_ballGraph] at hc
    exact mem_filter.2 ⟨hc.1, hc.2.1⟩

/-- The squares of the local sums of a nonnegative weight: the overlap constant enters twice. -/
theorem sum_sq_ball_le (hb : (D.fiberGraph b).Preconnected) (hD : Doubling D b CV) (hr : 0 < r)
    (hρ : ρ ≤ 2 * r) (hC : Separated r C) {a : D.fiber b → ℝ} (ha : ∀ x, 0 ≤ a x) :
    ∑ c ∈ C, (∑ x ∈ graphBall c ρ, a x) ^ 2 ≤ CV ^ 8 * (∑ x, a x) ^ 2 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, -⟩
  · rw [sum_empty]
    have : CV ^ 8 = (CV ^ 4) ^ 2 := by ring
    rw [this]
    positivity
  simp only [graphBall_eq]
  exact FiberMix.sum_sq_ball_le { preconnected := hb, nonempty := ⟨c⟩ } hr hρ hD.fiberMix hC ha

/-- Nonnegative weights of ordered pairs inside a common ball, for example `P x y (f x - f y) ^ 2`. -/
theorem sum_pair_le (hb : (D.fiberGraph b).Preconnected) (hD : Doubling D b CV) (hr : 0 < r)
    (hρ : ρ ≤ 2 * r) (hC : Separated r C) {W : D.fiber b → D.fiber b → ℝ}
    (hW : ∀ x y, 0 ≤ W x y) :
    ∑ c ∈ C, ∑ x ∈ graphBall c ρ, ∑ y ∈ graphBall c ρ, W x y ≤ CV ^ 4 * ∑ x, ∑ y, W x y := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c, -⟩
  · rw [sum_empty]
    have : CV ^ 4 = (CV ^ 2) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => sum_nonneg fun y _ => hW x y)
  simp only [graphBall_eq]
  exact FiberMix.sum_ball_pair_le { preconnected := hb, nonempty := ⟨c⟩ } hr hρ hD.fiberMix hC hW

open Classical in
theorem edgeSum_eq (S : Finset (D.fiber b)) (f : D.fiber b → ℝ) :
    edgeSum S f = ∑ x ∈ S, ∑ y ∈ S, if (D.fiberGraph b).Adj x y then (f x - f y) ^ 2 else 0 := by
  have e : edgePairs S = (S ×ˢ S).filter fun e => (D.fiberGraph b).Adj e.1 e.2 := by
    ext e
    simp only [edgePairs, mem_filter, mem_univ, true_and, mem_product]
    exact and_comm
  rw [edgeSum, e, sum_filter, sum_product]

/-- The energies of the balls add up to at most `CV ^ 4` times the energy of the fiber. -/
theorem sum_edgeSum_le (hb : (D.fiberGraph b).Preconnected) (hD : Doubling D b CV) (hr : 0 < r)
    (hρ : ρ ≤ 2 * r) (hC : Separated r C) (f : D.fiber b → ℝ) :
    ∑ c ∈ C, edgeSum (graphBall c ρ) f ≤ CV ^ 4 * edgeSum univ f := by
  classical
  simp only [edgeSum_eq]
  exact sum_pair_le hb hD hr hρ hC fun x y => by split_ifs <;> positivity

end Bounds

/-! ### One constant for all fibers -/

open Classical in
/-- **Packing and overlap**, with a constant that depends on the move data only: the same `CV` is
the doubling constant and appears as `CV ^ 4` and `CV ^ 8`. The family `C` is any maximal
`r`-separated family. -/
theorem overlapConstants (D : MoveData m n) :
    ∃ CV : ℕ, 1 ≤ CV ∧ ∀ (b : Fin m → ℤ) [Fintype (D.fiber b)], (D.fiberGraph b).Preconnected →
      Doubling D b CV ∧ ∀ r : ℝ, 0 < r →
        (∃ C : Finset (D.fiber b), Maximal (Separated r) C) ∧
        ∀ C : Finset (D.fiber b), Maximal (Separated r) C →
          (∀ x, ∃ c ∈ C, x ∈ graphBall c r) ∧
          ((C : Set (D.fiber b)).PairwiseDisjoint fun c => graphBall c (r / 2)) ∧
          (∀ x, (C.filter fun c => x ∈ graphBall c (2 * r)).card ≤ CV ^ 4) ∧
          (∀ e, (C.filter fun c => e ∈ (ballGraph c (2 * r)).edgeSet).card ≤ CV ^ 4) ∧
          ∀ a : D.fiber b → ℝ, (∀ x, 0 ≤ a x) →
            ∑ c ∈ C, (∑ x ∈ graphBall c r, a x) ^ 2 ≤ (CV : ℝ) ^ 8 * (∑ x, a x) ^ 2 := by
  obtain ⟨CV, hCV, h⟩ := graph_doubling D
  refine ⟨CV, hCV, fun b _ hb => ?_⟩
  have hD : Doubling D b CV := fun x r hr => by exact_mod_cast h b hb x r hr
  refine ⟨hD, fun r hr => ⟨exists_maximal r, fun C hC => ⟨covers hr.le hC,
    disjoint_half hb hC.prop, fun x => ?_, fun e => ?_, fun a ha => ?_⟩⟩⟩
  · exact_mod_cast card_point_le hb hD hr le_rfl hC.prop x
  · exact_mod_cast card_edge_le hb hD hr le_rfl hC.prop e
  · exact sum_sq_ball_le hb hD hr (by linarith) hC.prop ha

end ReflectedFiber.OverlapConstants
