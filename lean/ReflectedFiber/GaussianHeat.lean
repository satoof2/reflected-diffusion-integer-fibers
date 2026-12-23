import ReflectedFiber.Reuse.FiberHeat
import ReflectedFiber.Gaussian

/-!
# The two-sided Gaussian bounds

This file supplies the hypothesis `GaussianBounds D` of `ReflectedFiber.Gaussian`. The bound is
`FiberMix.heatBound` (commit `570a7f57`), which is stated for fibers with at least two points and
for the walk of that project. Here the graph and the transition matrix are identified with those of
`Core` and `Contracts`, and the one-point fibers are added.

FiberMix files are not modules, so this file and its importers cannot use the `module` header.
-/

open Filter Topology
open ReflectedFiber.Contract (ball GaussianBounds)

namespace ReflectedFiber.Gaussian

variable {m n : ℕ} {D : MoveData m n}

/-- The move list in the format of FiberMix. -/
def fmMoves (D : MoveData m n) : FiberMix.Moves D.A :=
  ⟨D.moves, D.moves_nonempty, fun g hg =>
    ⟨D.ne_zero g hg, D.mulVec_eq_zero g hg, D.neg_notMem g hg⟩⟩

theorem fm_adj_iff {b : Fin m → ℤ} (x y : D.fiber b) :
    (FiberMix.graph D.A (fmMoves D) b).Adj x y ↔ (D.fiberGraph b).Adj x y := by
  refine (FiberMix.graph_adj (fmMoves D) x y).trans ?_
  change y.1 - x.1 ∈ FiberMix.signed (fmMoves D) ↔ _
  rw [FiberMix.mem_signed, neg_sub]
  rfl

theorem fm_graph_eq (b : Fin m → ℤ) : FiberMix.graph D.A (fmMoves D) b = D.fiberGraph b :=
  SimpleGraph.ext (funext fun x => funext fun y => propext (fm_adj_iff x y))

/-- A fiber with at least two points as a `Slice`. -/
def fmSlice (F : FiberFamily D) (k : ℕ) (h : Nontrivial (F.State k)) :
    FiberMix.Slice D.A (fmMoves D) where
  b := F.rhs k
  good := ⟨F.finite k, h, (fm_graph_eq (D := D) (F.rhs k)).symm ▸ F.connected k⟩

/-- The two walks have the same transition matrix. -/
theorem fm_P_eq (b : Fin m → ℤ) [Finite (FiberMix.State D.A b)] :
    (FiberMix.P (fmMoves D) b).mat = D.P b := by
  classical
  let _ : Fintype (D.fiber b) := FiberMix.stateFintype
  refine Eq.trans ?_ (P_eq_transition (D := D) (b := b)).symm
  refine Walk.eq_transition (fun x y hxy => ?_) fun x => (FiberMix.P (fmMoves D) b).row_sum x
  split_ifs with ha
  · exact FiberMix.P_of_adj ((FiberMix.graph_adj (fmMoves D) x y).1 ((fm_adj_iff x y).2 ha))
  · have ha' : ¬ FiberMix.Adj (fmMoves D) x y := fun h' =>
      ha ((fm_adj_iff x y).1 ((FiberMix.graph_adj (fmMoves D) x y).2 h'))
    have h1 := FiberMix.P_w_apply (FiberMix.equalWeights (fmMoves D)) x y
    rw [FiberMix.K_w_of_not_adj _ hxy ha'] at h1
    refine h1.trans ?_
    split_ifs with h0
    · exact (hxy h0).elim
    · norm_num

private theorem weaken {c C V d t : ℝ} (hc : 0 ≤ c) (hC : 0 < C) (hV : 0 ≤ d ^ 2 / t)
    (h : c * Real.exp (-C * d ^ 2 / t) ≤ V ∧ V ≤ C * Real.exp (-c * d ^ 2 / t)) :
    min c 1 * Real.exp (-max C 1 * d ^ 2 / t) ≤ V ∧
      V ≤ max C 1 * Real.exp (-min c 1 * d ^ 2 / t) := by
  have e (a : ℝ) : -a * d ^ 2 / t = -(a * (d ^ 2 / t)) := by ring
  rw [e, e] at h ⊢
  have h1 : Real.exp (-(max C 1 * (d ^ 2 / t))) ≤ Real.exp (-(C * (d ^ 2 / t))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hV))
  have h2 : Real.exp (-(c * (d ^ 2 / t))) ≤ Real.exp (-(min c 1 * (d ^ 2 / t))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hV))
  exact ⟨(mul_le_mul (min_le_left _ _) h1 (Real.exp_nonneg _) hc).trans h.1,
    h.2.trans (mul_le_mul (le_max_left _ _) h2 (Real.exp_nonneg _)
      (hC.le.trans (le_max_left _ _)))⟩

/-- `co:heat`: the two-sided Gaussian bounds, for every fiber of every family with the given matrix
and moves. The constants depend on `D` only. -/
theorem gaussianBounds (D : MoveData m n) : GaussianBounds D := by
  obtain ⟨c, C, hc, hC, h⟩ := FiberMix.heatBound D.A (fmMoves D)
  refine ⟨min c 1, max C 1, lt_min hc one_pos, lt_max_of_lt_left hC, fun F k x y t ht => ?_⟩
  rcases subsingleton_or_nontrivial (F.State k) with hs | hn
  · -- A one-point fiber: the walk does not move.
    obtain rfl : x = y := Subsingleton.elim x y
    have h1 : (F.P k ^ t) x x = 1 := by
      have := sum_P_pow (F := F) t x
      rwa [Fintype.sum_subsingleton _ x] at this
    have h2 : (ball D x √t).card = 1 := by
      refine le_antisymm (Finset.card_le_one_of_subsingleton _) ?_
      exact_mod_cast one_le_card_ball x (Real.sqrt_nonneg t)
    rw [h1, h2, SimpleGraph.dist_self]
    simp
  · refine weaken hc.le hC (by positivity) ?_
    have : Finite (FiberMix.State D.A (F.rhs k)) := F.finite k
    have h1 := h (fmSlice F k hn) x y t
    have hd : (fmSlice F k hn).d x y = (F.graph k).dist x y :=
      congrArg (fun G : SimpleGraph (F.State k) => G.dist x y) (fm_graph_eq (F.rhs k))
    have hV : (fmSlice F k hn).V x √t = (ball D x √t).card := by
      refine congrArg Finset.card (Finset.ext fun z => ?_)
      have e : (FiberMix.graph D.A (fmMoves D) (F.rhs k)).dist x z = (F.graph k).dist x z :=
        congrArg (fun G : SimpleGraph (F.State k) => G.dist x z) (fm_graph_eq (F.rhs k))
      exact (FiberMix.mem_Q (fmMoves D) x z √t).trans
        ((iff_of_eq (congrArg (fun r : ℕ => (r : ℝ) ≤ √t) e)).trans (mem_ball (F := F)).symm)
    have hP : ((fmSlice F k hn).P ^ t) x y = (F.P k ^ t) x y := by
      have e := fm_P_eq (D := D) (F.rhs k)
      exact congrFun (congrFun
        (congrArg (fun Q : Matrix (F.State k) (F.State k) ℝ => Q ^ t) e) x) y
    rw [hd, hV, hP] at h1
    exact h1 ht

/-! ### The results of `ReflectedFiber.Gaussian` without hypothesis -/

theorem momentBounds_holds (D : MoveData m n) : Contract.MomentBounds D :=
  momentBounds (gaussianBounds D)

theorem nearbyStarts_holds (F : FiberFamily D) : Contract.NearbyStarts (F := F) :=
  nearbyStarts (gaussianBounds D)

theorem densityBounds_holds {F : FiberFamily D} (S : ScalingLimit F) :
    Contract.DensityBounds (F := F) := densityBounds S (gaussianBounds D)

end ReflectedFiber.Gaussian
