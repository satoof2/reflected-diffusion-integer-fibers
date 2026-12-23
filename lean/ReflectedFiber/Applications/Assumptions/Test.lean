import ReflectedFiber.Applications.Assumptions

/-!
# Tests for `ReflectedFiber.Applications.Assumptions`

* The transitivity hypothesis of `gap_le_equal` holds for boxes with equal sides, in particular for
  the square of `skew_lower` and for the cube.
* Small instances of the explicit formulas.

Types and axioms of the public statements are printed by `Check.lean`.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions.Test

open FiberMix (State Weights gap)
open FiberMix.Grids

variable {q : ℕ} (hq : 0 < q) (a : ℕ) (ha : 2 ≤ a)

/-- The box with equal sides. -/
abbrev box : FiberMix.Slice (gridA q) (gridMoves q hq) := gridSlice q hq (fun _ => a) fun _ => ha

/-- The states are permuted by exchanging two pairs of variables. -/
def swapStates (k l : Fin q) : Equiv.Perm (State (gridA q) (box hq a ha).b) :=
  Function.Involutive.toPerm
    (fun x => ⟨fun p => x.1 (Equiv.swap k l p.1, p.2), fun p => x.2.1 _, by
      have h := x.2.2
      funext i
      have h1 := congrFun h (Equiv.swap k l i)
      rw [gridA_mulVec] at h1 ⊢
      exact h1⟩)
    fun x => Subtype.ext (funext fun p => by simp)

def moveEquiv : Fin q ≃ ↥(gridMoves q hq).val :=
  Equiv.ofBijective (fun k => ⟨gridMove q k, mem_image_of_mem _ (mem_univ k)⟩) <| by
    refine ⟨fun k l h => ?_, fun g => ?_⟩
    · have := congrFun (congrArg Subtype.val h) (k, false)
      by_contra hne
      simp [gridMove, hne] at this
    · obtain ⟨k, -, hk⟩ := mem_image.1 g.2
      exact ⟨k, Subtype.ext hk⟩

def swapMoves (k l : Fin q) : Equiv.Perm ↥(gridMoves q hq).val :=
  (moveEquiv hq).permCongr (Equiv.swap k l)

theorem swap_mem (k l : Fin q) :
    (swapStates hq a ha k l, swapMoves hq k l) ∈ symmetries (box hq a ha) := by
  intro g x y
  obtain ⟨r, rfl⟩ := (moveEquiv hq).surjective g
  have e : (swapMoves hq k l) (moveEquiv hq r) = moveEquiv hq (Equiv.swap k l r) := by
    simp [swapMoves, Equiv.permCongr_apply]
  have key (u v : State (gridA q) (box hq a ha).b) :
      (swapStates hq a ha k l u).1 - (swapStates hq a ha k l v).1 = gridMove q (Equiv.swap k l r) ↔
        u.1 - v.1 = gridMove q r := by
    have h (p : Fin q × Bool) : gridMove q (Equiv.swap k l r) (Equiv.swap k l p.1, p.2) =
        gridMove q r p := by simp [gridMove]
    constructor <;> intro h1 <;> funext p
    · have h2 := congrFun h1 (Equiv.swap k l p.1, p.2)
      rw [h] at h2
      rw [← h2]
      change _ = u.1 (Equiv.swap k l (Equiv.swap k l p.1), p.2) -
        v.1 (Equiv.swap k l (Equiv.swap k l p.1), p.2)
      rw [Equiv.swap_apply_self]
      rfl
    · have h2 := congrFun h1 (Equiv.swap k l p.1, p.2)
      rw [← h] at h2
      simp only [Equiv.swap_apply_self] at h2
      exact h2
  change (_ = (swapMoves hq k l (moveEquiv hq r)).1 ∨ _ = (swapMoves hq k l (moveEquiv hq r)).1) ↔ _
  rw [e]
  exact or_congr (key y x) (key x y)

/-- Equal weights are optimal on every box with equal sides. -/
example (W : Weights (gridMoves q hq)) :
    gap ((box hq a ha).P_w W) ≤ gap (box hq a ha).P := by
  refine gap_le_equal (fun g g' => ?_) W
  obtain ⟨k, rfl⟩ := (moveEquiv hq).surjective g
  obtain ⟨l, rfl⟩ := (moveEquiv hq).surjective g'
  refine ⟨_, swap_mem hq a ha k l, ?_⟩
  simp [swapMoves, Equiv.permCongr_apply]

/-- Two states with one long move: the ordinary walk on two points. -/
example (t : ℕ) : (longFiber 1).worstTV (longFiber 1).P t = 1 / 2 * (1 / 2) ^ t := by
  rw [worstTV_long]
  norm_num

/-- Width four: the distance is `4 / 5 * (11 / 16) ^ t`. -/
example (t : ℕ) : (longFiber 4).worstTV (longFiber 4).P t = 4 / 5 * (11 / 16) ^ t := by
  rw [worstTV_long]
  norm_num

/-- On `0, 1, 2` the feasible-neighbor walk keeps the distance `1 / 6` from the uniform law. -/
example (t : ℕ) :
    (1 / 6 : ℝ) ≤ (Test.segFiber 2).worstTV (lazyNeighbor (Test.segFiber 2)) t := by
  have h := neighbor_bias (S := Test.segFiber 2) (Test.segFiber_one_lt_card.2 two_pos) t
  rw [degreeLaw_seg_dist le_rfl] at h
  norm_num at h ⊢
  exact h

/-- On two points the graph is regular and no correction is needed. -/
example (x y : (Test.segFiber 1).State) : deg _ x = deg _ y := by
  have key (z : Seg 1) : deg (Test.segFiber 1) z = 1 := by
    have h := pos_le z
    rw [deg_seg]
    interval_cases pos z <;> norm_num
  exact (key x).trans (key y).symm

/-- For `n = 0` both bounds of `geo_order` are zero. -/
example : mixTo (Test.segFiber 0) geoLaw (geo 0) (1 / 4) = 0 := by
  have := (geo_order 0).2
  omega

end ReflectedFiber.Assumptions.Test
