import ReflectedFiber.Applications.UniformOrder
import FiberMix.Conformal
import Mathlib.Algebra.Order.Group.PiLex

/-!
# A finite move list connecting every fiber, and the estimates for its walk

`universalMoves A` consists of the Graver moves of `A`, one from each sign pair. It depends on `A`
only. Connectivity is `FiberMix.universalReach`.

`intrinsic_poincare` is the Poincaré inequality of `ReflectedFiber.Geometry` on the whole fiber.
-/

noncomputable section

namespace ReflectedFiber.WidthObstructions

open Finset
open ReflectedFiber.Geometry (supAbs average edgeSum graphBall)

variable {m n : ℕ}

open scoped Classical in
/-- The Graver moves with positive first nonzero entry. -/
def universalMoves (A : Matrix (Fin m) (Fin n) ℤ) (h : ∃ w, w ≠ 0 ∧ A.mulVec w = 0) :
    MoveData m n where
  A := A
  moves := (FiberMix.graver A).filter fun g => 0 < toLex g
  moves_nonempty := by
    obtain ⟨w, h0, hw⟩ := h
    obtain ⟨g, hg, -⟩ := FiberMix.exists_graver_conformal h0 hw
    have hne : toLex g ≠ 0 := fun e => (FiberMix.graver_kernel hg).1 (toLex.injective e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨-g, mem_filter.2 ⟨FiberMix.neg_mem_graver hg, by rw [toLex_neg]; exact neg_pos.2 hlt⟩⟩
    · exact ⟨g, mem_filter.2 ⟨hg, hlt⟩⟩
  ne_zero g hg := (FiberMix.graver_kernel (mem_filter.1 hg).1).1
  mulVec_eq_zero g hg := (FiberMix.graver_kernel (mem_filter.1 hg).1).2
  neg_notMem g hg hn := by
    have h2 := (mem_filter.1 hn).2
    rw [toLex_neg] at h2
    exact lt_asymm (mem_filter.1 hg).2 (neg_pos.1 h2)

open scoped Classical in
/-- The list connects the fiber of every right hand side. -/
theorem universalMoves_preconnected (A : Matrix (Fin m) (Fin n) ℤ)
    (h : ∃ w, w ≠ 0 ∧ A.mulVec w = 0) (b : Fin m → ℤ) :
    ((universalMoves A h).fiberGraph b).Preconnected := fun x y => by
  refine (FiberMix.universalReach A b x y).mono fun u v huv => ?_
  have hg : v.1 - u.1 ∈ FiberMix.graver A := huv.2
  have hne : toLex (v.1 - u.1) ≠ 0 := fun e => (FiberMix.graver_kernel hg).1 (toLex.injective e)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine Or.inr (mem_filter.2 ⟨?_, ?_⟩)
    · rw [← neg_sub]
      exact FiberMix.neg_mem_graver hg
    · rw [← neg_sub, toLex_neg]
      exact neg_pos.2 hlt
  · exact Or.inl (mem_filter.2 ⟨hg, hlt⟩)

/-- The Poincaré inequality for a connected fiber, with a constant depending on the matrix and the
moves only. -/
theorem intrinsic_poincare (D : MoveData m n) : ∃ C : ℝ, 0 < C ∧ ∀ (S : SingleFiber D)
    (f : S.State → ℝ),
    ∑ x, (f x - average univ f) ^ 2 ≤ C * (S.width : ℝ) ^ 2 * edgeSum univ f := by
  obtain ⟨C, hC, hP⟩ := Geometry.local_poincare_edgeSum D
  obtain ⟨H, hH, hd⟩ := Geometry.exists_dist_le D
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  refine ⟨C * H ^ 2, by positivity, fun S f => ?_⟩
  rcases Nat.eq_zero_or_pos S.width with h0 | h0
  · have := S.width_eq_zero_iff.1 h0
    have hav (x : S.State) : f x - average univ f = 0 := by
      have hu : (univ : Finset S.State) = {x} := by
        ext y; simp [Subsingleton.elim y x]
      simp [average, hu]
    simp [hav, h0]
  · have hw : (0 : ℝ) < S.width := by exact_mod_cast h0
    let o : S.State := Classical.arbitrary _
    have hball {r : ℝ} (hr : (H : ℝ) * S.width ≤ r) : graphBall o r = univ := by
      ext y
      simp only [graphBall, mem_filter, mem_univ, true_and, iff_true]
      refine le_trans ?_ hr
      have h1 := (hd _ S.preconnected o y).trans
        (Nat.mul_le_mul_left H (SingleFiber.supAbs_le_width o y))
      exact_mod_cast h1
    have h := hP S.rhs S.preconnected o (H * S.width) (by positivity) f
    rw [hball le_rfl, hball (by nlinarith [mul_pos hH' hw])] at h
    calc _ ≤ _ := h
      _ = _ := by ring

end ReflectedFiber.WidthObstructions
