module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Geometry
import Mathlib.Tactic.Linarith

/-!
# The statements of Geometry in `Contracts`

`ReflectedFiber.Geometry` depends on `Core` only. This file derives the two propositions of the
namespace `Contract` that describe the geometry of a fiber.
-/

public section

namespace ReflectedFiber.Geometry

variable {m n : ℕ}

theorem localReplacement (D : MoveData m n) : Contract.LocalReplacement D := by
  intro J
  obtain ⟨T, -, h⟩ := local_replacement D J
  refine ⟨T + moveBound D * T, fun b x y hxy hr => ?_⟩
  rw [norm_eq_supAbs, Nat.cast_le] at hxy
  obtain ⟨w, hw, hs⟩ := h b x y hxy hr
  refine ⟨w, hw.trans (Nat.le_add_right _ _), fun u hu => ?_⟩
  rw [norm_eq_supAbs, Nat.cast_le]
  exact (hs u hu).trans (Nat.le_add_left _ _)

/-- The energy inside a set of states is a multiple of `edgeSum`. -/
theorem sum_P_mul_sq (D : MoveData m n) {b : Fin m → ℤ} [Fintype (D.fiber b)]
    (S : Finset (D.fiber b)) (f : D.fiber b → ℝ) :
    ∑ y ∈ S, ∑ w ∈ S, D.P b y w * (f y - f w) ^ 2 = D.prob * edgeSum S f := by
  classical
  have e : edgePairs S = (S ×ˢ S).filter fun e => (D.fiberGraph b).Adj e.1 e.2 := by
    ext e
    simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact and_comm
  rw [edgeSum, e, Finset.sum_filter, Finset.mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : y = w
  · simp [h]
  · rw [D.P_apply_of_ne h]
    split_ifs <;> simp

theorem uniformGeometry (D : MoveData m n) : Contract.UniformGeometry D := by
  obtain ⟨H, hH, hd⟩ := family_dist D
  obtain ⟨CV, hCV, hV⟩ := graph_doubling D
  obtain ⟨CP, hCP, hP⟩ := local_poincare_edgeSum D
  have hp := D.prob_pos
  refine ⟨H + moveBound D, CV, CP * (2 / D.prob), by positivity, by positivity, by positivity,
    fun F k => ⟨fun x y => ?_, fun x r hr => ⟨?_, fun f => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hd F k x y
    rw [norm_eq_supAbs]
    have h1' : (supAbs (x.1 - y.1) : ℝ) ≤ moveBound D * (F.graph k).dist x y := by exact_mod_cast h1
    have h2' : ((F.graph k).dist x y : ℝ) ≤ H * supAbs (x.1 - y.1) := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ H * (F.graph k).dist x y := by positivity
    have h4 : (0 : ℝ) ≤ moveBound D * supAbs (x.1 - y.1) := by positivity
    constructor <;> linarith
  · exact_mod_cast hV (F.rhs k) (F.preconnected k) x r hr
  · refine (hP (F.rhs k) (F.preconnected k) x r hr f).trans_eq ?_
    change _ = CP * (2 / D.prob) * r ^ 2 * (1 / 2 * ∑ y ∈ graphBall x (2 * r),
      ∑ w ∈ graphBall x (2 * r), D.P (F.rhs k) y w * (f y - f w) ^ 2)
    rw [sum_P_mul_sq]
    field_simp

end ReflectedFiber.Geometry
