module

public import ReflectedFiber.Contracts
public import ReflectedFiber.Walk

/-!
# The rejection kernel and the half-lazy kernel

The section "The transition rule" of Chapter 7 (`paper/scale.tex`). `K` makes one of the `2 s` signed
proposals at each step and stays put on rejection. `P = (I + K) / 2` is the kernel `MoveData.P` of
`Contracts`. A signed proposal has probability `1 / (2 s)` for `K` and `p = 1 / (4 s)` for `P`.

The statements concern an arbitrary right hand side. Finiteness is only used for sums over states,
and connectivity is not used.
-/

@[expose] public section

open Finset Matrix

namespace ReflectedFiber

variable {m n : ℕ}

/-! ### The rejection kernel -/

namespace MoveData

variable (D : MoveData m n) {b : Fin m → ℤ}

/-- The rejection kernel `K`: one of the `2 s` signed moves is proposed, each with probability
`1 / (2 s)`, and an infeasible proposal leaves the state unchanged. -/
noncomputable def K (b : Fin m → ℤ) : Matrix (D.fiber b) (D.fiber b) ℝ := fun z w =>
  ∑ g ∈ Walk.signedMoves D, 1 / (2 * (D.s : ℝ)) * if D.step z g = w then 1 else 0

/-- The `2 s` signed proposals of `K` have total probability one. -/
theorem sum_proposal_K : ∑ _g ∈ Walk.signedMoves D, 1 / (2 * (D.s : ℝ)) = 1 := by
  have := Walk.s_cast_pos D
  rw [sum_const, Walk.card_signedMoves, nsmul_eq_mul]
  push_cast
  field_simp

/-- The proposals of `P` have probability `p = 1 / (4 s)`, one half of those of `K`. -/
theorem prob_eq_half : D.prob = 1 / 2 * (1 / (2 * (D.s : ℝ))) := by
  have := Walk.s_cast_pos D
  rw [prob]
  field_simp
  norm_num

/-- `P = (I + K) / 2`. -/
theorem P_eq_half (b : Fin m → ℤ) : D.P b = (1 / 2 : ℝ) • (1 + D.K b) := by
  classical
  have hd : Disjoint D.moves (D.moves.image fun g => -g) := by
    refine Finset.disjoint_left.2 fun g hg hg' => ?_
    obtain ⟨g', h, rfl⟩ := Finset.mem_image.1 hg'
    exact D.neg_notMem _ h hg
  ext z w
  have hK : D.K b z w = ∑ g ∈ D.moves, 1 / (2 * (D.s : ℝ)) *
      ((if D.step z g = w then 1 else 0) + if D.step z (-g) = w then 1 else 0) := by
    rw [K, Walk.signedMoves, sum_union hd, sum_image fun _ _ _ _ h => neg_injective h,
      ← sum_add_distrib]
    exact sum_congr rfl fun g _ => (mul_add _ _ _).symm
  rw [Matrix.smul_apply, Matrix.add_apply, hK, Matrix.one_apply, P, prob_eq_half, smul_eq_mul,
    mul_add, mul_sum]
  congr 1
  · split_ifs <;> norm_num
  · exact sum_congr rfl fun g _ => mul_assoc _ _ _

theorem P_apply_eq_half (z w : D.fiber b) :
    D.P b z w = 1 / 2 * ((if z = w then 1 else 0) + D.K b z w) := by
  have h := congrFun (congrFun (D.P_eq_half b) z) w
  rwa [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul] at h

/-- `K = 2 P - I`. -/
theorem K_eq (b : Fin m → ℤ) : D.K b = (2 : ℝ) • D.P b - 1 := by
  rw [P_eq_half, smul_smul]
  norm_num

theorem K_apply_eq (z w : D.fiber b) :
    D.K b z w = 2 * D.P b z w - if z = w then 1 else 0 := by
  rw [P_apply_eq_half]
  ring

/-- `I - P = (I - K) / 2`: the added holding halves the generator. -/
theorem one_sub_P (b : Fin m → ℤ) : 1 - D.P b = (1 / 2 : ℝ) • (1 - D.K b) := by
  ext z w
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, K_apply_eq,
    smul_eq_mul]
  ring

variable {D}

theorem K_nonneg (z w : D.fiber b) : 0 ≤ D.K b z w := by
  unfold K
  positivity

theorem K_comm (z w : D.fiber b) : D.K b z w = D.K b w z := by
  simp only [K_apply_eq, D.P_comm z w, eq_comm]

theorem sum_K [Fintype (D.fiber b)] (z : D.fiber b) : ∑ w, D.K b z w = 1 := by
  simp only [K_apply_eq, sum_sub_distrib, ← mul_sum, D.sum_P, sum_ite_eq, mem_univ, ite_true]
  norm_num

open Classical in
/-- Off the diagonal `K` is `1 / (2 s)` on an edge and `0` otherwise. -/
theorem K_apply_of_ne {z w : D.fiber b} (h : z ≠ w) :
    D.K b z w = if (D.fiberGraph b).Adj z w then 1 / (2 * (D.s : ℝ)) else 0 := by
  rw [K_apply_eq, D.P_apply_of_ne h, prob_eq_half, ite_eq_right h]
  split_ifs <;> ring

/-- A proposal is rejected exactly if it leaves the fiber. A feasible one always moves. -/
theorem step_eq_self_iff {z : D.fiber b} {g : Fin n → ℤ} (hg : g ∈ Walk.signedMoves D) :
    D.step z g = z ↔ z.1 + g ∉ D.fiber b := by
  unfold step
  split_ifs with h
  · simp [Subtype.ext_iff, h, Walk.ne_zero_of_mem_signedMoves hg]
  · simp [h]

open Classical in
/-- The number of rejected signed proposals at `z`. -/
noncomputable def rejected (z : D.fiber b) : ℕ := #{g ∈ Walk.signedMoves D | D.step z g = z}

/-- Every signed proposal is either accepted or rejected. -/
theorem degree_add_rejected (z : D.fiber b) : Walk.degree z + rejected z = 2 * D.s := by
  classical
  rw [← Walk.card_signedMoves, ← card_filter_add_card_filter_not (fun g => z.1 + g ∈ D.fiber b),
    Walk.degree, rejected, filter_congr fun g hg => step_eq_self_iff hg]

/-- `K` holds only by rejection. -/
theorem K_self (z : D.fiber b) : D.K b z z = rejected z / (2 * (D.s : ℝ)) := by
  classical
  rw [K, ← mul_sum, sum_boole, rejected]
  ring

/-- `P` holds with probability `1 / 2` and by rejection. -/
theorem P_self (z : D.fiber b) : D.P b z z = 1 / 2 + rejected z * D.prob := by
  rw [P_apply_eq_half, ite_eq_left rfl, K_self, prob_eq_half]
  ring

/-- The display defining `P` in Chapter 7. -/
theorem P_self_eq_degree (z : D.fiber b) :
    D.P b z z = 1 - Walk.degree z / (4 * (D.s : ℝ)) := by
  have hs := Walk.s_cast_pos D
  have h : (Walk.degree z : ℝ) + rejected z = 2 * D.s := by exact_mod_cast degree_add_rejected z
  rw [P_self, eq_sub_of_add_eq' h, prob]
  field_simp
  ring

/-- The display defining `P` in Chapter 7, off the diagonal. -/
theorem P_of_adj {z w : D.fiber b} (h : (D.fiberGraph b).Adj z w) :
    D.P b z w = 1 / (4 * (D.s : ℝ)) := by
  rw [D.P_apply_of_ne h.ne, ite_eq_left h, prob]

theorem P_of_not_adj {z w : D.fiber b} (hne : z ≠ w) (h : ¬ (D.fiberGraph b).Adj z w) :
    D.P b z w = 0 := by
  rw [D.P_apply_of_ne hne, ite_eq_right h]

end MoveData

end ReflectedFiber
