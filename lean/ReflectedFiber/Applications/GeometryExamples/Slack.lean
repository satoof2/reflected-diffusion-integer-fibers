import ReflectedFiber.Geometry
import Mathlib.Tactic.FinCases

/-!
# When a move needs slack

`paper/geometry.tex`, Chapter 20, "When a move needs slack": `A = (1, 1)` with the two moves
`2 (1, -1)` and `3 (1, -1)`.

* `not_reachable_one`: at total one the two states do not communicate.
* `adj_iff`, `mem_support_of_walk`: the graph at total three. Every path from `0` to `1` uses `3`.
* `preconnected_iff`: the fiber of total `N` is connected exactly for `N = 0` and `N ≥ 3`.
* `legalStarts_unit`, `minimal_legalStarts`: the set `S_h` of legal starts for `h = (1, -1)` and its
  minimal elements `(0, 3)`, `(1, 2)`, `(2, 1)`.
* `required_slack`: above the smallest feasible start `(0, 1)` exactly two extra units are needed.
* `subtract_common`: subtracting the common part `(0, 2)` of legal endpoints destroys the path.
* `dist_le_three`, `dist_eq_three`: the optimal constant of the local replacement for `h = (1, -1)`.
-/

namespace ReflectedFiber.GeometryExamples

open SimpleGraph

/-- The set `S_h` of `paper/geometry.tex`: the states `u` from which `u + h` can be reached by
listed moves inside the orthant. -/
def legalStarts {m n : ℕ} (D : MoveData m n) (h : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {u | ∃ (b : Fin m → ℤ) (x y : D.fiber b), x.1 = u ∧ y.1 = u + h ∧ (D.fiberGraph b).Reachable x y}

namespace Slack

/-- `A = (1, 1)` with the moves `2 (1, -1)` and `3 (1, -1)`. -/
def data : MoveData 1 2 where
  A := !![1, 1]
  moves := {![2, -2], ![3, -3]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- The right hand side of total `N`. -/
def rhs (N : ℕ) : Fin 1 → ℤ := fun _ => N

theorem mem_fiber' {b : Fin 1 → ℤ} {z : Fin 2 → ℤ} :
    z ∈ data.fiber b ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = b 0 := by
  simp [MoveData.mem_fiber, data, funext_iff, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two,
    and_assoc]

theorem mem_fiber {N : ℕ} {z : Fin 2 → ℤ} :
    z ∈ data.fiber (rhs N) ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = N := mem_fiber'

/-- The state with first coordinate `i`. -/
def state (N i : ℕ) (h : i ≤ N) : data.fiber (rhs N) :=
  ⟨![i, N - i], mem_fiber.2 ⟨by simp, by simpa using h, by simp⟩⟩

theorem exists_state {N : ℕ} (z : data.fiber (rhs N)) : ∃ i, ∃ h : i ≤ N, z = state N i h := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨h0, h1, h2⟩ := mem_fiber.1 hz
  refine ⟨(z 0).toNat, by omega, Subtype.ext (funext fun j => ?_)⟩
  fin_cases j <;> simp [state] <;> omega

/-- The edges join first coordinates at distance two or three. -/
theorem adj_iff {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (data.fiberGraph (rhs N)).Adj (state N i hi) (state N j hj) ↔
      j = i + 2 ∨ j = i + 3 ∨ i = j + 2 ∨ i = j + 3 := by
  simp only [MoveData.fiberGraph_adj, data, state, Finset.mem_insert, Finset.mem_singleton,
    funext_iff, Fin.forall_fin_two, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- At every total `N ≥ 3` a unit gain costs at most three steps. -/
theorem exists_walk {N i : ℕ} (hN : 3 ≤ N) (hi : i + 1 ≤ N) :
    ∃ w : (data.fiberGraph (rhs N)).Walk (state N i (by omega)) (state N (i + 1) hi),
      w.length ≤ 3 := by
  by_cases h1 : i + 3 ≤ N
  · exact ⟨.cons ((adj_iff _ h1).2 (by omega)) (.cons ((adj_iff _ _).2 (by omega)) .nil), by simp⟩
  by_cases h2 : 2 ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
    exact ⟨.cons ((adj_iff _ (show j ≤ N by omega)).2 (by omega))
      (.cons ((adj_iff _ _).2 (by omega)) .nil), by simp⟩
  · obtain rfl : i = 1 := by omega
    obtain rfl : N = 3 := by omega
    exact ⟨.cons ((adj_iff _ (show 3 ≤ 3 by omega)).2 (by omega))
      (.cons ((adj_iff _ (show 0 ≤ 3 by omega)).2 (by omega))
        (.cons ((adj_iff _ _).2 (by omega)) .nil)), by simp⟩

theorem reachable_zero {N : ℕ} (hN : 3 ≤ N) (i : ℕ) (hi : i ≤ N) :
    (data.fiberGraph (rhs N)).Reachable (state N 0 N.zero_le) (state N i hi) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact (ih (by omega)).trans (exists_walk hN hi).choose.reachable

/-- A state without neighbors communicates only with itself. -/
theorem eq_of_isolated {V : Type*} {G : SimpleGraph V} {x y : V} (h : ∀ z, ¬ G.Adj x z)
    (hr : G.Reachable x y) : x = y := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => rfl
  | cons ha _ => exact (h _ ha).elim

theorem state_ne {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (h : i ≠ j) :
    state N i hi ≠ state N j hj := fun e => h (by
  simpa [state] using congrArg (fun z => z.1 0) e)

/-- At total one the two states cannot communicate. -/
theorem not_reachable_one : ¬ (data.fiberGraph (rhs 1)).Reachable
    (state 1 0 (by omega)) (state 1 1 le_rfl) := by
  refine fun hr => state_ne _ _ (by omega) (eq_of_isolated (fun z h => ?_) hr)
  obtain ⟨j, hj, rfl⟩ := exists_state z
  rw [adj_iff] at h
  omega

/-- At total two the middle state is isolated. -/
theorem not_reachable_two : ¬ (data.fiberGraph (rhs 2)).Reachable
    (state 2 1 (by omega)) (state 2 0 (by omega)) := by
  refine fun hr => state_ne _ _ (by omega) (eq_of_isolated (fun z h => ?_) hr)
  obtain ⟨j, hj, rfl⟩ := exists_state z
  rw [adj_iff] at h
  omega

/-- The fiber is connected at total three and at every larger total, and disconnected at the totals
one and two. -/
theorem preconnected_iff (N : ℕ) :
    (data.fiberGraph (rhs N)).Preconnected ↔ N = 0 ∨ 3 ≤ N := by
  constructor
  · intro h
    by_contra hN
    obtain rfl | rfl : N = 1 ∨ N = 2 := by omega
    · exact not_reachable_one (h _ _)
    · exact not_reachable_two (h _ _)
  · rintro (rfl | hN) z w <;> obtain ⟨i, hi, rfl⟩ := exists_state z <;>
      obtain ⟨j, hj, rfl⟩ := exists_state w
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      exact .refl _
    · exact (reachable_zero hN i hi).symm.trans (reachable_zero hN j hj)

/-- At total three every path from `(0, 3)` to `(1, 2)` uses the intermediate state `(3, 0)`. -/
theorem mem_support_of_walk (w : (data.fiberGraph (rhs 3)).Walk (state 3 0 (by omega))
    (state 3 1 (by omega))) : state 3 3 le_rfl ∈ w.support := by
  have hn : ¬ w.Nil := by
    apply Walk.not_nil_of_ne
    intro h
    simpa [state] using congrArg (fun z => z.1 0) h
  have ha := w.adj_penultimate hn
  have hm := w.getVert_mem_support (w.length - 1)
  change w.penultimate ∈ _ at hm
  generalize w.penultimate = z at ha hm
  obtain ⟨j, hj, rfl⟩ := exists_state z
  rw [adj_iff] at ha
  obtain rfl : j = 3 := by omega
  exact hm

/-! ### The legal starts -/

/-- **The legal starts for the displacement `(1, -1)`.** Feasibility of the endpoint means `1 ≤ u 1`;
the condition on the total is the additional slack. -/
theorem legalStarts_unit :
    legalStarts data ![1, -1] = {u | 0 ≤ u 0 ∧ 1 ≤ u 1 ∧ 3 ≤ u 0 + u 1} := by
  ext u
  constructor
  · rintro ⟨b, x, y, rfl, hy, hr⟩
    obtain ⟨h0, h1, h2⟩ := mem_fiber'.1 x.2
    obtain ⟨-, h3, -⟩ := mem_fiber'.1 y.2
    have hy1 : y.1 1 = x.1 1 - 1 := by simp [hy, sub_eq_add_neg]
    have hy0 : y.1 0 = x.1 0 + 1 := by simp [hy]
    refine ⟨h0, by omega, ?_⟩
    by_contra hlt
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b 0 by omega)
    obtain rfl : b = rhs N := by
      funext i
      rw [Subsingleton.elim i 0, hN]
      rfl
    have hN2 : N = 1 ∨ N = 2 := by
      have : (rhs N 0 : ℤ) = N := rfl
      omega
    obtain ⟨i, hi, rfl⟩ := exists_state x
    obtain ⟨j, hj, rfl⟩ := exists_state y
    have hij : j = i + 1 := by
      simp only [state, Matrix.cons_val_zero] at hy0
      omega
    subst hij
    rcases hN2 with rfl | rfl
    · obtain rfl : i = 0 := by omega
      exact not_reachable_one hr
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact not_reachable_two hr.symm
      · refine not_reachable_two (hr.trans (Adj.reachable ?_))
        exact (adj_iff _ _).2 (by omega)
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u 1 by omega)
    refine ⟨rhs (a + c), state (a + c) a (by omega), state (a + c) (a + 1) (by omega), ?_, ?_,
      (exists_walk (by omega) _).choose.reachable⟩
    · funext i
      fin_cases i <;> simp [state, ha, hc]
    · funext i
      fin_cases i <;> simp [state, ha, hc]
      ring

/-- **The minimal legal starts.** None of them is the smallest start `(0, 1)` with nonnegative
endpoints. -/
theorem minimal_legalStarts :
    {u | Minimal (· ∈ legalStarts data ![1, -1]) u} = {![0, 3], ![1, 2], ![2, 1]} := by
  rw [legalStarts_unit]
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, minimal_iff]
  constructor
  · rintro ⟨⟨h0, h1, h2⟩, hmin⟩
    have key : u 0 + u 1 = 3 := by
      by_contra hne
      by_cases h : 1 ≤ u 0
      · have := congrFun (hmin (y := ![u 0 - 1, u 1]) (by simp; omega) (by
          intro i; fin_cases i <;> simp)) 0
        simp at this
        omega
      · have := congrFun (hmin (y := ![u 0, u 1 - 1]) (by simp; omega) (by
          intro i; fin_cases i <;> simp)) 1
        simp at this
        omega
    have h3 : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 := by omega
    rcases h3 with h | h | h
    · refine Or.inl (funext fun i => ?_)
      fin_cases i <;> simp <;> omega
    · refine Or.inr (Or.inl (funext fun i => ?_))
      fin_cases i <;> simp <;> omega
    · refine Or.inr (Or.inr (funext fun i => ?_))
      fin_cases i <;> simp <;> omega
  · intro hu
    have h : 0 ≤ u 0 ∧ 1 ≤ u 1 ∧ u 0 + u 1 = 3 := by
      rcases hu with rfl | rfl | rfl <;> simp
    refine ⟨by omega, fun y hy hle => funext fun i => ?_⟩
    have h0 : y 0 ≤ u 0 := hle 0
    have h1 : y 1 ≤ u 1 := hle 1
    fin_cases i <;> simp <;> omega

/-- **The required slack.** The smallest start with nonnegative endpoints is `g⁻ = (0, 1)`. Adding
`v ≥ 0` makes the displacement realizable exactly if `v` contains at least two units. -/
theorem required_slack {v : Fin 2 → ℤ} (hv : 0 ≤ v) :
    ![0, 1] + v ∈ legalStarts data ![1, -1] ↔ 2 ≤ v 0 + v 1 := by
  have h0 : 0 ≤ v 0 := hv 0
  have h1 : 0 ≤ v 1 := hv 1
  have e0 : (![0, 1] + v : Fin 2 → ℤ) 0 = v 0 := by simp
  have e1 : (![0, 1] + v : Fin 2 → ℤ) 1 = 1 + v 1 := by simp
  rw [legalStarts_unit, Set.mem_ofPred_eq, e0, e1]
  omega

/-- **Subtracting common slack is not allowed.** The states `(0, 3)` and `(1, 2)` communicate. Their
common part is `(0, 2)`, and after subtracting it the endpoints are still feasible but do not
communicate. -/
theorem subtract_common :
    (data.fiberGraph (rhs 3)).Reachable (state 3 0 (by omega)) (state 3 1 (by omega)) ∧
      (state 3 0 (by omega)).1 ⊓ (state 3 1 (by omega)).1 = ![0, 2] ∧
      (state 3 0 (by omega)).1 - ![0, 2] = (state 1 0 (by omega)).1 ∧
      (state 3 1 (by omega)).1 - ![0, 2] = (state 1 1 le_rfl).1 ∧
      ¬ (data.fiberGraph (rhs 1)).Reachable (state 1 0 (by omega)) (state 1 1 le_rfl) := by
  refine ⟨(preconnected_iff 3).2 (by omega) _ _, ?_, ?_, ?_, not_reachable_one⟩ <;>
    · funext i
      fin_cases i <;> simp [state]

/-! ### The replacement length -/

/-- Three steps suffice for the displacement `(1, -1)` in every fiber where it is realizable. -/
theorem dist_le_three {N i : ℕ} (hN : 3 ≤ N) (hi : i + 1 ≤ N) :
    (data.fiberGraph (rhs N)).dist (state N i (by omega)) (state N (i + 1) hi) ≤ 3 := by
  obtain ⟨w, hw⟩ := exists_walk hN hi
  exact (dist_le w).trans hw

/-- The bound is attained from the minimal start `(1, 2)`. -/
theorem dist_eq_three : (data.fiberGraph (rhs 3)).dist (state 3 1 (by omega))
    (state 3 2 (by omega)) = 3 := by
  refine le_antisymm (dist_le_three le_rfl _) ?_
  obtain ⟨w, hw⟩ := ((preconnected_iff 3).2 (by omega) (state 3 1 (by omega))
    (state 3 2 (by omega))).exists_walk_length_eq_dist
  rw [← hw]
  by_contra hlt
  have h1 : ¬ (data.fiberGraph (rhs 3)).Adj (state 3 1 (by omega)) (state 3 2 (by omega)) := by
    rw [adj_iff]; omega
  have h0 : state 3 1 (by omega) ≠ state 3 2 (by omega) := fun h => by
    simpa [state] using congrArg (fun z => z.1 0) h
  obtain h | h | h : w.length = 0 ∨ w.length = 1 ∨ w.length = 2 := by omega
  · exact h0 (Walk.eq_of_length_eq_zero h)
  · exact h1 (Walk.adj_of_length_eq_one h)
  · have a1 := w.adj_getVert_succ (i := 0) (by omega)
    have a2 : (data.fiberGraph (rhs 3)).Adj (w.getVert 1) (w.getVert 2) :=
      w.adj_getVert_succ (i := 1) (by omega)
    have e := w.getVert_length
    rw [h] at e
    rw [e] at a2
    rw [w.getVert_zero, zero_add] at a1
    obtain ⟨j, hj, hz⟩ := exists_state (w.getVert 1)
    rw [hz, adj_iff] at a1 a2
    omega

end Slack

end ReflectedFiber.GeometryExamples
