import ReflectedFiber.Applications.Assumptions.LongMoves
import ReflectedFiber.Applications.Assumptions.Neighbors
import ReflectedFiber.Applications.Assumptions.Proposals
import ReflectedFiber.Applications.Assumptions.Target
import ReflectedFiber.Applications.Assumptions.Weights

/-!
# Tests of the hypotheses

Chapter 47 (`paper/interval.tex`, label `tests`). Each example drops one hypothesis of the uniform
estimates of Chapter 8 (`UniformOrder.uniform_order`, `RawWeights.weighted`).

| Modification | Lost hypothesis | Failing conclusion | Stationary law | One unit of time |
|---|---|---|---|---|
| all multiples (`LongMoves`) | one fixed list | `no_lower_bound_long` | uniform | one proposal |
| vanishing weights (`Weights`) | weights bounded below | `no_uniform_weights` | uniform | one proposal |
| legal neighbors (`Neighbors`) | rejections count | `neighbor_interval` | degree | one legal move |
| geometric target (`Target`) | uniform target | `no_lower_bound_geo` | geometric | one proposal |
| growing cube (`Weights`) | fixed matrix | `no_uniform_matrix` | uniform | one proposal |

In all rows the walk has holding probability `1 / 2` before the proposal. The third row is repaired by
`corrected_order`. The last section of the chapter, on the choice of weights, is in `Proposals`.

This file contains the feasible-neighbor walk on the interval and the comparison of its clock with
the clock of proposals.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open SingleFiber
open ReflectedFiber.Test (segData segRhs segState segFiber exists_segState)

/-! ### The two clocks -/

/-- One proposal at `x` contains a step of the feasible-neighbor walk with probability
`d x / (2 s)`. The factor depends on the state, which is why the stationary laws differ. -/
theorem P_eq_deg_mul_lazyNeighbor {m n : ℕ} {D : MoveData m n} {S : SingleFiber D}
    (h : 1 < S.card) {x y : S.State} (hxy : x ≠ y) :
    S.P x y = deg S x / (2 * D.s) * lazyNeighbor S x y := by
  classical
  have hx := one_le_deg h x
  have hs := Walk.s_cast_pos D
  have e : lazyNeighbor S x y = 1 / 2 * if S.graph.Adj x y then (deg S x)⁻¹ else 0 := by
    rw [lazyNeighbor, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add,
      smul_eq_mul]
    rfl
  rw [e]
  by_cases ha : S.graph.Adj x y
  · rw [ite_eq_left ha, show S.P x y = _ from MoveData.P_of_adj ha]
    field_simp
    norm_num
  · rw [ite_eq_right ha, show S.P x y = _ from MoveData.P_of_not_adj hxy ha]
    ring

/-! ### The bias on the interval -/

theorem deg_seg {n : ℕ} (z : Seg n) :
    deg (segFiber n) z = (if pos z < n then 1 else 0) + if 0 < pos z then 1 else 0 := by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  have h := Test.seg_degree hi
  rw [pos_segState hi]
  exact (congrArg (Nat.cast : ℕ → ℝ) h).trans (by push_cast; rfl)

/-- The sum of a function over an interval with at least three states. -/
theorem sum_ends (k : ℕ) (F : ℕ → ℝ) (c : ℝ) (h : ∀ i < k + 1, F (i + 1) = c) :
    ∑ z : Seg (k + 2), F (pos z) = F 0 + (k + 1) * c + F (k + 2) := by
  rw [sum_pos_eq, sum_range_succ, sum_range_succ', sum_congr rfl fun i hi => h i (mem_range.1 hi),
    sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The degrees are `1` at the ends and `2` inside, with sum `2 n`. The distance of the degree law
and the uniform law is `(n - 1) / (n (n + 1))`. -/
theorem degreeLaw_seg_dist {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 * ∑ z, |degreeLaw (segFiber n) z - ((segFiber n).card : ℝ)⁻¹| =
      ((n : ℝ) - 1) / (n * (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let d : ℕ → ℝ := fun i => (if i < k + 2 then 1 else 0) + if 0 < i then 1 else 0
  have hd (i : ℕ) (hi : i < k + 1) : d (i + 1) = 2 := by
    have h1 : i + 1 < k + 2 := by omega
    simp only [d, h1, Nat.succ_pos, ite_true]
    norm_num
  have h0 : d 0 = 1 := by simp [d]
  have h2 : d (k + 2) = 1 := by simp [d]
  have hs : ∑ z, deg (segFiber (k + 2)) z = 2 * (k + 2) := by
    rw [sum_congr rfl fun z _ => deg_seg z, sum_ends k d 2 hd, h0, h2]
    ring
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e (z : Seg (k + 2)) : |degreeLaw (segFiber (k + 2)) z - ((segFiber (k + 2)).card : ℝ)⁻¹| =
      |d (pos z) / (2 * (k + 2)) - ((k : ℝ) + 3)⁻¹| := by
    have hz : deg (segFiber (k + 2)) z = d (pos z) := deg_seg z
    rw [degreeLaw, hs, hz, card_seg, show ((k + 2 + 1 : ℕ) : ℝ) = k + 3 by push_cast; ring]
  have h3 : |1 / (2 * ((k : ℝ) + 2)) - ((k : ℝ) + 3)⁻¹| = (k + 1) / (2 * (k + 2) * (k + 3)) := by
    have : 1 / (2 * ((k : ℝ) + 2)) - ((k : ℝ) + 3)⁻¹ = -((k + 1) / (2 * (k + 2) * (k + 3))) := by
      field_simp
      ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
  have h4 : |2 / (2 * ((k : ℝ) + 2)) - ((k : ℝ) + 3)⁻¹| = 1 / ((k + 2) * (k + 3)) := by
    have : 2 / (2 * ((k : ℝ) + 2)) - ((k : ℝ) + 3)⁻¹ = 1 / ((k + 2) * (k + 3)) := by
      field_simp
      ring
    rw [this, abs_of_nonneg (by positivity)]
  rw [sum_congr rfl fun z _ => e z,
    sum_ends k (fun i => |d i / (2 * (k + 2)) - ((k : ℝ) + 3)⁻¹|) (1 / ((k + 2) * (k + 3)))
      fun i hi => by simp only [hd i hi, h4]]
  simp only [h0, h2, h3]
  push_cast
  field_simp
  ring

/-- **The feasible-neighbor walk does not converge to the uniform law.** On the interval with
`n ≥ 2` its distance to the uniform law is at least `(n - 1) / (n (n + 1))` at every time, so smaller
thresholds are never reached. -/
theorem neighbor_interval {n : ℕ} (hn : 2 ≤ n) :
    (fun _ => ((segFiber n).card : ℝ)⁻¹) ᵥ* lazyNeighbor (segFiber n) ≠
        (fun _ => ((segFiber n).card : ℝ)⁻¹) ∧
      0 < ((n : ℝ) - 1) / (n * (n + 1)) ∧
      ∀ ε < ((n : ℝ) - 1) / (n * (n + 1)),
        ¬ ∃ t, (segFiber n).worstTV (lazyNeighbor (segFiber n)) t ≤ ε := by
  have h : 1 < (segFiber n).card := Test.segFiber_one_lt_card.2 (by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun e => ?_, div_pos (by linarith) (by positivity), fun ε hε ⟨t, ht⟩ => ?_⟩
  · have h1 := (uniform_neighbor_iff h).1 (vecMul_lazyNeighbor_iff.1 e)
      (segState n 0 n.zero_le) (segState n 1 (by omega))
    have h2 := deg_seg (n := n) (segState n 0 n.zero_le)
    have h3 := deg_seg (n := n) (segState n 1 (by omega))
    rw [pos_segState] at h2 h3
    have h4 := h2.symm.trans (h1.trans h3)
    have h5 : 0 < n := by omega
    have h6 : 1 < n := by omega
    norm_num [h5, h6] at h4
  · have h1 := neighbor_bias h t
    rw [degreeLaw_seg_dist hn] at h1
    linarith

/-- After the correction the same intervals mix to the uniform law in order `n ^ 2` steps. -/
theorem corrected_interval : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n),
    FiberMix.Between c C ((segFiber n).mixTime
      (corrected (Test.segFiber_one_lt_card.2 hn)).mat (1 / 4) : ℝ) ((n : ℝ) ^ 2) := by
  obtain ⟨c, C, _, hc, hC, _, h⟩ := corrected_order segData
  refine ⟨c, C, hc, hC, fun n hn => ?_⟩
  have h1 := (h (segFiber n) (Test.segFiber_one_lt_card.2 hn)).2.1
  rwa [Test.segFiber_width] at h1

end ReflectedFiber.Assumptions
