module

public import ReflectedFiber.Core
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The half-lazy walk on one fiber

This file constructs the walk of the paragraph "The walk" in Chapter 4 (`paper/opening.tex`) and
proves the identities of the section "Counting directed proposals" (`paper/conventions.tex`).

Each of the `2 s` signed moves is proposed with probability `p = 1 / (4 s)`. An infeasible proposal
is rejected, and with the remaining probability `1 / 2` the walk holds. `transition` is the matrix
in closed form and `transition_eq_proposals` identifies it with this mechanism.

* `card_signedMoves`: there are exactly `2 s` signed proposals.
* `transition_self`, `transition_self_eq_rejected`, `transition_of_ne`: the entries.
* `transition_mem_doublyStochastic`, `transition_isSymm`, `uniform_stationary`.
* `transition_half_lazy`, `transition_posSemidef`, `spectrum_transition_subset`: the spectrum lies
  in `[0, 1]`.
* `card_edges`, `existsUnique_move`: a listed move and a feasible starting point determine an edge,
  and every edge is obtained exactly once.
* `energy_edges`, `scaled_energy_edges`: the energy is a sum over unoriented edges.
* `sum_sq_transition_pow`, `dissipation`: the two identities used for the heat kernel.

Everything is stated for a single finite fiber `D.fiber b`. It applies to `F.State k`, which is
`D.fiber (F.rhs k)`; no statement is asymptotic. The probability `1 / (4 s)`, the uniform law and
its inner product are written out, so that no name is introduced for them here. `eq_transition`
characterizes the matrix, so any other construction of the walk can be identified with it.
-/

@[expose] public section

open Finset Matrix

namespace ReflectedFiber.Walk

variable {m n : ℕ} (D : MoveData m n)

/-! ### Signed proposals -/

/-- The signed moves `𝓑 ∪ (-𝓑)`. -/
def signedMoves : Finset (Fin n → ℤ) := D.moves ∪ D.moves.image fun g => -g

variable {D}

theorem mem_signedMoves {g : Fin n → ℤ} : g ∈ signedMoves D ↔ g ∈ D.moves ∨ -g ∈ D.moves := by
  simp [signedMoves, neg_eq_iff_eq_neg]

theorem ne_zero_of_mem_signedMoves {g : Fin n → ℤ} (hg : g ∈ signedMoves D) : g ≠ 0 := by
  rintro rfl
  rcases mem_signedMoves.1 hg with h | h
  · exact D.ne_zero _ h rfl
  · exact D.ne_zero _ h neg_zero

variable (D)

/-- No sign pair is counted twice: there are exactly `2 s` signed proposals. -/
theorem card_signedMoves : #(signedMoves D) = 2 * D.s := by
  have hd : Disjoint D.moves (D.moves.image fun g => -g) := by
    refine Finset.disjoint_left.2 fun g hg hg' => ?_
    obtain ⟨g', h, rfl⟩ := Finset.mem_image.1 hg'
    exact D.neg_notMem _ h hg
  rw [signedMoves, card_union_of_disjoint hd, card_image_of_injective _ neg_injective, two_mul]
  rfl

theorem s_cast_pos : (0 : ℝ) < D.s := Nat.cast_pos.2 D.one_le_s

/-- One signed proposal has positive probability. -/
theorem proposal_pos : (0 : ℝ) < 1 / (4 * (D.s : ℝ)) := by
  have := s_cast_pos D
  positivity

/-- The signed proposals have total probability `1 / 2`. -/
theorem sum_proposal : ∑ _g ∈ signedMoves D, 1 / (4 * (D.s : ℝ)) = 1 / 2 := by
  have := s_cast_pos D
  rw [sum_const, card_signedMoves, nsmul_eq_mul]
  push_cast
  field_simp
  norm_num

variable {D} {b : Fin m → ℤ}

theorem adj_iff {z w : D.fiber b} : (D.fiberGraph b).Adj z w ↔ w.1 - z.1 ∈ signedMoves D := by
  rw [MoveData.fiberGraph_adj, mem_signedMoves, neg_sub]

open Classical in
/-- The number of feasible signed proposals at `z`. -/
noncomputable def degree (z : D.fiber b) : ℕ := #{g ∈ signedMoves D | z.1 + g ∈ D.fiber b}

open Classical in
theorem degree_le (z : D.fiber b) : degree z ≤ 2 * D.s :=
  (card_filter_le _ _).trans_eq (card_signedMoves D)

open Classical in
/-- Different feasible proposals lead to different neighbors. -/
theorem degree_eq_card_adj [Fintype (D.fiber b)] (z : D.fiber b) :
    degree z = #{w | (D.fiberGraph b).Adj z w} := by
  symm
  refine card_bij (fun w _ => w.1 - z.1) (fun w hw => ?_) (fun w _ w' _ h => ?_) fun g hg => ?_
  · have := adj_iff.1 (mem_filter.1 hw).2
    exact mem_filter.2 ⟨this, by simp⟩
  · exact Subtype.ext (sub_left_injective h)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hg
    exact ⟨⟨_, h2⟩, mem_filter.2 ⟨mem_univ _, adj_iff.2 (by simpa using h1)⟩, by simp⟩

/-- `degree` is the degree in the move graph. -/
theorem degree_eq_graph_degree [Fintype (D.fiber b)] (z : D.fiber b)
    [Fintype ((D.fiberGraph b).neighborSet z)] : degree z = (D.fiberGraph b).degree z := by
  classical
  rw [degree_eq_card_adj, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

/-! ### The transition matrix -/

variable (D b) in
open Classical in
/-- The transition matrix of the half-lazy walk with rejection. -/
noncomputable def transition : Matrix (D.fiber b) (D.fiber b) ℝ := fun z w =>
  if z = w then 1 - 1 / (4 * (D.s : ℝ)) * degree z
  else if (D.fiberGraph b).Adj z w then 1 / (4 * (D.s : ℝ)) else 0

theorem transition_self (z : D.fiber b) :
    transition D b z z = 1 - 1 / (4 * (D.s : ℝ)) * degree z := by simp [transition]

/-- The diagonal entry consists of the forced holding and the rejected proposals. -/
theorem transition_self_eq_rejected (z : D.fiber b) :
    transition D b z z = 1 / 2 + (2 * D.s - degree z : ℕ) * (1 / (4 * (D.s : ℝ))) := by
  have := s_cast_pos D
  rw [transition_self, Nat.cast_sub (degree_le z)]
  push_cast
  field_simp
  ring

open Classical in
theorem transition_of_ne {z w : D.fiber b} (h : z ≠ w) :
    transition D b z w = if (D.fiberGraph b).Adj z w then 1 / (4 * (D.s : ℝ)) else 0 := by
  simp [transition, h]

theorem transition_of_adj {z w : D.fiber b} (h : (D.fiberGraph b).Adj z w) :
    transition D b z w = 1 / (4 * (D.s : ℝ)) := by
  simp [transition_of_ne h.ne, h]

open Classical in
private theorem transition_eq_add (z w : D.fiber b) :
    transition D b z w = (if z = w then 1 - 1 / (4 * (D.s : ℝ)) * degree z else 0) +
      if (D.fiberGraph b).Adj z w then 1 / (4 * (D.s : ℝ)) else 0 := by
  by_cases h : z = w
  · subst h; simp [transition]
  · simp [transition, h]

open Classical in
/-- The matrix is the law of one step of the stated mechanism: hold with probability `1 / 2`,
otherwise propose one of the `2 s` signed moves with probability `1 / (4 s)` each and stay at `z`
if the proposal leaves the fiber. -/
theorem transition_eq_proposals (z w : D.fiber b) :
    transition D b z w = (if z = w then 1 / 2 else 0) + ∑ g ∈ signedMoves D,
      1 / (4 * (D.s : ℝ)) *
        if (if z.1 + g ∈ D.fiber b then z.1 + g else z.1) = w.1 then 1 else 0 := by
  by_cases h : z = w
  · subst h
    have key : ∀ g ∈ signedMoves D,
        ((if z.1 + g ∈ D.fiber b then z.1 + g else z.1) = z.1 ↔ ¬ z.1 + g ∈ D.fiber b) := by
      intro g hg
      split_ifs with hf <;> simp [hf, ne_zero_of_mem_signedMoves hg]
    have hc := card_filter_add_card_filter_not (s := signedMoves D)
      (fun g => z.1 + g ∈ D.fiber b)
    rw [card_signedMoves] at hc
    have hc' : 2 * D.s - degree z = #{g ∈ signedMoves D | ¬ z.1 + g ∈ D.fiber b} := by
      unfold degree; omega
    rw [transition_self_eq_rejected, ← mul_sum, sum_congr rfl fun g hg => by rw [if_congr (key g hg)
      rfl rfl], sum_boole, hc', ite_eq_left rfl, mul_comm]
  · have key (g : Fin n → ℤ) :
        (if z.1 + g ∈ D.fiber b then z.1 + g else z.1) = w.1 ↔ g = w.1 - z.1 := by
      split_ifs with hf
      · rw [eq_sub_iff_add_eq']
      · refine ⟨fun e => (h (Subtype.ext e)).elim, fun e => (hf ?_).elim⟩
        rw [e, add_sub_cancel]
        exact w.2
    simp only [transition_of_ne h, h, ite_false, zero_add, key, sum_ite_eq', adj_iff, mul_ite, mul_one, mul_zero]

theorem transition_nonneg (z w : D.fiber b) : 0 ≤ transition D b z w := by
  have := proposal_pos D
  by_cases h : z = w
  · subst h
    rw [transition_self_eq_rejected]
    positivity
  · rw [transition_of_ne h]
    positivity

/-- At most half of the mass leaves a state. -/
theorem transition_half_lazy (z : D.fiber b) : 1 / 2 ≤ transition D b z z := by
  have := proposal_pos D
  rw [transition_self_eq_rejected]
  exact le_add_of_nonneg_right (by positivity)

/-- Detailed balance for the uniform law. -/
theorem transition_comm (z w : D.fiber b) : transition D b z w = transition D b w z := by
  by_cases h : z = w
  · rw [h]
  · rw [transition_of_ne h, transition_of_ne (Ne.symm h), SimpleGraph.adj_comm]

theorem transition_isSymm : (transition D b).IsSymm := by
  ext z w
  exact transition_comm w z

theorem transition_isHermitian : (transition D b).IsHermitian := by
  ext z w
  exact transition_comm w z

section Finite

variable [Fintype (D.fiber b)]

theorem sum_transition (z : D.fiber b) : ∑ w, transition D b z w = 1 := by
  classical
  simp only [transition_eq_add, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [← sum_filter, sum_const, ← degree_eq_card_adj, nsmul_eq_mul]
  ring

/-- Every row is a probability vector. -/
theorem transition_stochastic (z : D.fiber b) :
    (∀ w, 0 ≤ transition D b z w) ∧ ∑ w, transition D b z w = 1 :=
  ⟨transition_nonneg z, sum_transition z⟩

theorem sum_transition_col (w : D.fiber b) : ∑ z, transition D b z w = 1 := by
  simp only [transition_comm _ w, sum_transition]

theorem transition_mem_doublyStochastic [DecidableEq (D.fiber b)] :
    transition D b ∈ doublyStochastic ℝ (D.fiber b) :=
  mem_doublyStochastic_iff_sum.2 ⟨transition_nonneg, sum_transition, sum_transition_col⟩

/-- Every power of the walk is again symmetric with rows and columns summing to one. -/
theorem transition_pow_mem_doublyStochastic [DecidableEq (D.fiber b)] (l : ℕ) :
    transition D b ^ l ∈ doublyStochastic ℝ (D.fiber b) :=
  pow_mem transition_mem_doublyStochastic l

theorem transition_pow_comm [DecidableEq (D.fiber b)] (l : ℕ) (z w : D.fiber b) :
    (transition D b ^ l) z w = (transition D b ^ l) w z :=
  ((transition_isSymm (D := D) (b := b)).pow l).apply w z

/-- The uniform law is stationary. -/
theorem uniform_stationary :
    (fun _ => (Fintype.card (D.fiber b) : ℝ)⁻¹) ᵥ* transition D b =
      fun _ => (Fintype.card (D.fiber b) : ℝ)⁻¹ := by
  ext w
  simp [vecMul, dotProduct, ← mul_sum, sum_transition_col]

open Classical in
/-- The entries off the diagonal and the row sums determine the matrix. -/
theorem eq_transition {Q : Matrix (D.fiber b) (D.fiber b) ℝ}
    (hne : ∀ z w, z ≠ w →
      Q z w = if (D.fiberGraph b).Adj z w then 1 / (4 * (D.s : ℝ)) else 0)
    (hsum : ∀ z, ∑ w, Q z w = 1) : Q = transition D b := by
  have hoff (z w : D.fiber b) (h : z ≠ w) : Q z w = transition D b z w := by
    rw [hne z w h, transition_of_ne h]
  ext z w
  by_cases h : z = w
  · subst h
    have h1 := (hsum z).trans (sum_transition z).symm
    rw [← add_sum_erase _ _ (mem_univ z), ← add_sum_erase _ _ (mem_univ z),
      sum_congr rfl fun w hw => hoff z w (ne_of_mem_erase hw).symm] at h1
    exact add_right_cancel h1
  · exact hoff z w h

/-! ### The symmetric double sum -/

/-- The double sum over ordered pairs is twice the quadratic form of `1 - P`. -/
theorem sum_sum_transition_sub_sq (f : D.fiber b → ℝ) :
    ∑ z, ∑ w, transition D b z w * (f w - f z) ^ 2 =
      2 * ∑ z, f z * (f z - (transition D b *ᵥ f) z) := by
  have h1 : ∑ z, ∑ w, transition D b z w * f w ^ 2 = ∑ z, f z ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, sum_transition_col, one_mul]
  have h2 : ∑ z, ∑ w, transition D b z w * f z ^ 2 = ∑ z, f z ^ 2 := by
    simp only [← sum_mul, sum_transition, one_mul]
  have h3 : ∑ z, ∑ w, transition D b z w * (f w - f z) ^ 2 =
      ∑ z, ∑ w, transition D b z w * f w ^ 2 + ∑ z, ∑ w, transition D b z w * f z ^ 2 -
        2 * ∑ z, f z * (transition D b *ᵥ f) z := by
    simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring
  rw [h3, h1, h2]
  simp only [mul_sub, sum_sub_distrib, ← sq]
  ring

/-- The first line of the identity in "Counting directed proposals". -/
theorem energy_pairs (f : D.fiber b → ℝ) :
    (Fintype.card (D.fiber b) : ℝ)⁻¹ * ∑ z, f z * (f z - (transition D b *ᵥ f) z) =
      1 / (2 * (Fintype.card (D.fiber b) : ℝ)) *
        ∑ z, ∑ w, transition D b z w * (f w - f z) ^ 2 := by
  rw [sum_sum_transition_sub_sq, one_div, mul_inv]
  ring

/-! ### Every edge is counted once -/

omit [Fintype (D.fiber b)] in
/-- An edge has a unique orientation along a listed move: exactly one listed move and one starting
point produce it. -/
theorem existsUnique_move {z w : D.fiber b} (h : (D.fiberGraph b).Adj z w) :
    ∃! q : (Fin n → ℤ) × D.fiber b,
      q.1 ∈ D.moves ∧ (q.2 = z ∧ z.1 + q.1 = w.1 ∨ q.2 = w ∧ w.1 + q.1 = z.1) := by
  have hno := D.not_sub_mem_and_sub_mem z.1 w.1
  rcases h with h | h
  · refine ⟨(w.1 - z.1, z), ⟨h, .inl ⟨rfl, by simp⟩⟩, ?_⟩
    rintro ⟨g, x⟩ ⟨hg, ⟨hx, e⟩ | ⟨hx, e⟩⟩
    · exact Prod.ext (eq_sub_of_add_eq' e) hx
    · exact (hno ⟨h, eq_sub_of_add_eq' e ▸ hg⟩).elim
  · refine ⟨(z.1 - w.1, w), ⟨h, .inr ⟨rfl, by simp⟩⟩, ?_⟩
    rintro ⟨g, x⟩ ⟨hg, ⟨hx, e⟩ | ⟨hx, e⟩⟩
    · exact (hno ⟨eq_sub_of_add_eq' e ▸ hg, h⟩).elim
    · exact Prod.ext (eq_sub_of_add_eq' e) hx

open Classical in
private theorem sum_ite_sub_mem (φ : D.fiber b → D.fiber b → ℝ) (z : D.fiber b) :
    (∑ w, if w.1 - z.1 ∈ D.moves then φ z w else 0) =
      ∑ g ∈ D.moves, if h : z.1 + g ∈ D.fiber b then φ z ⟨z.1 + g, h⟩ else 0 := by
  have h1 (w : D.fiber b) : (if w.1 - z.1 ∈ D.moves then φ z w else 0) =
      ∑ g ∈ D.moves, if g = w.1 - z.1 then φ z w else 0 :=
    (sum_ite_eq' D.moves (w.1 - z.1) fun _ => φ z w).symm
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨z.1 + g, h⟩ fun w hw => ite_eq_right fun e => hw (Subtype.ext ?_)]
    · simp
    · simp [e]
  · exact sum_eq_zero fun w _ => ite_eq_right fun e => h (by rw [e, add_sub_cancel]; exact w.2)

open Classical in
/-- A symmetric sum over ordered adjacent pairs is twice the sum over listed moves and feasible
starting points. -/
theorem sum_adj_eq_two_mul (φ : D.fiber b → D.fiber b → ℝ) (hφ : ∀ z w, φ z w = φ w z) :
    (∑ z, ∑ w, if (D.fiberGraph b).Adj z w then φ z w else 0) =
      2 * ∑ g ∈ D.moves, ∑ z : D.fiber b,
        if h : z.1 + g ∈ D.fiber b then φ z ⟨z.1 + g, h⟩ else 0 := by
  have hsplit (z w : D.fiber b) : (if (D.fiberGraph b).Adj z w then φ z w else 0) =
      (if w.1 - z.1 ∈ D.moves then φ z w else 0) + if z.1 - w.1 ∈ D.moves then φ w z else 0 := by
    have := D.not_sub_mem_and_sub_mem z.1 w.1
    rw [hφ w z]
    by_cases h1 : w.1 - z.1 ∈ D.moves <;> by_cases h2 : z.1 - w.1 ∈ D.moves <;>
      simp_all [MoveData.fiberGraph_adj]
  simp only [hsplit, sum_add_distrib]
  rw [sum_comm (f := fun z w : D.fiber b => if z.1 - w.1 ∈ D.moves then φ w z else 0), ← two_mul]
  simp only [sum_ite_sub_mem]
  rw [sum_comm]

open Classical in
/-- The pairs of a listed move and a feasible starting point are as many as the edges. -/
theorem card_edges [Fintype (D.fiberGraph b).edgeSet] :
    #(D.fiberGraph b).edgeFinset = ∑ g ∈ D.moves, #{z : D.fiber b | z.1 + g ∈ D.fiber b} := by
  have h := sum_adj_eq_two_mul (D := D) (b := b) (fun _ _ => 1) fun _ _ => rfl
  simp only [dite_eq_ite, sum_boole, ← degree_eq_card_adj, degree_eq_graph_degree] at h
  have h' := (D.fiberGraph b).sum_degrees_eq_twice_card_edges
  have h2 : (2 * #(D.fiberGraph b).edgeFinset : ℝ) =
      2 * ∑ g ∈ D.moves, (#{z : D.fiber b | z.1 + g ∈ D.fiber b} : ℝ) := by
    rw [← h]
    have h3 := congrArg (Nat.cast (R := ℝ)) h'
    push_cast at h3
    rw [h3]
    congr!
  exact_mod_cast mul_left_cancel₀ two_ne_zero h2

open Classical in
/-- The energy without normalization, as a sum over unoriented edges. -/
theorem sum_mul_sub_eq_edges (f : D.fiber b → ℝ) :
    ∑ z, f z * (f z - (transition D b *ᵥ f) z) =
      1 / (4 * (D.s : ℝ)) * ∑ g ∈ D.moves, ∑ z : D.fiber b,
        if h : z.1 + g ∈ D.fiber b then (f ⟨z.1 + g, h⟩ - f z) ^ 2 else 0 := by
  have h1 := sum_sum_transition_sub_sq f
  have h2 (z w : D.fiber b) : transition D b z w * (f w - f z) ^ 2 =
      1 / (4 * (D.s : ℝ)) * if (D.fiberGraph b).Adj z w then (f w - f z) ^ 2 else 0 := by
    by_cases h : z = w
    · subst h; simp
    · rw [transition_of_ne h]; split_ifs <;> simp
  simp only [h2, ← mul_sum] at h1
  rw [sum_adj_eq_two_mul (fun z w => (f w - f z) ^ 2) fun z w => by ring] at h1
  linarith

open Classical in
/-- `⟨f, (1 - P) f⟩_μ = (p / M) ∑_{g ∈ 𝓑} ∑_{z, z + g ∈ F} (f (z + g) - f z)²`. -/
theorem energy_edges (f : D.fiber b → ℝ) :
    (Fintype.card (D.fiber b) : ℝ)⁻¹ * ∑ z, f z * (f z - (transition D b *ᵥ f) z) =
      1 / (4 * (D.s : ℝ)) / Fintype.card (D.fiber b) * ∑ g ∈ D.moves, ∑ z : D.fiber b,
        if h : z.1 + g ∈ D.fiber b then (f ⟨z.1 + g, h⟩ - f z) ^ 2 else 0 := by
  rw [sum_mul_sub_eq_edges]
  ring

open Classical in
/-- The accelerated energy `⟨f, L² (1 - P) f⟩_μ` of the section "Comparing different spaces". -/
theorem scaled_energy_edges (L : ℝ) (f : D.fiber b → ℝ) :
    L ^ 2 * ((Fintype.card (D.fiber b) : ℝ)⁻¹ *
        ∑ z, f z * (f z - (transition D b *ᵥ f) z)) =
      1 / (4 * (D.s : ℝ)) / Fintype.card (D.fiber b) * ∑ g ∈ D.moves, ∑ z : D.fiber b,
        if h : z.1 + g ∈ D.fiber b then (L * (f ⟨z.1 + g, h⟩ - f z)) ^ 2 else 0 := by
  rw [energy_edges, mul_left_comm, mul_sum]
  simp only [mul_sum (s := univ), mul_dite, mul_zero, mul_pow]

theorem sum_mul_sub_nonneg (f : D.fiber b → ℝ) :
    0 ≤ ∑ z, f z * (f z - (transition D b *ᵥ f) z) := by
  have h : 0 ≤ ∑ z, ∑ w, transition D b z w * (f w - f z) ^ 2 :=
    sum_nonneg fun z _ => sum_nonneg fun w _ => mul_nonneg (transition_nonneg z w) (sq_nonneg _)
  rw [sum_sum_transition_sub_sq] at h
  linarith

/-- On a connected fiber only constants have zero energy. -/
theorem eq_of_energy_eq_zero (hconn : (D.fiberGraph b).Preconnected) {f : D.fiber b → ℝ}
    (hf : ∑ z, f z * (f z - (transition D b *ᵥ f) z) = 0) (z w : D.fiber b) : f z = f w := by
  have h0 := sum_sum_transition_sub_sq f
  rw [hf, mul_zero] at h0
  have hnn (z w : D.fiber b) : 0 ≤ transition D b z w * (f w - f z) ^ 2 :=
    mul_nonneg (transition_nonneg z w) (sq_nonneg _)
  have hadj (x y : D.fiber b) (h : (D.fiberGraph b).Adj x y) : f x = f y := by
    have h1 := (sum_eq_zero_iff_of_nonneg fun z _ => sum_nonneg fun w _ => hnn z w).1 h0 x
      (mem_univ x)
    have h2 := (sum_eq_zero_iff_of_nonneg fun w _ => hnn x w).1 h1 y (mem_univ y)
    rw [transition_of_adj h] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left (proposal_pos D).ne'
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)).symm
  obtain ⟨q⟩ := hconn z w
  induction q with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- The eigenvalue `1` has only constant eigenfunctions. -/
theorem eq_of_transition_mulVec_eq (hconn : (D.fiberGraph b).Preconnected) {f : D.fiber b → ℝ}
    (hf : transition D b *ᵥ f = f) (z w : D.fiber b) : f z = f w :=
  eq_of_energy_eq_zero hconn (by simp [hf]) z w

/-! ### The spectrum -/

/-- Half-laziness makes the quadratic form of `P` nonnegative: it is the average of `|f|²` and the
form of the stochastic matrix `2 P - 1`. -/
theorem sum_mul_transition_nonneg (f : D.fiber b → ℝ) :
    0 ≤ ∑ z, f z * (transition D b *ᵥ f) z := by
  classical
  -- `Q = 2 P - 1` is nonnegative, so `∑ Q z w (f z + f w)² ≥ 0`.
  have hQ : 0 ≤ ∑ z, ∑ w, (2 * transition D b z w - if z = w then 1 else 0) * (f w + f z) ^ 2 := by
    refine sum_nonneg fun z _ => sum_nonneg fun w _ => mul_nonneg ?_ (sq_nonneg _)
    split_ifs with h
    · subst h; linarith [transition_half_lazy z]
    · linarith [transition_nonneg z w]
  have h1 := sum_sum_transition_sub_sq f
  have h2 : ∑ z, ∑ w, (2 * transition D b z w - if z = w then 1 else 0) * (f w + f z) ^ 2 =
      2 * ∑ z, ∑ w, transition D b z w * (f w - f z) ^ 2 +
        8 * ∑ z, f z * (transition D b *ᵥ f) z - 4 * ∑ z, f z ^ 2 := by
    have h3 : ∑ z, f z ^ 2 = ∑ z, ∑ w, if z = w then f z ^ 2 else 0 := by simp
    rw [h3]
    simp only [mulVec, dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    split_ifs with h
    · subst h; ring
    · ring
  rw [h2, h1] at hQ
  simp only [mul_sub, sum_sub_distrib, ← sq] at hQ
  linarith

theorem transition_posSemidef : (transition D b).PosSemidef :=
  .of_dotProduct_mulVec_nonneg transition_isHermitian fun f => by
    simpa [dotProduct] using sum_mul_transition_nonneg f

variable [DecidableEq (D.fiber b)]

theorem one_sub_transition_posSemidef : (1 - transition D b).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (isHermitian_one.sub transition_isHermitian) fun f => by
    simpa [dotProduct, sub_mulVec] using sum_mul_sub_nonneg f

omit [Fintype (D.fiber b)] [DecidableEq (D.fiber b)] in
private theorem spectrum_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}
    (h0 : A.PosSemidef) (h1 : (algebraMap ℝ (Matrix ι ι ℝ) c - A).PosSemidef) :
    spectrum ℝ A ⊆ Set.Icc 0 c := by
  have key {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {u : ℝ} (hu : u ∈ spectrum ℝ B) : 0 ≤ u := by
    rw [hB.1.spectrum_real_eq_range_eigenvalues] at hu
    obtain ⟨i, rfl⟩ := hu
    exact hB.eigenvalues_nonneg i
  refine fun u hu => ⟨key h0 hu, sub_nonneg.1 (key h1 ?_)⟩
  rw [← spectrum.singleton_sub_eq]
  exact Set.sub_mem_sub rfl hu

/-- The spectrum of the half-lazy walk lies in `[0, 1]`. -/
theorem spectrum_transition_subset : spectrum ℝ (transition D b) ⊆ Set.Icc 0 1 :=
  spectrum_subset transition_posSemidef (by simpa using one_sub_transition_posSemidef)

/-- The spectrum of `L² (1 - P)` lies in `[0, L²]`. -/
theorem spectrum_scaled_subset (L : ℝ) :
    spectrum ℝ (L ^ 2 • (1 - transition D b)) ⊆ Set.Icc 0 (L ^ 2) := by
  refine spectrum_subset (one_sub_transition_posSemidef.smul (sq_nonneg L)) ?_
  rw [Algebra.algebraMap_eq_smul_one, ← smul_sub, sub_sub_cancel]
  exact transition_posSemidef.smul (sq_nonneg L)

theorem eigenvalues_mem_Icc (i : D.fiber b) :
    (transition_isHermitian (D := D) (b := b)).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 :=
  spectrum_transition_subset (D := D) (b := b)
    ((transition_isHermitian (D := D) (b := b)).spectrum_real_eq_range_eigenvalues ▸ Set.mem_range_self i)

/-- The same for the eigenvalues in decreasing order. -/
theorem eigenvalues₀_mem_Icc (i : Fin (Fintype.card (D.fiber b))) :
    (transition_isHermitian (D := D) (b := b)).eigenvalues₀ i ∈ Set.Icc (0 : ℝ) 1 := by
  have h := eigenvalues_mem_Icc (D := D) (b := b) (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  rwa [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h

/-! ### Two identities for the heat kernel -/

/-- `‖P^l h_z‖² = M P^{2l}(z, z)` before multiplication by `M`. -/
theorem sum_sq_transition_pow (l : ℕ) (z : D.fiber b) :
    ∑ y, (transition D b ^ l) z y ^ 2 = (transition D b ^ (2 * l)) z z := by
  rw [two_mul, pow_add, Matrix.mul_apply]
  exact sum_congr rfl fun y _ => by rw [sq, transition_pow_comm l y z]

/-- With `h_z = M 1_{z}`, `‖P^l h_z‖²_{2,μ} = M P^{2l}(z, z)`. -/
theorem norm_sq_transition_pow_density (l : ℕ) (z : D.fiber b) :
    (Fintype.card (D.fiber b) : ℝ)⁻¹ * ∑ y,
        ((transition D b ^ l) *ᵥ Pi.single z (Fintype.card (D.fiber b) : ℝ)) y ^ 2 =
      Fintype.card (D.fiber b) * (transition D b ^ (2 * l)) z z := by
  have hM : (Fintype.card (D.fiber b) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨z⟩).ne'
  rw [← sum_sq_transition_pow]
  simp only [mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_pow, ← sum_mul, transition_pow_comm l _ z]
  field_simp

omit [DecidableEq (D.fiber b)] in
/-- One step dissipates at least the energy. This uses that the spectrum is nonnegative. -/
theorem dissipation (f : D.fiber b → ℝ) :
    ∑ z, f z * (f z - (transition D b *ᵥ f) z) ≤
      ∑ z, f z ^ 2 - ∑ z, (transition D b *ᵥ f) z ^ 2 := by
  -- `P - P² = (1 - P) P (1 - P) + P (1 - P) P`.
  set P := transition D b with hP
  set g := P *ᵥ f with hg
  have hsa (u v : D.fiber b → ℝ) : ∑ z, u z * (P *ᵥ v) z = ∑ z, (P *ᵥ u) z * v z := by
    change u ⬝ᵥ P *ᵥ v = P *ᵥ u ⬝ᵥ v
    rw [dotProduct_mulVec, ← mulVec_transpose, transition_isSymm.eq]
  have h1 := sum_mul_transition_nonneg (D := D) (b := b) (f - g)
  have h2 := sum_mul_sub_nonneg (D := D) (b := b) g
  have h3 := hsa f g
  rw [← hP, mulVec_sub] at h1
  simp only [Pi.sub_apply, ← hg, sub_mul, mul_sub, sum_sub_distrib, ← hP, ← sq] at h1 h2 h3 ⊢
  linarith

omit [DecidableEq (D.fiber b)] in
/-- The walk contracts `L²`. -/
theorem sum_sq_transition_mulVec_le (f : D.fiber b → ℝ) :
    ∑ z, (transition D b *ᵥ f) z ^ 2 ≤ ∑ z, f z ^ 2 := by
  linarith [dissipation f, sum_mul_sub_nonneg f]

end Finite

end ReflectedFiber.Walk
