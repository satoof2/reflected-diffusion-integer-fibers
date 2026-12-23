import ReflectedFiber.Applications.UnitMargins.Labels

/-!
# The graph equation and the speed

`paper/transport.tex`, "The uncorrected sum" and "The graph equation". Put `K = M N`, and let `q` be
the function on the labels with `q (i, j) = A i j` and `q * = 0` at the intersection.

* `source_eq`: `q` is the sum of the pairings over the allowed oriented moves.
* `graphOp_eq`: `G q = (2 K + 1) q`, including the equation at the intersection. Hence
  `f = q / (2 K + 1)` solves `G f = q` (`graph_equation`).
* `cellCost_pot`: the cost of the potential `c q`. The value `c = 0` is the uncorrected sum.
* `effective_unit`: the effective matrix of Theorem A is `unitSpeed M N` times the identity.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.UnitMargins

open Finset ThinMargins ThinMargins.ThinMarginData FiniteCells
open scoped RealInnerProductSpace

/-! ### Finite sums -/

section Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

theorem pair_sum (a b : J → ℝ) (ha : ∑ j, a j = 0) :
    ∑ j₁, ∑ j₂, (a j₂ - a j₁) * (b j₂ - b j₁) = 2 * Fintype.card J * ∑ j, a j * b j := by
  have h (j₁ j₂ : J) : (a j₂ - a j₁) * (b j₂ - b j₁) =
      a j₂ * b j₂ - a j₂ * b j₁ - a j₁ * b j₂ + a j₁ * b j₁ := by ring
  have e1 : ∑ _j₁ : J, ∑ j₂, a j₂ * b j₂ = Fintype.card J * ∑ j, a j * b j := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  have e2 : ∑ j₁, ∑ _j₂ : J, a j₁ * b j₁ = Fintype.card J * ∑ j, a j * b j := by
    rw [sum_comm, e1]
  have e3 : ∑ j₁, ∑ j₂, a j₂ * b j₁ = 0 :=
    sum_eq_zero fun j₁ _ => by rw [← sum_mul, ha, zero_mul]
  have e4 : ∑ j₁, ∑ j₂, a j₁ * b j₂ = 0 := by rw [sum_comm, e3]
  simp only [h, sum_add_distrib, sum_sub_distrib, e1, e2, e3, e4]
  ring

/-- Rectangles with one bounded margin, tested against a potential. The uncorrected pairing drops
out because the column sums vanish. -/
theorem row_grad (A φ : I → J → ℝ) (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0)
    (a c : ℝ) :
    1 / 2 * ∑ j₁, ∑ j₂, ∑ i, ∑ i', (a * (A i j₁ - A i j₂) + c * (A i' j₂ - A i' j₁)) *
        (φ i' j₂ - φ i' j₁) =
      c * (Fintype.card I * Fintype.card J) * ∑ i, ∑ j, A i j * φ i j := by
  have h1 (j₁ j₂ : J) : ∑ i, ∑ i', (a * (A i j₁ - A i j₂) + c * (A i' j₂ - A i' j₁)) *
      (φ i' j₂ - φ i' j₁) =
      Fintype.card I * c * ∑ i', (A i' j₂ - A i' j₁) * (φ i' j₂ - φ i' j₁) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, hc, hc]
    simp
    ring
  simp only [h1, ← mul_sum]
  have h2 : ∑ j₁, ∑ j₂, ∑ i', (A i' j₂ - A i' j₁) * (φ i' j₂ - φ i' j₁) =
      2 * Fintype.card J * ∑ i, ∑ j, A i j * φ i j := by
    rw [mul_sum]
    simp only [← fun i => pair_sum (A i) (φ i) (hr i)]
    rw [sum_congr rfl fun j₁ _ => sum_comm, sum_comm]
  rw [h2]
  ring

/-- The squares over rectangles with one bounded margin. -/
theorem row_sq (A : I → J → ℝ) (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0) (c : ℝ) :
    1 / 2 * ∑ j₁, ∑ j₂, ∑ i, ∑ i', ((A i j₁ - A i j₂) + c * (A i' j₂ - A i' j₁)) ^ 2 =
      (1 + c ^ 2) * (Fintype.card I * Fintype.card J) * ∑ i, ∑ j, A i j ^ 2 := by
  have h1 := row_grad A A hr hc 1 c
  have h2 := row_grad A A hr hc c 1
  have h3 (j₁ j₂ : J) : ∑ i, ∑ i', ((A i j₁ - A i j₂) + c * (A i' j₂ - A i' j₁)) ^ 2 =
      c * (∑ i, ∑ i', (1 * (A i j₁ - A i j₂) + c * (A i' j₂ - A i' j₁)) * (A i' j₂ - A i' j₁)) +
      ∑ i, ∑ i', (c * (A i j₁ - A i j₂) + 1 * (A i' j₂ - A i' j₁)) * (A i' j₂ - A i' j₁) := by
    rw [sum_comm (f := fun i i' => (c * (A i j₁ - A i j₂) + 1 * (A i' j₂ - A i' j₁)) *
      (A i' j₂ - A i' j₁)), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i' _ => by ring
  simp only [h3, sum_add_distrib, ← mul_sum, mul_add]
  rw [mul_left_comm, h1, h2]
  simp only [← sq]
  ring

end Matrix

/-! ### The potential -/

variable {M N r s : ℕ}

/-- The function `q`: the entry of `A` at the two units, and `0` at the intersection. -/
def val (v : E ((M + 1) * (N + 1))) : Option (Fin M × Fin N) → ℝ
  | none => 0
  | some p => entry v p.1 p.2

/-- The function `c q` on `H → ℤ`. -/
def pot (v : E ((M + 1) * (N + 1))) (c : ℝ) (y : thinH M (M + 1) N (N + 1) → ℤ) : ℝ :=
  ∑ t, if label t = y then c * val v t else 0

@[simp] theorem pot_label (v : E ((M + 1) * (N + 1))) (c : ℝ) (t : Option (Fin M × Fin N)) :
    pot v c (label t) = c * val v t := by
  simp [pot, label_injective.eq_iff]

variable {v : E ((M + 1) * (N + 1))}

theorem blockZero_mono {R S r' s' : ℕ} (h : r ≤ r') (h' : s ≤ s') :
    blockZeroSubspace r R s S ≤ blockZeroSubspace r' R s' S := fun _ hx =>
  ⟨fun i j hij => hx.1 i j fun hh => hij ⟨hh.1.trans_le h, hh.2.trans_le h'⟩, hx.2⟩

section Vector

variable (hv : v ∈ blockZeroSubspace M (M + 1) N (N + 1))

include hv

theorem last_row (b : Fin (N + 1)) : v (cellEquiv (M + 1) (N + 1) (Fin.last M, b)) = 0 :=
  hv.1 _ _ (by simp)

theorem last_col (a : Fin (M + 1)) : v (cellEquiv (M + 1) (N + 1) (a, Fin.last N)) = 0 :=
  hv.1 _ _ (by simp)

theorem entry_row (i : Fin M) : ∑ j, entry v i j = 0 := by
  have h := hv.2.1 i.castSucc
  rwa [Fin.sum_univ_castSucc, last_col hv, add_zero] at h

theorem entry_col (j : Fin N) : ∑ i, entry v i j = 0 := by
  have h := hv.2.2 j.castSucc
  rwa [Fin.sum_univ_castSucc, last_row hv, add_zero] at h

theorem norm_sq_entry : ‖v‖ ^ 2 = ∑ i, ∑ j, entry v i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← (cellEquiv (M + 1) (N + 1)).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (n := N), last_row hv, last_col hv]
  simp [entry]

variable (hR : 2 ≤ M + 1) (hS : 2 ≤ N + 1)

/-- The current of the pair `(a A, c q)` tested against an arbitrary function on the labels. -/
theorem gradPair_pot (a c : ℝ) (φ : (thinH M (M + 1) N (N + 1) → ℤ) → ℝ) :
    gradPair (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label)
        (a • v) (pot v c) φ =
      ((2 * (M * N : ℝ) + 1) * c - a) * ∑ i, ∑ j, entry v i j * φ (label (some (i, j))) := by
  have h := sum_moves (v := v)
    (w := fun y y' d => (a * d + pot v c y' - pot v c y) * (φ y' - φ y))
    (fun y => by ring) (fun y y' d => by ring) (last_row hv) (last_col hv) hR hS
  have h1 : gradPair (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1))
      (univ.image label) (a • v) (pot v c) φ =
      ∑ g ∈ (tableMoveData (M + 1) (N + 1) hR hS).moves, moveSum (fun y y' d =>
        (a * d + pot v c y' - pot v c y) * (φ y' - φ y)) v g := by
    refine sum_congr rfl fun g _ => sum_congr rfl fun y _ => ?_
    rw [incr, real_inner_smul_left]
  rw [h1, h]
  simp only [pot_label, val, sub_self, mul_zero, sum_const_zero, zero_add]
  have h2 := row_grad (entry v) (fun i j => φ (label (some (i, j)))) (entry_row hv) (entry_col hv)
    a c
  have h3 := row_grad (fun j i => entry v i j) (fun j i => φ (label (some (i, j)))) (entry_col hv)
    (entry_row hv) a c
  have h4 : ∑ i, ∑ j₁, ∑ j₂, ∑ i', (a * (entry v i j₁ - entry v i j₂) + c * entry v i' j₂ -
        c * entry v i' j₁) * (φ (label (some (i', j₂))) - φ (label (some (i', j₁)))) =
      ∑ j₁, ∑ j₂, ∑ i, ∑ i', (a * (entry v i j₁ - entry v i j₂) +
        c * (entry v i' j₂ - entry v i' j₁)) *
          (φ (label (some (i', j₂))) - φ (label (some (i', j₁)))) := by
    rw [sum_comm]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j₂ _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
  have h5 : ∑ i, ∑ j, (a * entry v i j - c * entry v i j) *
        (φ (label none) - φ (label (some (i, j)))) =
      -(a - c) * ∑ i, ∑ j, entry v i j * φ (label (some (i, j))) := by
    have (i : Fin M) (j : Fin N) : (a * entry v i j - c * entry v i j) *
        (φ (label none) - φ (label (some (i, j)))) = (a - c) * φ (label none) * entry v i j -
          (a - c) * (entry v i j * φ (label (some (i, j)))) := by ring
    simp only [this, sum_sub_distrib, ← mul_sum, entry_row hv, mul_zero, sum_const_zero]
    ring
  have h6 : ∑ j, ∑ i, entry v i j * φ (label (some (i, j))) =
      ∑ i, ∑ j, entry v i j * φ (label (some (i, j))) := sum_comm
  simp only [add_zero, add_sub_assoc, ← mul_sub] at h4 h5 ⊢
  rw [h4, h2, h5]
  simp only [Fintype.card_fin] at h3 ⊢
  rw [h3, h6]
  ring

/-- **The cost of the potential `c q`.** Free rectangles contribute `K (K + 1)`, rectangles using one
bounded margin `K (1 + c²)` for each side, and the links to the intersection `(1 - c)²`. -/
theorem cellCost_pot (c : ℝ) :
    (tableMoveData (M + 1) (N + 1) hR hS).cellCost (thinH M (M + 1) N (N + 1)) (univ.image label)
        v (pot v c) =
      ((M * N : ℝ) * (M * N + 1) + 2 * (M * N) * (1 + c ^ 2) + (1 - c) ^ 2) * ‖v‖ ^ 2 := by
  have h := sum_moves (v := v) (w := fun y y' d => (d + pot v c y' - pot v c y) ^ 2)
    (fun y => by ring) (fun y y' d => by ring) (last_row hv) (last_col hv) hR hS
  have h1 : (tableMoveData (M + 1) (N + 1) hR hS).cellCost (thinH M (M + 1) N (N + 1))
      (univ.image label) v (pot v c) =
      ∑ g ∈ (tableMoveData (M + 1) (N + 1) hR hS).moves, moveSum (fun y y' d =>
        (d + pot v c y' - pot v c y) ^ 2) v g := rfl
  rw [h1, h, norm_sq_entry hv]
  simp only [pot_label, val, add_sub_cancel_right, sum_const, card_univ, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have h0 := freeSpeed 1 (entry v) (entry_row hv) (entry_col hv)
  have h2 := row_sq (entry v) (entry_row hv) (entry_col hv) c
  have h3 := row_sq (fun j i => entry v i j) (entry_col hv) (entry_row hv) c
  have h4 : ∑ i, ∑ j₁, ∑ j₂, ∑ i', (entry v i j₁ - entry v i j₂ + c * entry v i' j₂ -
        c * entry v i' j₁) ^ 2 =
      ∑ j₁, ∑ j₂, ∑ i, ∑ i', (entry v i j₁ - entry v i j₂ +
        c * (entry v i' j₂ - entry v i' j₁)) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j₁ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j₂ _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => by ring
  have h5 : ∑ i, ∑ j, (entry v i j + c * 0 - c * entry v i j) ^ 2 =
      (1 - c) ^ 2 * ∑ i, ∑ j, entry v i j ^ 2 := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h6 : ∑ j, ∑ i, entry v i j ^ 2 = ∑ i, ∑ j, entry v i j ^ 2 := sum_comm
  rw [h4, h2, h5]
  simp only [add_sub_assoc, ← mul_sub, ← mul_sum]
  simp only [Fintype.card_fin, h6] at h0 h3 ⊢
  rw [h3]
  push_cast
  linear_combination ((M * N : ℝ) + 1) * h0

end Vector

/-! ### The graph equation -/

section GraphEquation

variable {m n : ℕ} (D : MoveData m n) (H : Finset (Fin n)) (Y : Finset (H → ℤ))

/-- `G f (y) = ∑ (f y - f (y + m_H))` over the oriented moves `m = ± g` allowed at `y`. -/
def graphOp (f : (H → ℤ) → ℝ) (y : H → ℤ) : ℝ :=
  ∑ g ∈ D.moves, ((if y + restr H g ∈ Y then f y - f (y + restr H g) else 0) +
    if y - restr H g ∈ Y then f y - f (y - restr H g) else 0)

/-- `∑ ⟪l, m⟫` over the oriented moves `m = ± g` allowed at `y`. -/
def source (l : E n) (y : H → ℤ) : ℝ :=
  ∑ g ∈ D.moves, ((if y + restr H g ∈ Y then ⟪l, toE g⟫ else 0) +
    if y - restr H g ∈ Y then -⟪l, toE g⟫ else 0)

/-- The current tested against the indicator of a label is the residual of the graph equation. -/
theorem gradPair_indicator (l : E n) (f : (H → ℤ) → ℝ) {y₀ : H → ℤ} (h0 : y₀ ∈ Y) :
    gradPair D H Y l f (fun y => if y = y₀ then 1 else 0) =
      graphOp D H Y f y₀ - source D H Y l y₀ := by
  rw [gradPair, graphOp, source, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, incr]
  have h1 : ∑ y ∈ Y with y + restr H g ∈ Y, (if y = y₀ then
      ⟪l, toE g⟫ + f (y + restr H g) - f y else 0) =
      if y₀ + restr H g ∈ Y then ⟪l, toE g⟫ + f (y₀ + restr H g) - f y₀ else 0 := by
    rw [sum_ite_eq']
    simp [h0]
  have h2 : ∑ y ∈ Y with y + restr H g ∈ Y, (if y + restr H g = y₀ then
      ⟪l, toE g⟫ + f (y + restr H g) - f y else 0) =
      if y₀ - restr H g ∈ Y then ⟪l, toE g⟫ + f y₀ - f (y₀ - restr H g) else 0 := by
    simp only [← eq_sub_iff_add_eq]
    rw [sum_ite_eq']
    simp [h0]
  rw [h1, h2]
  split_ifs <;> ring

variable (hv : v ∈ blockZeroSubspace M (M + 1) N (N + 1)) (hR : 2 ≤ M + 1) (hS : 2 ≤ N + 1)

private theorem sum_indicator (t : Option (Fin M × Fin N)) :
    ∑ i, ∑ j, entry v i j * (if label (some (i, j)) = label t then (1 : ℝ) else 0) = val v t := by
  simp only [label_injective.eq_iff, mul_ite, mul_one, mul_zero]
  cases t with
  | none => simp [val]
  | some p =>
    obtain ⟨a, b⟩ := p
    simp [val, Prod.mk.injEq, ite_and]

include hv

private theorem residual (a c : ℝ) (t : Option (Fin M × Fin N)) :
    graphOp (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label)
        (pot v c) (label t) -
      source (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label)
        (a • v) (label t) = ((2 * (M * N : ℝ) + 1) * c - a) * val v t := by
  rw [← gradPair_indicator _ _ _ _ _ (mem_image_of_mem _ (mem_univ t)), gradPair_pot hv, sum_indicator]

/-- The right-hand side of the normal equation: `q (i, j) = A i j` and `q * = 0`. -/
theorem source_eq (t : Option (Fin M × Fin N)) :
    source (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label) v
      (label t) = val v t := by
  have h := residual hv hR hS 1 0 t
  have h0 : graphOp (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1))
      (univ.image label) (pot v 0) (label t) = 0 := by simp [graphOp, pot]
  rw [h0, one_smul] at h
  linarith

/-- **The graph equation.** `G (c q) = (2 K + 1) c q` at every label, the intersection included. -/
theorem graphOp_eq (c : ℝ) (t : Option (Fin M × Fin N)) :
    graphOp (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label)
      (pot v c) (label t) = (2 * (M * N : ℝ) + 1) * pot v c (label t) := by
  have h := residual hv hR hS 0 c t
  have h0 : source (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1))
      (univ.image label) ((0 : ℝ) • v) (label t) = 0 := by simp [source]
  rw [h0] at h
  rw [pot_label]
  linarith

/-- `f = q / (2 K + 1)` solves the normal equation `G f = q`. -/
theorem graph_equation (t : Option (Fin M × Fin N)) :
    graphOp (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label)
      (pot v (1 / (2 * (M * N : ℝ) + 1))) (label t) =
    source (tableMoveData (M + 1) (N + 1) hR hS) (thinH M (M + 1) N (N + 1)) (univ.image label) v
      (label t) := by
  rw [graphOp_eq hv, source_eq hv, pot_label, ← mul_assoc, mul_one_div_cancel (by positivity),
    one_mul]

end GraphEquation

/-- A conserved current minimizes the cost over all potentials with the same covector. -/
theorem cellCost_le {m n : ℕ} {D : MoveData m n} {H : Finset (Fin n)} {Y : Finset (H → ℤ)}
    {l : E n} {f : (H → ℤ) → ℝ} (h : ∀ φ, gradPair D H Y l f φ = 0) (f' : (H → ℤ) → ℝ) :
    D.cellCost H Y l f ≤ D.cellCost H Y l f' := by
  have h3 := cellCost_add D H Y l f 0 (f' - f) 1
  rw [cross_eq, h, inner_zero_left, smul_zero, add_zero, one_smul, add_sub_cancel] at h3
  linarith [cellCost_nonneg' D H Y 0 (f' - f)]

/-! ### The effective matrix -/

/-- The speed with `M` free rows, `N` free columns and one unit margin on each side. -/
def unitSpeed (M N : ℕ) : ℝ := (2 * (M * N) + 5) / ((M + 1) * (N + 1) * (2 * (M * N) + 1))

/-- `D = p K (2 K + 5) / (2 K + 1)` with `p = 1 / (R (R - 1) S (S - 1))`. -/
theorem unitSpeed_eq (hM : 0 < M) (hN : 0 < N) (hR : 2 ≤ M + 1) (hS : 2 ≤ N + 1) :
    unitSpeed M N = (tableMoveData (M + 1) (N + 1) hR hS).prob *
      ((M * N : ℝ) * (2 * (M * N) + 5) / (2 * (M * N) + 1)) := by
  have h1 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [tableMoveData_prob, unitSpeed]
  push_cast
  rw [add_sub_cancel_right, add_sub_cancel_right]
  field_simp

/-- The uncorrected coefficient `K + (2 K + 1) / Z`, `Z = K + 1`, minus the correction
`1 / (Z (2 K + 1))`. -/
theorem unitSpeed_correction :
    (M * N : ℝ) * (2 * (M * N) + 5) / (2 * (M * N) + 1) =
      M * N + (2 * (M * N) + 1) / (M * N + 1) - 1 / ((M * N + 1) * (2 * (M * N) + 1)) := by
  have h : (0 : ℝ) ≤ M * N := by positivity
  field_simp
  ring

variable (d : ThinMarginData r M (M + 1) s N (N + 1)) (h1 : d.rowBound (Fin.last M) = 1)
  (h2 : d.colBound (Fin.last N) = 1)

include d in
theorem free_pos : 0 < M ∧ 0 < N :=
  ⟨by have := d.hr; have := d.hrM; omega, by have := d.hs; have := d.hsN; omega⟩

include h1 h2 in
/-- **The minimum in Theorem A**, attained at the covector `λ = A` and the potential
`q / (2 K + 1)`. -/
theorem isLeast_unit (v : d.tailScalingLimit.V) :
    IsLeast (d.moveData.cellValues d.tailScalingLimit.V d.tailBoundedLabels.H
      d.tailBoundedLabels.Y v) (unitSpeed M N * ‖(v : E ((M + 1) * (N + 1)))‖ ^ 2) := by
  obtain ⟨hM, hN⟩ := free_pos d
  have hv : (v : E ((M + 1) * (N + 1))) ∈ blockZeroSubspace M (M + 1) N (N + 1) :=
    blockZero_mono d.hrM d.hsN (d.tailScalingLimit_V_eq ▸ v.2)
  obtain ⟨C, hC⟩ := Cell.exists_isEffective d.tailScalingLimit d.tailBoundedLabels
  obtain ⟨f, hf⟩ := d.exists_minimizer_covector_self hC v
  set c : ℝ := 1 / (2 * (M * N : ℝ) + 1) with hc
  have hY : d.tailBoundedLabels.Y = univ.image label := thinY_eq d h1 h2
  have hcard : #d.tailBoundedLabels.Y = M * N + 1 := card_thinY d h1 h2
  have hcost : d.moveData.cellCost d.tailBoundedLabels.H d.tailBoundedLabels.Y v (pot v c) =
      ((M * N : ℝ) * (M * N + 1) + 2 * (M * N) * (1 + c ^ 2) + (1 - c) ^ 2) *
        ‖(v : E ((M + 1) * (N + 1)))‖ ^ 2 := by
    rw [hY]; exact cellCost_pot hv d.hR d.hS c
  have hgrad (φ) : gradPair d.moveData d.tailBoundedLabels.H d.tailBoundedLabels.Y v (pot v c) φ
      = 0 := by
    have h := gradPair_pot hv d.hR d.hS 1 c φ
    rw [hc, mul_one_div_cancel (by positivity), sub_self, zero_mul, one_smul] at h
    rw [hY]; exact h
  have hval : unitSpeed M N * ‖(v : E ((M + 1) * (N + 1)))‖ ^ 2 =
      d.moveData.prob / #d.tailBoundedLabels.Y *
        d.moveData.cellCost d.tailBoundedLabels.H d.tailBoundedLabels.Y v (pot v c) := by
    have h3 := unitSpeed_eq hM hN d.hR d.hS
    rw [hcost, hcard, h3, unitSpeed_correction, hc]
    change (tableMoveData (M + 1) (N + 1) d.hR d.hS).prob * _ * _ =
      (tableMoveData (M + 1) (N + 1) d.hR d.hS).prob / _ * _
    push_cast
    field_simp
    ring
  rw [hval]
  refine ⟨⟨v, pot v c, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v, rfl⟩,
    fun x hx => le_trans ?_ (hf.2 hx)⟩
  exact mul_le_mul_of_nonneg_left (cellCost_le hgrad f)
    (div_nonneg d.moveData.prob_pos.le (Nat.cast_nonneg _))

include h1 h2 in
/-- **The speed with a unit margin on each side** (`paper/transport.tex`, "The graph equation"). -/
theorem effective_unit {C : d.tailScalingLimit.V →L[ℝ] d.tailScalingLimit.V}
    (hC : IsEffective d.tailScalingLimit d.tailBoundedLabels C) :
    C = unitSpeed M N • ContinuousLinearMap.id ℝ d.tailScalingLimit.V := by
  obtain ⟨D, -, hq, hD⟩ := effective_isotropic d hC
  obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot d.tailScalingLimit.V_ne_bot
  have h3 := (hC.formula ⟨v, hv⟩).unique (isLeast_unit d h1 h2 ⟨v, hv⟩)
  rw [hq] at h3
  rw [hD, mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0)) h3]

end ReflectedFiber.UnitMargins
