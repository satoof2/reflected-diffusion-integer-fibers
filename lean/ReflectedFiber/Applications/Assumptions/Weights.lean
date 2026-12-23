import ReflectedFiber.Applications.Assumptions.Slow
import ReflectedFiber.Applications.OrderCorollaries.Grid
import ReflectedFiber.Applications.RawWeights

/-!
# Vanishing weights and the growing binary cube

`paper/interval.tex`, "Changing the move list with the fiber" (last paragraph) and "A growing binary
cube". Both concern the boxes `x i + y i = a i - 1` with one exchange per pair.

* `pair_mulVec`: for arbitrary weights, the coordinate `x k` is itself a walk. It is the interval
  walk with added holding probability `1 - w k`, so its gap is `w k` times the gap of the interval
  (`gap_slowed`).
* Lost hypothesis 1: a positive lower bound on the weights. The fiber, the list and the uniform law
  are fixed, one proposal is one unit of time. `mix (1 / 4) ≥ c n ^ 2 / p` on a square
  (`skew_lower`), and no constants serve all positive weights (`no_uniform_weights`).
* Lost hypothesis 2: a fixed matrix. For the cube the width is `1` for every `q`, a bit flips with
  probability `1 / (4 q)`, and `mix (1 / 4) ≥ q` (`cube_lower`, `no_uniform_matrix`).
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open SingleFiber
open ReflectedFiber.Gaussian (fmMoves)
open ReflectedFiber.Test (segData segRhs segState segFiber)
open ReflectedFiber.OrderCorollaries (pairs gridData grid one_lt_card_grid card_grid width_grid)
open ReflectedFiber.DesignHeat (vec mat states states_apply mem_moves)
open FiberMix (Weights Kernel Moves)
open FiberMix.Grids (gridA gridMove gridMoves gridRHS gridA_mulVec)

variable {q : ℕ} (hq : 0 < q)

/-! ### The coordinates of a box -/

/-- The index of the variable `x k`. -/
def lo (k : Fin q) : Fin (q * 2) := (pairs q).symm (k, false)

/-- The index of the variable `y k`. -/
def hi (k : Fin q) : Fin (q * 2) := (pairs q).symm (k, true)

theorem forall_lo_hi {p : Fin (q * 2) → Prop} (h : ∀ k, p (lo k) ∧ p (hi k)) (l) : p l := by
  obtain ⟨⟨k, b⟩, rfl⟩ := (pairs q).symm.surjective l
  cases b
  · exact (h k).1
  · exact (h k).2

theorem exchange_mem (k : Fin q) : vec (pairs q) (gridMove q k) ∈ (fmMoves (gridData q hq)).val :=
  (mem_moves (gridMoves q hq) (pairs q) (Equiv.refl _)).2 ⟨_, mem_image_of_mem _ (mem_univ k), rfl⟩

/-- The exchange in the pair `k`. -/
def exchange (k : Fin q) : ↥(fmMoves (gridData q hq)).val := ⟨_, exchange_mem hq k⟩

theorem exchange_lo (k l : Fin q) : (exchange hq k).1 (lo l) = if l = k then 1 else 0 := by
  simp [exchange, DesignHeat.vec, lo, gridMove]

theorem exchange_hi (k l : Fin q) : (exchange hq k).1 (hi l) = if l = k then -1 else 0 := by
  simp [exchange, DesignHeat.vec, hi, gridMove]

theorem exchange_bijective : Function.Bijective (exchange hq) := by
  refine ⟨fun k l h => ?_, fun g => ?_⟩
  · have := congrFun (congrArg Subtype.val h) (lo k)
    rw [exchange_lo, exchange_lo] at this
    by_contra hne
    simp [hne] at this
  · obtain ⟨v, hv, hg⟩ := (mem_moves (gridMoves q hq) (pairs q) (Equiv.refl _)).1 g.2
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    exact ⟨k, Subtype.ext hg⟩

theorem sum_exchange (F : ↥(fmMoves (gridData q hq)).val → ℝ) : ∑ g, F g = ∑ k, F (exchange hq k) :=
  ((Equiv.ofBijective _ (exchange_bijective hq)).sum_comp F).symm

variable {a : Fin q → ℕ} {ha : ∀ i, 2 ≤ a i}

theorem lo_add_hi (x : (grid hq a ha).State) (k : Fin q) :
    x.1 (lo k) + x.1 (hi k) = (a k - 1 : ℕ) := by
  obtain ⟨y, rfl⟩ := (states (A := gridA q) (pairs q) (Equiv.refl _) (gridRHS a)).surjective x
  have h := congrFun y.2.2 k
  rw [gridA_mulVec] at h
  have e : ((a k - 1 : ℕ) : ℤ) = (a k : ℤ) - 1 := by
    have := ha k
    omega
  rw [states_apply, states_apply, lo, hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h, e]
  rfl

/-! ### One coordinate of a weighted walk -/

/-- The half-lazy walk on a box with weights `W`. -/
def boxWalk (a : Fin q → ℕ) (ha : ∀ i, 2 ≤ a i) (W : Weights (fmMoves (gridData q hq))) :
    Kernel (grid hq a ha).State :=
  ((grid hq a ha).slice (one_lt_card_grid hq a ha)).P_w W

theorem boxWalk_equal : boxWalk hq a ha (FiberMix.equalWeights _) = (grid hq a ha).kernelP :=
  kernelP_slice (one_lt_card_grid hq a ha)

theorem boxWalk_mulVec (W : Weights (fmMoves (gridData q hq))) (k : Fin q) (ψ : ℤ → ℝ)
    (hl : ψ (-1) = ψ 0) (hr : ψ ((a k - 1 : ℕ) + 1) = ψ (a k - 1 : ℕ)) (x : (grid hq a ha).State) :
    ((boxWalk hq a ha W).mat *ᵥ fun y => ψ (y.1 (lo k))) x = ψ (x.1 (lo k)) +
      W.w (exchange hq k) * (ψ (x.1 (lo k) + 1) + ψ (x.1 (lo k) - 1) - 2 * ψ (x.1 (lo k))) / 4 := by
  refine coordinate_walk ((grid hq a ha).slice (one_lt_card_grid hq a ha)) W (lo k) (hi k)
    (exchange hq k) (by simp [exchange_lo]) (by simp [exchange_hi]) (fun l => ?_) (fun g hg => ?_)
    (a k - 1) (fun x => lo_add_hi hq (ha := ha) x k) ψ hl hr x
  · revert l
    refine forall_lo_hi fun l => ⟨fun h1 _ => ?_, fun _ h2 => ?_⟩
    · rw [exchange_lo, ite_eq_right]
      rintro rfl
      exact h1 rfl
    · rw [exchange_hi, ite_eq_right]
      rintro rfl
      exact h2 rfl
  · obtain ⟨l, rfl⟩ := (exchange_bijective hq).2 g
    rw [exchange_lo, ite_eq_right]
    rintro rfl
    exact hg rfl

/-- The coordinate `x k` as a state of the interval. -/
def coord (k : Fin q) (x : (grid hq a ha).State) : (segFiber (a k - 1)).State :=
  segState (a k - 1) (x.1 (lo k)).toNat (by
    have h1 := lo_add_hi hq x k
    have h2 : 0 ≤ x.1 (hi k) := x.2.1 _
    omega)

theorem coord_val (k : Fin q) (x : (grid hq a ha).State) : (coord hq k x).1 0 = x.1 (lo k) := by
  have : 0 ≤ x.1 (lo k) := x.2.1 _
  simp only [coord, segState, cons_val_zero]
  omega

/-- **Projection.** On functions of `x k` the generator is `w k` times that of the interval. -/
theorem pair_mulVec (W : Weights (fmMoves (gridData q hq))) (k : Fin q)
    (φ : (segFiber (a k - 1)).State → ℝ) (x : (grid hq a ha).State) :
    ((boxWalk hq a ha W).mat *ᵥ fun y => φ (coord hq k y)) x = φ (coord hq k x) +
      W.w (exchange hq k) * (((segFiber (a k - 1)).P *ᵥ φ) (coord hq k x) - φ (coord hq k x)) := by
  obtain ⟨ψ, hl, hr, hψ⟩ := exists_extension φ
  have h1 := boxWalk_mulVec hq (ha := ha) W k ψ hl hr x
  have h2 := segment_mulVec (n := a k - 1) (by have := ha k; omega) ψ hl hr (coord hq k x)
  have e (y : (grid hq a ha).State) : φ (coord hq k y) = ψ (y.1 (lo k)) := by
    rw [hψ, coord_val]
  simp only [e]
  rw [h1, show φ = fun z => ψ (z.1 0) from funext hψ, h2, coord_val]
  ring

theorem coord_surjective (k : Fin q) : Function.Surjective (coord hq (ha := ha) k) := by
  intro z
  obtain ⟨i, hi', rfl⟩ := Test.exists_segState z
  let f : ∀ l, Fin (a l) := fun l => if h : l = k then ⟨i, by subst h; have := ha l; omega⟩
    else ⟨0, by have := ha l; omega⟩
  let x : (grid hq a ha).State :=
    states (pairs q) (Equiv.refl _) (gridRHS a) ((FiberMix.Grids.gridEquiv a).symm f)
  refine ⟨x, seg_ext ((coord_val hq k x).trans ?_)⟩
  change ((FiberMix.Grids.gridEquiv a).symm f).1 (pairs q (lo k)) = _
  simp [lo, f, segState]

/-- The walk of a single coordinate with proposal weight `p`. -/
def slowed (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Kernel (segFiber n).State :=
  lazier (segFiber n).kernelP p h0 h1

theorem weight_le_one (W : Weights (fmMoves (gridData q hq))) (g) : W.w g ≤ 1 :=
  W.total ▸ single_le_sum (fun g _ => W.nonneg g) (mem_univ g)

/-- The coordinate `x k` of the box walk is the interval walk with proposal weight `w k`. -/
theorem boxWalk_projects (W : Weights (fmMoves (gridData q hq))) (k : Fin q)
    (φ : (segFiber (a k - 1)).State → ℝ) (x : (grid hq a ha).State) :
    ((boxWalk hq a ha W).mat *ᵥ fun y => φ (coord hq k y)) x =
      ((slowed (a k - 1) (W.w (exchange hq k)) (W.nonneg _) (weight_le_one hq W _)).mat *ᵥ φ)
        (coord hq k x) := by
  rw [pair_mulVec, slowed, lazier_mulVec]
  change _ = _ + _ * (((segFiber (a k - 1)).P *ᵥ φ) _ - _)
  rfl

/-- The projected gap is `p` times the gap of the interval: the relaxation time is multiplied by
`1 / p`. -/
theorem gap_slowed (n : ℕ) [Nontrivial (segFiber n).State] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    FiberMix.gap (slowed n p h0 h1) = p * FiberMix.gap (segFiber n).kernelP :=
  gap_lazier _ h0 h1

/-- The threshold is reached if all weights are positive. -/
theorem boxWalk_reaches (W : Weights (fmMoves (gridData q hq))) (hW : ∀ g, 0 < W.w g) :
    ∃ t, (grid hq a ha).worstTV (boxWalk hq a ha W).mat t ≤ 1 / 4 := by
  obtain ⟨c, C, d₀, hc, -, -, h⟩ := RawWeights.fixed W hW
  have h1 := (h (grid hq a ha) (one_lt_card_grid hq a ha)).1.2.1.1
  have h2 : 0 < ((grid hq a ha).width : ℝ) :=
    Nat.cast_pos.2 ((width_pos_iff _).2 (one_lt_card_grid hq a ha))
  have h3 : (0 : ℝ) < (grid hq a ha).mixTime (boxWalk hq a ha W).mat (1 / 4) :=
    (by positivity : 0 < c * ((grid hq a ha).width : ℝ) ^ 2).trans_le h1
  by_contra hne
  have h4 : {t | (grid hq a ha).worstTV (boxWalk hq a ha W).mat t ≤ 1 / 4} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun t ht => hne ⟨t, ht⟩
  rw [mixTime, h4, Nat.sInf_empty, Nat.cast_zero] at h3
  exact lt_irrefl _ h3

/-- The slow coordinate alone gives a lower bound for the mixing time. -/
theorem boxWalk_lower (W : Weights (fmMoves (gridData q hq))) (hW : ∀ g, 0 < W.w g) (k : Fin q)
    [Nontrivial (segFiber (a k - 1)).State] :
    1 / (2 * (W.w (exchange hq k) * FiberMix.gap (segFiber (a k - 1)).kernelP)) ≤
      (grid hq a ha).mixTime (boxWalk hq a ha W).mat (1 / 4) := by
  obtain ⟨f, -, hv, -, he⟩ := FiberMix.gap_attained (segFiber (a k - 1)).kernelP
  have hf : f ≠ 0 := by
    rintro rfl
    simp [FiberMix.varSum, FiberMix.avg] at hv
  obtain ⟨hγ, hγ1⟩ := gap_kernelP_mem (segFiber (a k - 1))
  refine lower_of_eigen (grid hq a ha) (boxWalk hq a ha W) (φ := fun y => f (coord hq k y))
    (fun h => hf (funext fun z => ?_)) (mul_pos (hW _) hγ)
    ((mul_le_of_le_one_left hγ.le (weight_le_one hq W _)).trans hγ1) ?_ (boxWalk_reaches hq W hW)
  · obtain ⟨x, rfl⟩ := coord_surjective hq (ha := ha) k z
    exact congrFun h x
  · ext x
    rw [pair_mulVec]
    have h1 : ((segFiber (a k - 1)).P *ᵥ f) (coord hq k x) =
        FiberMix.lambda₂ (segFiber (a k - 1)).kernelP * f (coord hq k x) := congrFun he _
    rw [h1, FiberMix.gap, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### A product of two intervals with a vanishing weight -/

/-- The square `x i + y i = n`, `i = 0, 1`. -/
def square (n : ℕ) (hn : 0 < n) : SingleFiber (gridData 2 two_pos) :=
  grid two_pos (fun _ => n + 1) fun _ => Nat.succ_le_succ hn

theorem width_square (n : ℕ) (hn : 0 < n) : (square n hn).width = n :=
  (width_grid _ _ _).trans (sup_const univ_nonempty _)

theorem one_lt_card_square (n : ℕ) (hn : 0 < n) : 1 < (square n hn).card := one_lt_card_grid _ _ _

/-- The first coordinate is chosen with probability `p`, the second one with probability `1 - p`. -/
def skew (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Weights (fmMoves (gridData 2 two_pos)) where
  w g := if g.1 (lo 0) = 1 then p else 1 - p
  nonneg g := by split_ifs <;> linarith
  total := by
    rw [sum_exchange]
    simp [Fin.sum_univ_two, exchange_lo]

theorem skew_exchange (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (skew p h0 h1).w (exchange two_pos 0) = p := by simp [skew, exchange_lo]

theorem skew_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (g) : 0 < (skew p h0.le h1.le).w g := by
  unfold skew
  dsimp only
  split_ifs <;> linarith

/-- **Vanishing weights.** With weight `p` on one coordinate of the square with side `n` the walk
needs at least order `n ^ 2 / p` proposals. -/
theorem skew_lower : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n) (p : ℝ) (h0 : 0 < p) (h1 : p < 1),
    c * (n : ℝ) ^ 2 / p ≤ (square n hn).mixTime (((square n hn).slice
      (one_lt_card_square n hn)).P_w (skew p h0.le h1.le)).mat (1 / 4) := by
  obtain ⟨_, C, _, _, hC, _, h⟩ := UniformOrder.uniform_order segData
  refine ⟨1 / (2 * C), by positivity, fun n hn p h0 h1 => ?_⟩
  have : Nontrivial (segFiber ((fun _ : Fin 2 => n + 1) 0 - 1)).State := nontrivial_seg hn
  refine le_trans ?_ (boxWalk_lower two_pos (a := fun _ => n + 1)
    (ha := fun _ => Nat.succ_le_succ hn) _ (skew_pos h0 h1) 0)
  rw [skew_exchange]
  have hS := Test.segFiber_one_lt_card.2 hn
  have := nontrivial_seg hn
  have hγ := (gap_kernelP_mem (segFiber n)).1
  have h2 : FiberMix.gap (segFiber n).kernelP ≤ C * ((n : ℝ) ^ 2)⁻¹ := by
    have h3 := (h (segFiber n) hS).1.2
    rw [← gap_slice hS, kernelP_slice, Test.segFiber_width] at h3
    exact h3
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  change _ ≤ 1 / (2 * (p * FiberMix.gap (segFiber n).kernelP))
  generalize FiberMix.gap (segFiber n).kernelP = γ at h2 hγ ⊢
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h2
  rw [div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

/-- **No constants are uniform over all positive weights**, even for one matrix and one list. The
statement negated here is `RawWeights.fixed` with the constants chosen before the weights; it holds
under a common lower bound for the weights by `RawWeights.weighted`. -/
theorem no_uniform_weights : ¬ ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
    ∀ W : Weights (fmMoves (gridData 2 two_pos)), (∀ g, 0 < W.w g) →
      RawWeights.Both W c C d₀ := by
  rintro ⟨c, C, d₀, -, hC, -, h⟩
  have hp0 : 0 < 1 / (2 * C + 2) := by positivity
  have hp1 : 1 / (2 * C + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h1 := (h _ (skew_pos hp0 hp1) (square 1 one_pos) (one_lt_card_square 1 one_pos)).1.2.1.2
  have : Nontrivial (segFiber ((fun _ : Fin 2 => 2) 0 - 1)).State := nontrivial_seg one_pos
  have h2 := boxWalk_lower two_pos (a := fun _ => 2) (ha := fun _ => le_rfl) _ (skew_pos hp0 hp1) 0
  rw [skew_exchange] at h2
  rw [width_square, Nat.cast_one, one_pow, mul_one] at h1
  have h3 := h2.trans h1
  have := nontrivial_seg one_pos
  obtain ⟨hγ, hγ1⟩ := gap_kernelP_mem (segFiber 1)
  change 1 / (2 * (1 / (2 * C + 2) * FiberMix.gap (segFiber 1).kernelP)) ≤ C at h3
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : C * (2 * (1 / (2 * C + 2) * FiberMix.gap (segFiber 1).kernelP)) =
      C * (FiberMix.gap (segFiber 1).kernelP / (C + 1)) := by
    field_simp
  rw [h4, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h3
  nlinarith

/-! ### The growing cube -/

/-- The cube `x i + y i = 1`, `i < q`. -/
def cube (q : ℕ) (hq : 0 < q) : SingleFiber (gridData q hq) := grid hq (fun _ => 2) fun _ => le_rfl

theorem card_cube : (cube q hq).card = 2 ^ q := (card_grid _ _ _).trans (by simp)

/-- Every cube has width one. -/
theorem width_cube : (cube q hq).width = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact (width_grid _ _ _).trans (sup_const univ_nonempty _)

theorem s_gridData : (gridData q hq).s = q := by
  have h := Fintype.card_of_bijective (exchange_bijective hq)
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h.symm

theorem cube_bit (x : (cube q hq).State) (k : Fin q) : x.1 (lo k) = 0 ∨ x.1 (lo k) = 1 := by
  have h := lo_add_hi hq x k
  have h1 : 0 ≤ x.1 (lo k) := x.2.1 _
  have h2 : 0 ≤ x.1 (hi k) := x.2.1 _
  have h3 : ((2 - 1 : ℕ) : ℤ) = 1 := rfl
  rw [h3] at h
  omega

/-- Each proposal flips a particular bit with probability `1 / (4 q)`. -/
theorem cube_flip {x y : (cube q hq).State} (k : Fin q) (hk : x.1 (lo k) ≠ y.1 (lo k))
    (hl : ∀ l ≠ k, x.1 (lo l) = y.1 (lo l)) : (cube q hq).P x y = 1 / (4 * (q : ℝ)) := by
  have key (z w : (cube q hq).State) (hz : z.1 (lo k) = 0) (hw : w.1 (lo k) = 1)
      (hzw : ∀ l ≠ k, z.1 (lo l) = w.1 (lo l)) : w.1 - z.1 = (exchange hq k).1 := by
    funext i
    revert i
    refine forall_lo_hi fun l => ?_
    have h1 := lo_add_hi hq z l
    have h2 := lo_add_hi hq w l
    rw [exchange_lo, exchange_hi, Pi.sub_apply, Pi.sub_apply]
    by_cases hlk : l = k
    · subst hlk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      constructor <;> omega
    · have := hzw l hlk
      rw [ite_eq_right hlk, ite_eq_right hlk]
      constructor <;> omega
  have hadj : (cube q hq).graph.Adj x y := by
    rcases cube_bit hq x k with h1 | h1 <;> rcases cube_bit hq y k with h2 | h2
    · exact (hk (h1.trans h2.symm)).elim
    · exact .inl ((key x y h1 h2 hl).symm ▸ exchange_mem hq k)
    · exact .inr ((key y x h2 h1 fun l h => (hl l h).symm).symm ▸ exchange_mem hq k)
    · exact (hk (h1.trans h2.symm)).elim
  exact (MoveData.P_of_adj hadj).trans (by rw [s_gridData])

/-- The sign of one bit. -/
def bitSign (k : Fin q) (x : (cube q hq).State) : ℝ := if x.1 (lo k) ≤ 0 then 1 else -1

/-- The sign of a bit is an eigenfunction with eigenvalue `1 - 1 / (2 q)`. -/
theorem cube_eigen (k : Fin q) :
    (cube q hq).P *ᵥ bitSign hq k = (1 - 1 / (2 * (q : ℝ))) • bitSign hq k := by
  ext x
  have h := boxWalk_mulVec hq (a := fun _ => 2) (ha := fun _ => le_rfl) (FiberMix.equalWeights _) k
    (fun t => if t ≤ 0 then 1 else -1) (by norm_num) (by norm_num) x
  rw [boxWalk_equal] at h
  have hw : (FiberMix.equalWeights (fmMoves (gridData q hq))).w (exchange hq k) = 1 / (q : ℝ) :=
    congrArg (fun s : ℕ => 1 / (s : ℝ)) (s_gridData hq)
  rw [hw] at h
  refine Eq.trans h ?_
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [Pi.smul_apply, bitSign, smul_eq_mul]
  rcases cube_bit hq x k with h1 | h1 <;> rw [h1] <;> norm_num <;> field_simp <;> ring

/-- **A cube needs at least `q` proposals, although its width is one.** -/
theorem cube_lower : (q : ℝ) ≤ (cube q hq).mixTime (cube q hq).P (1 / 4) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨t, ht⟩ := (cube q hq).exists_hit_P (by norm_num : (0 : ℝ) < 1 / 4)
  have h := lower_of_eigen (cube q hq) (cube q hq).kernelP (φ := bitSign hq ⟨0, hq⟩)
    (δ := 1 / (2 * (q : ℝ))) (fun h => ?_) (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) (cube_eigen hq _) ((hit_iff _).1 ht).1
  · refine Eq.trans_le ?_ h
    field_simp
  · have h1 := congrFun h (Classical.arbitrary _)
    unfold bitSign at h1
    split_ifs at h1 <;> norm_num at h1

/-- **No constant serves all matrices**: the width stays one while the mixing time is unbounded. -/
theorem no_uniform_matrix : ¬ ∃ C : ℝ, ∀ (q : ℕ) (hq : 0 < q),
    ((cube q hq).mixTime (cube q hq).P (1 / 4) : ℝ) ≤ C * ((cube q hq).width : ℝ) ^ 2 := by
  rintro ⟨C, h⟩
  obtain ⟨q, hq⟩ := exists_nat_gt C
  have h1 := h (q + 1) q.succ_pos
  have h2 := cube_lower q.succ_pos
  rw [width_cube, Nat.cast_one, one_pow, mul_one] at h1
  push_cast at h2
  linarith

end ReflectedFiber.Assumptions
