import ReflectedFiber.Applications.UniformOrder
import FiberMix.OA
import FiberMix.Two

/-!
# Balanced binary designs: lattice, cosets, connectivity, width, and mixing time

Covers:
* `paper/families.tex` Ch. 13 (`th:oa`, contrast coding, free dimension, `k = 2, 3, 4` comparison,
  eight-run check, and general `k ≥ 3` dilation).
* `paper/benchmarks.tex` Ch. 43 (three-factor comparison, five free characters, integral and
  half-integral lattice cosets, boundary function `h`, exact extrema, twenty quartic directions,
  nonnegativity-preserving reduction on both cosets).
* `paper/interval.tex` Ch. 46 §"A lattice check for balanced designs" (box characterization and
  small-fiber checks for `λ = 0, 1, 2, 3`).

Mixing time bounds are transported from `ReflectedFiber.UniformOrder.uniform_order`
to the original count coordinates `Design 4 λ = FiberMix.State (balanceMatrix 4) (balanceRhs 4 λ)`.
-/

noncomputable section

namespace ReflectedFiber.DesignLattice

open Finset FiberMix FiberMix.Walsh

/-! ## 1. Transport of `UniformOrder.uniform_order` -/

section Transport

private theorem fin_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Moves A) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ T : Slice A B, Times T.P (T.D : ℝ) a b d₀ := by
  obtain ⟨a, b, d₀, ha, hb, hd₀, h⟩ := UniformOrder.uniform_order (MoveData.ofMoves A B)
  refine ⟨a, b, d₀, ha, hb, hd₀, fun T => ?_⟩
  let S := SingleFiber.ofSlice (D := MoveData.ofMoves A B) T
  have hS : 1 < S.card := SingleFiber.one_lt_card_ofSlice (D := MoveData.ofMoves A B) T
  have hslice : S.slice hS = T :=
    (SingleFiber.sliceEquiv (D := MoveData.ofMoves A B)).right_inv T
  have hD : (S.width : ℝ) = (T.D : ℝ) := by
    rw [← SingleFiber.width_slice (S := S) hS]
    exact congrArg (fun X : Slice A B => (X.D : ℝ)) hslice
  refine ⟨?_, fun hge ε hε0 hεq => ?_⟩
  · refine ⟨_, (S.hit_slice_P hS (by norm_num : (0 : ℝ) < 1 / 4)).2 rfl, ?_⟩
    simpa [hD] using (h S hS).2.1
  · refine ⟨_, (S.hit_slice_P hS hε0).2 rfl, ?_⟩
    rw [← hD] at hge ⊢
    exact (h S hS).2.2 hge ε hε0 hεq

variable {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ}
  (B : Moves A) {m n : ℕ} (e : Fin n ≃ X) (f : Fin m ≃ Y)

private def vec (v : X → ℤ) : Fin n → ℤ := v ∘ e

omit [Fintype X] in
private theorem inj : Function.Injective (vec e) :=
  fun _ _ h => funext (e.surjective.forall.mpr (congrFun h))

private def mat (A : Matrix Y X ℤ) := A.submatrix f e

omit [Fintype Y] in
private theorem mul (v : X → ℤ) :
    (mat e f A).mulVec (vec e v) = vec f (A.mulVec v) := by
  funext i
  exact e.sum_comp (fun j => A (f i) j * v j)

private def moves : Moves (mat e f A) := by
  classical
  refine ⟨B.val.image (vec e), B.property.1.image _, ?_⟩
  intro g hg
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
  obtain ⟨hn, hk, hs⟩ := B.property.2 v hv
  refine ⟨fun h => hn (inj e (a₂ := 0) h), by rw [mul, hk]; rfl, ?_⟩
  intro h
  obtain ⟨w, hw, he⟩ := mem_image.mp h
  exact hs ((show w = -v from inj e he) ▸ hw)

private def states (b : Y → ℤ) : State A b ≃ State (mat e f A) (vec f b) :=
  Equiv.ofBijective (fun x => ⟨vec e x.val, fun i => x.property.1 (e i),
    by rw [mul, x.property.2]⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (inj e (congrArg Subtype.val h))
    · intro y
      have hy : vec e (y.val ∘ e.symm) = y.val := funext fun i => by simp [vec]
      exact ⟨⟨y.val ∘ e.symm, fun i => y.property.1 (e.symm i),
        inj f (by rw [← mul (A := A) e f (y.val ∘ e.symm), hy, y.property.2])⟩, Subtype.ext hy⟩

omit [Fintype Y] in
private theorem adj {b : Y → ℤ} (x y : State A b) :
    Adj (moves B e f) (states e f b x) (states e f b y) ↔ Adj B x y := by
  classical
  simp only [Adj, mem_signed]
  change vec e (y.val - x.val) ∈ B.val.image (vec e) ∨
    vec e (-(y.val - x.val)) ∈ B.val.image (vec e) ↔ _
  simp only [Finset.mem_image, (inj e).eq_iff, exists_eq_right]

/-- Transport of `UniformOrder.uniform_order` to any finite index types `(X, Y)`. -/
theorem uniform_order_slice (A : Matrix Y X ℤ) (B : Moves A) :
    ∃ a b d₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < d₀ ∧
      ∀ T : Slice A B, Times T.P (T.D : ℝ) a b d₀ := by
  classical
  let u := (Fintype.equivFin X).symm
  let v := (Fintype.equivFin Y).symm
  let C := moves B u v
  obtain ⟨a, b, d₀, ha, hb, hd₀, h⟩ := fin_order _ C
  refine ⟨a, b, d₀, ha, hb, hd₀, fun T => ?_⟩
  let E := states (A := A) u v T.b
  let G : graph A B T.b ≃g graph _ C (vec v T.b) :=
    ⟨E, by intro x y; rw [graph_adj, graph_adj]; exact adj B u v x y⟩
  let : Finite (State (mat u v A) (vec v T.b)) := Finite.of_equiv _ E
  let U : Slice _ C := ⟨_, Finite.of_equiv _ E, E.symm.nontrivial, G.connected_iff.mp T.connected⟩
  have hw : U.D = T.D := by
    apply le_antisymm
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨x, rfl⟩ := E.surjective x
      obtain ⟨y, rfl⟩ := E.surjective y
      exact natAbs_le_D x y (u i)
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨i, rfl⟩ := u.surjective i
      exact natAbs_le_D (E x) (E y) i
  have M : ModelEquiv T.P U.P := ModelEquiv.of_offDiag E fun x y hxy => by
    have hn := E.injective.ne hxy
    change P C _ (E x) (E y) = P B _ x y
    by_cases ha' : Adj B x y
    · rw [P_of_adj ((adj B u v x y).2 ha'), P_of_adj ha']
      have hc : C.val.card = B.val.card := card_image_of_injective _ (inj u)
      rw [hc]
    · unfold P
      rw [P_w_apply, P_w_apply, ite_eq_right hn, ite_eq_right hxy,
        K_w_of_not_adj _ hn (mt (adj B u v x y).1 ha'), K_w_of_not_adj _ hxy ha']
  have : Nonempty (State (mat u v A) U.b) := U.nontrivial.to_nonempty
  exact (M.times_iff _ _ _ _).mp (hw ▸ h U)

end Transport

/-! ## 2. Contrast coding and free dimension (`families.tex` Ch. 13) -/

/-- Strength-two pair counts are equivalent to contrast coding for `k ≥ 2`. -/
theorem pairCounts_iff_balanced {k : ℕ} (hk : 2 ≤ k) (lam : ℤ) (x : Sign k → ℤ) :
    PairCounts lam x ↔ Balanced lam x :=
  balance_iff hk lam x

/-- Free dimension `q = 2^k - 1 - k - C(k, 2)`. -/
theorem free_dimension (k : ℕ) :
    (univ.filter fun A : Finset (Fin k) => 2 < A.card).card = 2 ^ k - 1 - k - k.choose 2 :=
  card_free k

theorem free_dimension_two :
    (univ.filter fun A : Finset (Fin 2) => 2 < A.card).card = 0 := by
  rw [free_dimension]; decide

theorem free_dimension_three :
    (univ.filter fun A : Finset (Fin 3) => 2 < A.card).card = 1 := by
  rw [free_dimension]; decide

theorem free_dimension_four :
    (univ.filter fun A : Finset (Fin 4) => 2 < A.card).card = 5 := by
  rw [free_dimension]; decide

/-! ## 3. Two-factor and three-factor comparison, and eight-run check (`families.tex` Ch. 13, `benchmarks.tex` §43.1) -/

/-- For `k = 2`, the balanced fiber has a unique state `x_s = λ` for all `s`. -/
@[instance_reducible]
def twoFactor_unique (lam : ℕ) : Unique (Design 2 lam) where
  default := ⟨fun _ => (lam : ℤ), fun _ => Int.natCast_nonneg lam,
    (mulVec_eq_iff (lam : ℤ) _).2 ((balance_iff le_rfl (lam : ℤ) _).1
      ((two_iff (lam : ℤ) _).2 fun _ => rfl))⟩
  uniq x := by
    apply Subtype.ext
    funext s
    exact (two_iff (lam : ℤ) x.1).1
      ((balance_iff le_rfl (lam : ℤ) x.1).2 ((mulVec_eq_iff (lam : ℤ) x.1).1 x.2.2)) s

theorem twoFactor_card (lam : ℕ) : Nat.card (Design 2 lam) = 1 := by
  let _ := twoFactor_unique lam
  exact Nat.card_unique

theorem twoFactor_width (lam : ℕ) :
    letI : Finite (Design 2 lam) := design_finite 2 lam
    D (balanceMatrix 2) (balanceRhs 2 lam) = 0 := by
  let _ : Finite (Design 2 lam) := design_finite 2 lam
  let _ := twoFactor_unique lam
  exact D_eq_zero_iff.2 inferInstance

/-- Bijection `Design 3 λ ≃ Fin (λ + 1)`: `j` on the positive triple-product class, `λ - j` on the negative class. -/
def threeFactor_equiv (lam : ℕ) : Design 3 lam ≃ Fin (lam + 1) :=
  (Equiv.subtypeEquivRight fun x => mem_design_iff (by norm_num) (lam : ℤ) x).trans
    (threeEquiv lam)

theorem threeFactor_equiv_symm_apply (lam : ℕ) (j : Fin (lam + 1)) (s : Sign 3) :
    ((threeFactor_equiv lam).symm j).1 s = threeDesign lam j s := rfl

theorem threeFactor_card (lam : ℕ) : Nat.card (Design 3 lam) = lam + 1 := by
  rw [Nat.card_congr (threeFactor_equiv lam), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Single connecting move `χ_{univ}` for three factors. -/
def threeMove : Moves (balanceMatrix 3) := by
  refine ⟨{chi (univ : Finset (Fin 3))}, by simp, fun g hg => ?_⟩
  simp only [mem_singleton] at hg
  subst hg
  have hker := chi_mem_kernel (A := (univ : Finset (Fin 3))) (by decide)
  refine ⟨hker.2, ?_, ?_⟩
  · have hbal : (balanceMatrix 3).mulVec (chi (univ : Finset (Fin 3))) = balanceRhs 3 0 :=
      (mulVec_eq_iff 0 _).2 hker.1
    rw [hbal]
    funext A
    simp [balanceRhs]
  · simp only [mem_singleton]
    intro hneg
    have h0 := congrFun hneg (fun _ => false)
    have hc : chi (univ : Finset (Fin 3)) (fun _ => false) = 1 := by decide
    simp [hc] at h0

theorem threeMove_card : threeMove.val.card = 1 := by simp [threeMove]

/-- For `k = 3`, the single triple-product move connects `Design 3 λ` as a path of length `λ`. -/
theorem threeFactor_connected (lam : ℕ) :
    (graph (balanceMatrix 3) threeMove (balanceRhs 3 lam)).Connected := by
  have _ : Nonempty (Design 3 lam) := ⟨(threeFactor_equiv lam).symm ⟨0, Nat.succ_pos lam⟩⟩
  have hreach0 : ∀ j : Fin (lam + 1),
      (graph (balanceMatrix 3) threeMove (balanceRhs 3 lam)).Reachable
        ((threeFactor_equiv lam).symm ⟨0, Nat.succ_pos lam⟩)
        ((threeFactor_equiv lam).symm j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      have hn : n < lam + 1 := Nat.lt_of_succ_lt hj
      refine (ih hn).trans (SimpleGraph.Adj.reachable ?_)
      rw [graph_adj, Adj, mem_signed]
      left
      simp only [threeMove, mem_singleton]
      funext s
      simp only [Pi.sub_apply, threeFactor_equiv_symm_apply]
      have hsub := threeDesign_succ_sub (lam : ℤ) (n : ℤ) s
      push_cast
      exact hsub
  refine ⟨fun x y => ?_⟩
  have hx := hreach0 (threeFactor_equiv lam x)
  have hy := hreach0 (threeFactor_equiv lam y)
  rw [Equiv.symm_apply_apply] at hx hy
  exact hx.symm.trans hy

/-- For `k = 3`, the width in original count coordinates is `λ`. -/
theorem threeFactor_width (lam : ℕ) :
    let _ : Finite (Design 3 lam) := design_finite 3 lam
    D (balanceMatrix 3) (balanceRhs 3 lam) = lam := by
  let _ : Finite (Design 3 lam) := design_finite 3 lam
  apply le_antisymm
  · refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => (maxAbs_le_iff_coord _ _).mpr ?_
    intro s
    have hx := (three_iff (lam : ℤ) x.1).1
      ((balance_iff (by norm_num) (lam : ℤ) x.1).2 ((mulVec_eq_iff (lam : ℤ) x.1).1 x.2.2)) s
    have hy := (three_iff (lam : ℤ) y.1).1
      ((balance_iff (by norm_num) (lam : ℤ) y.1).2 ((mulVec_eq_iff (lam : ℤ) y.1).1 y.2.2)) s
    have hx0 := x.2.1 (fun _ => false)
    have hx1 := x.2.1 (fun _ => true)
    have hy0 := y.2.1 (fun _ => false)
    have hy1 := y.2.1 (fun _ => true)
    have hx_true := (three_iff (lam : ℤ) x.1).1
      ((balance_iff (by norm_num) (lam : ℤ) x.1).2 ((mulVec_eq_iff (lam : ℤ) x.1).1 x.2.2)) (fun _ => true)
    have hy_true := (three_iff (lam : ℤ) y.1).1
      ((balance_iff (by norm_num) (lam : ℤ) y.1).2 ((mulVec_eq_iff (lam : ℤ) y.1).1 y.2.2)) (fun _ => true)
    have hc1 : chi (univ : Finset (Fin 3)) (fun _ => true) = -1 := by decide
    simp only [threeDesign, hc1] at hx_true hy_true
    simp only [threeDesign] at hx hy
    simp only [Pi.sub_apply]
    split_ifs at hx hy <;> omega
  · let x0 := (threeFactor_equiv lam).symm ⟨0, Nat.succ_pos lam⟩
    let xl := (threeFactor_equiv lam).symm ⟨lam, Nat.lt_succ_self lam⟩
    have hdiff := natAbs_le_D (A := balanceMatrix 3) (b := balanceRhs 3 lam) xl x0 (fun _ => false)
    have hc0 : chi (univ : Finset (Fin 3)) (fun _ => false) = 1 := by decide
    have hxl : xl.1 (fun _ => false) = (lam : ℤ) := by
      simp [xl, threeFactor_equiv_symm_apply, threeDesign, hc0]
    have hx0 : x0.1 (fun _ => false) = 0 := by
      simp [x0, threeFactor_equiv_symm_apply, threeDesign, hc0]
    rw [hxl, hx0, sub_zero, Int.natAbs_natCast] at hdiff
    exact hdiff

/-- Eight-run check (`k = 3, N = 8, λ = 2`): 3 count vectors with support sizes `4, 8, 4`. -/
theorem eightRun_check :
    Nat.card (Design 3 2) = 3 ∧
    (univ.filter fun s : Sign 3 => threeDesign 2 0 s ≠ 0).card = 4 ∧
    (univ.filter fun s : Sign 3 => threeDesign 2 1 s ≠ 0).card = 8 ∧
    (univ.filter fun s : Sign 3 => threeDesign 2 2 s ≠ 0).card = 4 ∧
    (∀ x : Design 3 2,
      (letI : Finite (Design 3 2) := design_finite 3 2
       letI : Fintype (Design 3 2) := Fintype.ofFinite (Design 3 2)
       letI : Nonempty (Design 3 2) := ⟨(threeFactor_equiv 2).symm ⟨0, by decide⟩⟩
       (uniform : Design 3 2 → ℝ) x = (1 : ℝ) / 3)) := by
  have hcard : Nat.card (Design 3 2) = 3 := threeFactor_card 2
  refine ⟨hcard, by decide, by decide, by decide, fun x => ?_⟩
  let _ : Finite (Design 3 2) := design_finite 3 2
  let _ : Fintype (Design 3 2) := Fintype.ofFinite (Design 3 2)
  have hfc : Fintype.card (Design 3 2) = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact hcard
  simp [uniform, hfc]

/-! ## 4. Four-factor contrast coordinates, both cosets, boundary `h`, and reduction (`benchmarks.tex` Ch. 43) -/

/-- Real boundary functional `h(z) = ∑|zᵢ| - 2 (min|zᵢ|) · 1_{∏ zᵢ > 0}` (`benchmarks.tex` §43.4). -/
def hReal (z : Fin 5 → ℝ) : ℝ :=
  (∑ i, |z i|) - if 0 < ∏ i, z i then 2 * (univ.inf' univ_nonempty fun i => |z i|) else 0

/-- Relation `2 · hReal (y / 2) = OA.h y`. -/
theorem two_mul_hReal_half (y : Fin 5 → ℤ) :
    2 * hReal (fun i => (y i : ℝ) / 2) = (OA.h y : ℝ) := by
  have habs : ∀ i : Fin 5, |(y i : ℝ) / 2| = ((|y i| : ℤ) : ℝ) / 2 := fun i => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Int.cast_abs]
  have hsum : ∑ i : Fin 5, |(y i : ℝ) / 2| = (∑ i : Fin 5, ((|y i| : ℤ) : ℝ)) / 2 := by
    simp_rw [habs, ← sum_div]
  have hprod : (0 : ℝ) < ∏ i : Fin 5, ((y i : ℝ) / 2) ↔ (0 : ℤ) < ∏ i : Fin 5, y i := by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ 5 := by positivity
    rw [div_pos_iff_of_pos_right h2]
    norm_cast
  have hmin : (univ.inf' univ_nonempty fun i : Fin 5 => |(y i : ℝ) / 2|) =
      (OA.minAbs y : ℝ) / 2 := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := OA.exists_minAbs_eq y
      calc (univ.inf' univ_nonempty fun i : Fin 5 => |(y i : ℝ) / 2|)
          ≤ |(y j : ℝ) / 2| := inf'_le _ (mem_univ j)
        _ = ((|y j| : ℤ) : ℝ) / 2 := habs j
        _ = (OA.minAbs y : ℝ) / 2 := by rw [hj]
    · refine le_inf' _ _ fun i _ => ?_
      rw [habs]
      have hle : (OA.minAbs y : ℝ) ≤ ((|y i| : ℤ) : ℝ) := by exact_mod_cast OA.minAbs_le y i
      linarith
  unfold hReal OA.h
  rw [hsum, hmin, Int.cast_sub, Int.cast_ite]
  by_cases hp : (0 : ℤ) < ∏ i : Fin 5, y i
  · rw [ite_eq_left (hprod.2 hp), ite_eq_left hp]
    push_cast; ring
  · rw [ite_eq_right (mt hprod.1 hp), ite_eq_right hp]
    push_cast; ring

/-- Real contrast coordinates `z = y / 2` for `Design 4 λ`:
* `x_s = (t + u · z) / 2` with `t = λ / 2`,
* even `λ` gives the integral coset (`zᵢ ∈ ℤ`), odd `λ` gives the half-integral coset (`zᵢ ∈ ℤ + 1/2`),
* parity `t + ∑ zᵢ ∈ 2ℤ`, and nonnegativity `hReal z ≤ t`. -/
theorem design_four_cosets (lam : ℤ) (x : Design 4 lam) :
    let y := (oaValidEquiv lam x).1
    let z : Fin 5 → ℝ := fun i => (y i : ℝ) / 2
    let t : ℝ := (lam : ℝ) / 2
    (∀ s : Sign 4, (x.1 s : ℝ) = (t + ∑ i : Fin 5, (OACoset.U s i : ℝ) * z i) / 2) ∧
    (∃ m : ℤ, t + ∑ i : Fin 5, z i = 2 * (m : ℝ)) ∧
    (Even lam → ∀ i : Fin 5, ∃ k : ℤ, z i = (k : ℝ)) ∧
    (Odd lam → ∀ i : Fin 5, ∃ k : ℤ, z i = (k : ℝ) + 1 / 2) ∧
    hReal z ≤ t := by
  intro y z t
  have hv : OA.Valid lam y := (oaValidEquiv lam x).2
  obtain ⟨hpar, h4, hh⟩ := hv
  refine ⟨fun s => ?_, ?_, fun hev i => ?_, fun hodd i => ?_, ?_⟩
  · have h4x : 4 * x.1 s = lam + ∑ i : Fin 5, OACoset.U s i * y i := by
      rw [OACoset.sum_U_mul]; exact four_mul_oaValidEquiv lam x s
    have h4xR : (4 : ℝ) * (x.1 s : ℝ) = (lam : ℝ) + ∑ i : Fin 5, (OACoset.U s i : ℝ) * (y i : ℝ) := by
      exact_mod_cast h4x
    have hsum : ∑ i : Fin 5, (OACoset.U s i : ℝ) * z i =
        (∑ i : Fin 5, (OACoset.U s i : ℝ) * (y i : ℝ)) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [z]; ring
    rw [hsum]
    simp only [t]
    linarith
  · obtain ⟨m, hm⟩ := h4
    refine ⟨m, ?_⟩
    have hmR : (lam : ℝ) + ∑ i : Fin 5, (y i : ℝ) = 4 * (m : ℝ) := by exact_mod_cast hm
    have hsum : ∑ i : Fin 5, z i = (∑ i : Fin 5, (y i : ℝ)) / 2 := by
      simp only [z, ← sum_div]
    rw [hsum]
    simp only [t]
    linarith
  · obtain ⟨c, hc⟩ := hev
    have hyi : y i ≡ lam [ZMOD 2] := hpar i
    unfold Int.ModEq at hyi
    have h2 : 2 ∣ y i := by omega
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    have hkR : (y i : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    simp only [z, hkR]; ring
  · obtain ⟨c, hc⟩ := hodd
    have hyi : y i ≡ lam [ZMOD 2] := hpar i
    unfold Int.ModEq at hyi
    have hodd_y : ∃ k : ℤ, y i = 2 * k + 1 := ⟨y i / 2, by omega⟩
    obtain ⟨k, hk⟩ := hodd_y
    refine ⟨k, ?_⟩
    have hkR : (y i : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    simp only [z, hkR]; ring
  · have h2 : 2 * hReal z = (OA.h y : ℝ) := two_mul_hReal_half y
    have hhR : (OA.h y : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hh
    simp only [t]; linarith

/-- Boundary equivalence in `y = 2z` coordinates (`benchmarks.tex` §43.4). -/
theorem rows_nonneg_iff_h_le (lam : ℤ) (y : Fin 5 → ℤ) :
    (∀ N : Finset (Fin 5), Even N.card → 0 ≤ lam + OA.dot N y) ↔ OA.h y ≤ lam :=
  OA.rows_nonneg_iff lam y

/-- Nonnegativity-preserving reduction on both cosets: any two valid points are joined by
abstract `±2` pair steps staying inside `OA.Valid lam`, corresponding to `oaMoves` in counts. -/
theorem coset_reduction {lam : ℤ} {y y' : Fin 5 → ℤ}
    (hy : OA.Valid lam y) (hy' : OA.Valid lam y') :
    OA.Reach lam y y' :=
  OA.connected hy hy'

/-! ## 5. Main theorem `th:oa` (`families.tex` Ch. 13, via UniformOrder `UniformOrder`) -/

/-- **Theorem `th:oa`** (`paper/families.tex` Ch. 13, `paper/benchmarks.tex` Ch. 43):
* `λ = 1` is empty.
* `oaMoves` consists of 20 quartic squarefree moves (`+1` four times, `-1` four times, `0` eight times).
* For every `λ ≥ 2`, `Design 4 λ` is nonempty, connected by `oaMoves`, and has width
  `D = ⌊2λ/3⌋` in the original count coordinates.
* Via `ReflectedFiber.UniformOrder.uniform_order`, there exist constants `c, C, d₀ > 0`
  independent of `λ` such that for all `λ ≥ 2`, the half-lazy walk mixes in `Θ(λ²)` at precision `1/4`
  and in `Θ(λ² log(1/ε))` for `d₀ ≤ ⌊2λ/3⌋` and `0 < ε ≤ 1/4`. -/
theorem th_oa :
    IsEmpty (Design 4 1) ∧
    oaMoves.val.card = 20 ∧
    (∀ g ∈ oaMoves.val, QuarticMove g) ∧
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ lam : ℕ, 2 ≤ lam →
        Nonempty (Design 4 lam) ∧
        (graph (balanceMatrix 4) oaMoves (balanceRhs 4 lam)).Connected ∧
        (letI : Finite (Design 4 lam) := design_finite 4 lam
         D (balanceMatrix 4) (balanceRhs 4 lam) = (2 * lam) / 3) ∧
        ∃ S : Slice (balanceMatrix 4) oaMoves,
          S.b = balanceRhs 4 lam ∧
          S.D = (2 * lam) / 3 ∧
          Time S.P (1 / 4) c C ((lam : ℝ) ^ 2) ∧
          (d₀ ≤ (S.D : ℝ) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
            Time S.P ε c C ((lam : ℝ) ^ 2 * Real.log (1 / ε))) := by
  refine ⟨design_four_one_isEmpty, card_oaMoves, fun g hg => oaMoves_quartic hg, ?_⟩
  obtain ⟨c₀, C₀, d₀, hc₀, hC₀, hd₀, hord⟩ := uniform_order_slice (balanceMatrix 4) oaMoves
  refine ⟨c₀ / 9, C₀, d₀, by positivity, hC₀, hd₀, fun lam hlam => ?_⟩
  let S := oaSlice lam hlam
  have hD : S.D = (2 * lam) / 3 := oaSlice_D lam hlam
  have hD_lo_nat : lam ≤ 3 * S.D := by rw [hD]; omega
  have hD_hi_nat : S.D ≤ lam := by rw [hD]; omega
  have hD_lo : (1 / 9 : ℝ) * (lam : ℝ) ^ 2 ≤ (S.D : ℝ) ^ 2 := by
    have h1 : (lam : ℝ) ≤ 3 * (S.D : ℝ) := by exact_mod_cast hD_lo_nat
    nlinarith [Nat.cast_nonneg (α := ℝ) lam, Nat.cast_nonneg (α := ℝ) S.D]
  have hD_hi : (S.D : ℝ) ^ 2 ≤ (lam : ℝ) ^ 2 := by
    have h1 : (S.D : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hD_hi_nat
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hTimes := hord S
  refine ⟨oa_four_nonempty lam hlam, oa_four_connected lam hlam, oa_four_D lam hlam,
    ⟨S, rfl, hD, ?_, fun hge ε hε0 hεq => ?_⟩⟩
  · obtain ⟨t, hhit, hlo, hhi⟩ := hTimes.1
    refine ⟨t, hhit, ?_, ?_⟩
    · calc (c₀ / 9) * (lam : ℝ) ^ 2 = c₀ * ((1 / 9 : ℝ) * (lam : ℝ) ^ 2) := by ring
        _ ≤ c₀ * (S.D : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hD_lo hc₀.le
        _ ≤ (t : ℝ) := hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_left hD_hi hC₀.le)
  · obtain ⟨t, hhit, hlo, hhi⟩ := hTimes.2 hge ε hε0 hεq
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
    refine ⟨t, hhit, ?_, ?_⟩
    · calc (c₀ / 9) * ((lam : ℝ) ^ 2 * Real.log (1 / ε))
          = c₀ * (((1 / 9 : ℝ) * (lam : ℝ) ^ 2) * Real.log (1 / ε)) := by ring
        _ ≤ c₀ * ((S.D : ℝ) ^ 2 * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_lo hlog) hc₀.le
        _ ≤ (t : ℝ) := hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_hi hlog) hC₀.le)

/-- General `k ≥ 3` dilation mixing-time order along feasible connected sizes (`families.tex` Ch. 13). -/
theorem design_general_k_dilation {k : ℕ} (hk : 3 ≤ k) (B : Moves (balanceMatrix k)) :
    ∃ (c C : ℝ) (lam₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧
      ∀ lam : ℕ, lam₀ ≤ lam →
        Nonempty (Design k lam) →
        (graph (balanceMatrix k) B (balanceRhs k lam)).Connected →
        ∃ S : Slice (balanceMatrix k) B,
          S.b = balanceRhs k lam ∧
          Between c C (S.D : ℝ) (lam : ℝ) ∧
          Between c C (S.M : ℝ)
            ((lam : ℝ) ^ Module.finrank ℝ (vectorSpan ℝ (realSlice (balanceMatrix k) (balanceRhs k 1)))) ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
            Time S.P ε c C ((lam : ℝ) ^ 2 * Real.log (1 / ε)) ∧
            Time S.K ε c C ((lam : ℝ) ^ 2 * Real.log (1 / ε))) :=
  oa_general_k hk B

/-! ## 6. Lattice box check and small fibers (`interval.tex` Ch. 46) -/

/-- Every valid coordinate satisfies `|yᵢ| ≤ λ` (`interval.tex` §46.2). -/
theorem valid_abs_le {lam : ℤ} {y : Fin 5 → ℤ} (hv : OA.Valid lam y) (i : Fin 5) :
    |y i| ≤ lam :=
  (OA.abs_le_h y i).trans hv.2.2

/-- Equivalence between `OA.Valid lam y` and the finite box inequalities checked in `check_small.py`. -/
theorem valid_iff_box_check (lam : ℤ) (y : Fin 5 → ℤ) :
    OA.Valid lam y ↔
      (∀ i, |y i| ≤ lam) ∧
      (∀ i, y i ≡ lam [ZMOD 2]) ∧
      4 ∣ lam + ∑ i, y i ∧
      ∀ N : Finset (Fin 5), Even N.card → 0 ≤ lam + OA.dot N y := by
  constructor
  · intro hv
    exact ⟨valid_abs_le hv, hv.1, hv.2.1, (OA.rows_nonneg_iff lam y).2 hv.2.2⟩
  · rintro ⟨_, hpar, h4, hrows⟩
    exact ⟨hpar, h4, (OA.rows_nonneg_iff lam y).1 hrows⟩

theorem design_four_zero_card : Nat.card (Design 4 0) = 1 := by
  let _ := design_four_zero_unique
  exact Nat.card_unique

theorem design_four_one_card : Nat.card (Design 4 1) = 0 := by
  let _ : Finite (Design 4 1) := design_finite 4 1
  let _ : Fintype (Design 4 1) := Fintype.ofFinite _
  have _ : IsEmpty (Design 4 1) := design_four_one_isEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- At `λ = 2` (8 runs), `OA.Valid 2 y` consists precisely of the 10 signed axis vectors `±2 eᵢ`. -/
theorem valid_two_iff (y : Fin 5 → ℤ) :
    OA.Valid 2 y ↔ ∃ (i : Fin 5) (b : Bool), y = fun k => if k = i then 2 * sgn b else 0 := by
  constructor
  · rintro ⟨hpar, h4, hh⟩
    have hev : ∀ i : Fin 5, 2 ∣ y i := fun i => by
      have h := hpar i; unfold Int.ModEq at h; omega
    have hsum : ∑ i : Fin 5, |y i| ≤ 3 := by
      have h3 := OA.three_sum_abs_le_five_h y; linarith
    have hsum2 : 2 ∣ ∑ i : Fin 5, |y i| :=
      dvd_sum fun i _ => by obtain ⟨c, hc⟩ := hev i; rw [hc, abs_mul]; exact ⟨|c|, by simp⟩
    have hsum_le2 : ∑ i : Fin 5, |y i| ≤ 2 := by omega
    have hne0 : y ≠ 0 := by
      intro h0; subst h0; simp at h4
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    have hyi_ge : 2 ≤ |y i| := by
      obtain ⟨c, hc⟩ := hev i
      rw [hc] at hi ⊢
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
      have hc1 : 1 ≤ |c| := Int.one_le_abs (by omega)
      linarith
    have hother : ∀ k : Fin 5, k ≠ i → y k = 0 := by
      intro k hki
      have hpair : |y i| + |y k| ≤ ∑ j : Fin 5, |y j| := by
        have hsub : ({i, k} : Finset (Fin 5)) ⊆ univ := subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => abs_nonneg (y j)
        rwa [Finset.sum_pair (Ne.symm hki)] at this
      have : |y k| ≤ 0 := by linarith
      exact abs_nonpos_iff.1 this
    have hyi_eq : |y i| = 2 := by
      have hle : |y i| ≤ ∑ j : Fin 5, |y j| := single_le_sum (fun j _ => abs_nonneg (y j)) (mem_univ i)
      omega
    rcases eq_or_eq_neg_of_abs_eq hyi_eq with hpos | hneg
    · refine ⟨i, false, funext fun k => ?_⟩
      by_cases hki : k = i
      · subst hki; simp [hpos]
      · simp [hki, hother k hki]
    · refine ⟨i, true, funext fun k => ?_⟩
      by_cases hki : k = i
      · subst hki; simp [hneg]
      · simp [hki, hother k hki]
  · rintro ⟨i, b, rfl⟩
    refine ⟨fun k => ?_, ?_, ?_⟩
    · unfold Int.ModEq; dsimp only; split_ifs <;> cases b <;> simp
    · simp only [Finset.sum_ite_eq', mem_univ, ite_true]
      cases b <;> simp
    · have hprod : ∏ k : Fin 5, (if k = i then 2 * sgn b else (0 : ℤ)) = 0 := by
        obtain ⟨j, hj⟩ := OA.exists_ne_fin i
        exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])
      unfold OA.h
      rw [hprod]
      simp only [lt_self_iff_false, ↓reduceIte, sub_zero]
      have hsum : ∑ k : Fin 5, |if k = i then 2 * sgn b else (0 : ℤ)| = |2 * sgn b| := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · simp
      rw [hsum]
      cases b <;> simp

/-- `λ = 2` (8 runs): 10 states, cell width `1` (`interval.tex` Ch. 46 table). -/
theorem design_four_two_card : Nat.card (Design 4 2) = 10 := by
  have hinj : ∀ (i₁ i₂ : Fin 5) (b₁ b₂ : Bool),
      (fun k => if k = i₁ then 2 * sgn b₁ else (0 : ℤ)) =
        (fun k => if k = i₂ then 2 * sgn b₂ else 0) →
      (i₁, b₁) = (i₂, b₂) := by
    intro i₁ i₂ b₁ b₂ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hval := congrFun heq i₁
      simp [hne] at hval
      cases b₁ <;> simp at hval
    subst hi
    have hval := congrFun heq i₁
    simp only [↓reduceIte] at hval
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
    exact Prod.ext rfl hb
  let e : Fin 5 × Bool ≃ {y : Fin 5 → ℤ // OA.Valid 2 y} :=
    { toFun := fun p => ⟨fun k => if k = p.1 then 2 * sgn p.2 else 0,
        (valid_two_iff _).2 ⟨p.1, p.2, rfl⟩⟩
      invFun := fun y =>
        let h := (valid_two_iff y.1).1 y.2
        (h.choose, h.choose_spec.choose)
      left_inv := fun ⟨i, b⟩ =>
        (hinj i _ b _ ((valid_two_iff _).1 ((valid_two_iff _).2 ⟨i, b, rfl⟩)).choose_spec.choose_spec).symm
      right_inv := fun y =>
        Subtype.ext ((valid_two_iff y.1).1 y.2).choose_spec.choose_spec.symm }
  rw [Nat.card_congr (oaValidEquiv 2), Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  decide

/-- At `λ = 3` (12 runs), `OA.Valid 3 y` consists precisely of the 16 vectors in `{-1, 1}^5`
with an even number of `-1`s. -/
theorem valid_three_iff (y : Fin 5 → ℤ) :
    OA.Valid 3 y ↔ (∀ i, y i = 1 ∨ y i = -1) ∧ Even (univ.filter fun i => y i = -1).card := by
  constructor
  · rintro ⟨hpar, h4, hh⟩
    have hodd : ∀ i : Fin 5, y i ≠ 0 ∧ 2 ∣ y i - 1 := fun i => by
      have h := hpar i; unfold Int.ModEq at h; omega
    have habs_ge1 : ∀ i : Fin 5, 1 ≤ |y i| := fun i => Int.one_le_abs (hodd i).1
    have habs_eq1 : ∀ i : Fin 5, |y i| = 1 := by
      intro i
      by_contra hne
      have hge3 : 3 ≤ |y i| := by
        obtain ⟨c, hc⟩ := (hodd i).2
        have hyc : y i = 2 * c + 1 := by omega
        rw [hyc] at hne ⊢
        rcases le_or_gt 0 (2 * c + 1) with hpos | hneg
        · rw [abs_of_nonneg hpos] at hne ⊢; omega
        · rw [abs_of_neg hneg] at hne ⊢; omega
      have hsum : 7 ≤ ∑ k : Fin 5, |y k| := by
        have h1 : ∑ k ∈ univ.erase i, (1 : ℤ) ≤ ∑ k ∈ univ.erase i, |y k| :=
          Finset.sum_le_sum fun k _ => habs_ge1 k
        have hcard : (univ.erase i : Finset (Fin 5)).card = 4 := by
          rw [Finset.card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
        norm_num at h1
        have htot := Finset.add_sum_erase univ (fun k => |y k|) (mem_univ i)
        linarith
      have h3 := OA.three_sum_abs_le_five_h y
      linarith
    have hpm : ∀ i : Fin 5, y i = 1 ∨ y i = -1 := fun i => eq_or_eq_neg_of_abs_eq (habs_eq1 i)
    refine ⟨hpm, ?_⟩
    have hsum : ∑ i : Fin 5, y i = 5 - 2 * ((univ.filter fun i => y i = -1).card : ℤ) := by
      have hpt : ∀ i : Fin 5, y i = 1 - 2 * (if y i = -1 then (1 : ℤ) else 0) := fun i => by
        rcases hpm i with h | h <;> simp [h]
      calc ∑ i : Fin 5, y i
          = ∑ i : Fin 5, (1 - 2 * (if y i = -1 then (1 : ℤ) else 0)) :=
            Finset.sum_congr rfl fun i _ => hpt i
        _ = (∑ _i : Fin 5, (1 : ℤ)) - 2 * ∑ i : Fin 5, (if y i = -1 then (1 : ℤ) else 0) := by
            rw [sum_sub_distrib, ← mul_sum]
        _ = 5 - 2 * ((univ.filter fun i => y i = -1).card : ℤ) := by
            rw [sum_boole, sum_const, card_univ, Fintype.card_fin]; ring
    rw [hsum] at h4
    obtain ⟨m, hm⟩ := h4
    refine ⟨((univ.filter fun i => y i = -1).card) / 2, ?_⟩
    omega
  · rintro ⟨hpm, hev⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rcases hpm i with h | h <;> simp [h, Int.ModEq]
    · have hsum : ∑ i : Fin 5, y i = 5 - 2 * ((univ.filter fun i => y i = -1).card : ℤ) := by
        have hpt : ∀ i : Fin 5, y i = 1 - 2 * (if y i = -1 then (1 : ℤ) else 0) := fun i => by
          rcases hpm i with h | h <;> simp [h]
        calc ∑ i : Fin 5, y i
            = ∑ i : Fin 5, (1 - 2 * (if y i = -1 then (1 : ℤ) else 0)) :=
              Finset.sum_congr rfl fun i _ => hpt i
          _ = (∑ _i : Fin 5, (1 : ℤ)) - 2 * ∑ i : Fin 5, (if y i = -1 then (1 : ℤ) else 0) := by
              rw [sum_sub_distrib, ← mul_sum]
          _ = 5 - 2 * ((univ.filter fun i => y i = -1).card : ℤ) := by
              rw [sum_boole, sum_const, card_univ, Fintype.card_fin]; ring
      rw [hsum]
      obtain ⟨c, hc⟩ := hev
      rw [hc]
      refine ⟨2 - (c : ℤ), by push_cast; ring⟩
    · have habs : ∀ i : Fin 5, |y i| = 1 := fun i => by rcases hpm i with h | h <;> simp [h]
      have hmin : OA.minAbs y = 1 := by
        unfold OA.minAbs; simp [habs]
      have hprod : 0 < ∏ i : Fin 5, y i := by
        have hpeq : ∏ i : Fin 5, y i = (-1 : ℤ) ^ (univ.filter fun i => y i = -1).card := by
          have hrow : ∀ i : Fin 5, y i = OA.row (univ.filter fun k => y k = -1) i := fun i => by
            unfold OA.row; rcases hpm i with h | h <;> simp [h]
          calc ∏ i : Fin 5, y i
              = ∏ i : Fin 5, OA.row (univ.filter fun k => y k = -1) i :=
                Finset.prod_congr rfl fun i _ => hrow i
            _ = (-1 : ℤ) ^ (univ.filter fun i => y i = -1).card := OA.prod_row _
        rw [hpeq, hev.neg_one_pow]; norm_num
      unfold OA.h
      rw [hmin, ite_eq_left hprod]
      have hsum_abs : ∑ i : Fin 5, |y i| = 5 := by
        calc ∑ i : Fin 5, |y i| = ∑ _i : Fin 5, (1 : ℤ) := Finset.sum_congr rfl fun i _ => habs i
          _ = 5 := by simp
      rw [hsum_abs]
      norm_num

/-- `λ = 3` (12 runs): 16 states, cell width `2` (`interval.tex` Ch. 46 table). -/
theorem design_four_three_card : Nat.card (Design 4 3) = 16 := by
  let e : {N : Finset (Fin 5) // Even N.card} ≃ {y : Fin 5 → ℤ // OA.Valid 3 y} :=
    { toFun := fun N => ⟨OA.row N.1, (valid_three_iff _).2 <| by
        refine ⟨fun i => OA.row_cases N.1 i, ?_⟩
        have hfilt : (univ.filter fun i => OA.row N.1 i = -1) = N.1 := by
          ext i; simp [OA.row]
        rw [hfilt]; exact N.2⟩
      invFun := fun y => ⟨univ.filter fun i => y.1 i = -1, ((valid_three_iff y.1).1 y.2).2⟩
      left_inv := fun N => by
        apply Subtype.ext
        ext i; simp [OA.row]
      right_inv := fun y => by
        apply Subtype.ext
        funext i
        unfold OA.row
        rcases ((valid_three_iff y.1).1 y.2).1 i with h | h <;> simp [h] }
  rw [Nat.card_congr (oaValidEquiv 3), Nat.card_congr e.symm,
    Nat.card_congr OACoset.signEquiv.symm, Nat.card_eq_fintype_card, card_sign]
  norm_num

end ReflectedFiber.DesignLattice
