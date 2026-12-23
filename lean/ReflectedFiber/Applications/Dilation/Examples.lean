import ReflectedFiber.Applications.Dilation.Rays
import Mathlib.Tactic.FinCases

/-!
# Beyond a ray, and an infeasible residue class

`paper/benchmarks.tex`, "Beyond a ray" and "Feasible residue classes".

* `width_le_of_translate`: a translation by any `y ∈ F_c` embeds `F_b` into `F_{b + c}` and gives
  `D_b ≤ D_{b + c}`. There is no condition on the support of `y`.
* `translate_growth`: for `b_j = j b₀ + c_j` with `F_{b₀}` nonempty and a slice of positive dimension,
  `D_{b_j} ≥ c j` and `T ≥ c j²` for large `j`. The fiber at `j b₀` need not be connected.
* `Boxes`: two independent margins. For `x₁ + x₂ = j`, `x₃ + x₄ = j³` the width is `j³`, the number of
  states is `(j + 1) (j³ + 1)` and the time has order `j⁶`, although the embedded copy only gives `j²`.
* `Even`: `2 x + 2 y = N` is feasible exactly for even `N`.
-/

noncomputable section

open Filter Module Set Topology
open FiberMix (Between)
open ReflectedFiber.Contract (slopeBody)

namespace ReflectedFiber.Dilation

variable {m n : ℕ} {D : MoveData m n}

/-! ### Translated copies -/

/-- The translation by a state of `F_c`. -/
theorem translate_mem {b c : Fin m → ℤ} {y : Fin n → ℤ} (hy : y ∈ D.fiber c) :
    MapsTo (· + y) (D.fiber b) (D.fiber (b + c)) := fun _ hz => add_mem_fiber hz hy

/-- **The width grows under translation.** -/
theorem width_le_of_translate (S S' : SingleFiber D) {c : Fin m → ℤ} (h : S'.rhs = S.rhs + c)
    (hc : (D.fiber c).Nonempty) : S.width ≤ S'.width := by
  obtain ⟨y, hy⟩ := hc
  obtain ⟨z, w, hzw⟩ := S.exists_width_eq
  have hz : z.1 + y ∈ D.fiber S'.rhs := h ▸ translate_mem hy z.2
  have hw : w.1 + y ∈ D.fiber S'.rhs := h ▸ translate_mem hy w.2
  rw [hzw, ← add_sub_add_right_eq_sub z.1 w.1 y]
  exact S'.supAbs_le_width ⟨_, hz⟩ ⟨_, hw⟩

/-- **A growing translated copy.** The constants depend on `A`, the moves and `b₀` only. -/
theorem translate_growth {b₀ : Fin m → ℤ} (hb : Bornology.IsBounded (slopeBody D b₀))
    (hP : (slopeBody D b₀).Nontrivial) (h0 : (D.fiber b₀).Nonempty) :
    ∃ (c : ℝ) (j₀ : ℕ), 0 < c ∧ ∀ j ≥ j₀, ∀ (e : Fin m → ℤ), (D.fiber e).Nonempty →
      ∀ S' : SingleFiber D, S'.rhs = (j : ℤ) • b₀ + e →
        c * j ≤ S'.width ∧ c * (j : ℝ) ^ 2 ≤ S'.mixTime S'.P (1 / 4) := by
  obtain ⟨c, C, N₀, hc, -, H⟩ := dilation_order hb hP
  obtain ⟨c₁, C₁, d₀, hc₁, -, -, U⟩ := UniformOrder.uniform_order D
  refine ⟨min c (c₁ * c ^ 2), max N₀ 1, by positivity, fun j hj e ⟨y, hy⟩ S' hS' => ?_⟩
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj1
  obtain ⟨x, hx⟩ := h0
  have hf : j ∈ Feasible D b₀ := by
    refine ⟨hj1, j • x, nsmul_nonneg hx.1 _, ?_⟩
    rw [Matrix.mulVec_smul, hx.2, natCast_zsmul]
  obtain ⟨-, -, -, -, z, hz, w, hw, hzw⟩ := H j hf ((le_max_left _ _).trans hj)
  have h1 : c * j ≤ S'.width := by
    refine hzw.trans (Nat.cast_le.2 ?_)
    have hz' : z + y ∈ D.fiber S'.rhs := hS' ▸ translate_mem hy hz
    have hw' : w + y ∈ D.fiber S'.rhs := hS' ▸ translate_mem hy hw
    rw [← add_sub_add_right_eq_sub z w y]
    exact S'.supAbs_le_width ⟨_, hz'⟩ ⟨_, hw'⟩
  have hw0 : 0 < S'.width := Nat.cast_pos.1 ((by positivity : 0 < c * j).trans_le h1)
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hj'.le).trans h1, ?_⟩
  refine le_trans ?_ (U S' (S'.width_pos_iff.1 hw0)).2.1.1
  calc _ ≤ c₁ * c ^ 2 * (j : ℝ) ^ 2 := by gcongr; exact min_le_right _ _
    _ = c₁ * (c * j) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### Two independent margins -/

namespace Boxes

/-- The constraints `x₁ + x₂ = p`, `x₃ + x₄ = q` with one move for each. -/
def data : MoveData 2 4 where
  A := !![1, 1, 0, 0; 0, 0, 1, 1]
  moves := {![1, -1, 0, 0], ![0, 0, 1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

variable {p q : ℕ}

theorem mem_fiber {z : Fin 4 → ℤ} : z ∈ data.fiber ![p, q] ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧ z 0 + z 1 = p ∧ z 2 + z 3 = q := by
  simp [MoveData.mem_fiber, data, funext_iff, dotProduct, Fin.sum_univ_four, Fin.forall_fin_succ]

/-- The state with first coordinates `x` and `y` in the two margins. -/
def vec (p q x y : ℕ) : Fin 4 → ℤ := ![x, p - x, y, q - y]

theorem vec_mem {x y : ℕ} (hx : x ≤ p) (hy : y ≤ q) : vec p q x y ∈ data.fiber ![p, q] := by
  rw [mem_fiber]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [vec] <;> omega

theorem exists_vec {z : Fin 4 → ℤ} (hz : z ∈ data.fiber ![p, q]) :
    ∃ x y : ℕ, x ≤ p ∧ y ≤ q ∧ z = vec p q x y := by
  obtain ⟨⟨h0, h1, h2, h3⟩, e1, e2⟩ := mem_fiber.1 hz
  refine ⟨(z 0).toNat, (z 2).toNat, by omega, by omega, funext fun i => ?_⟩
  fin_cases i <;> simp [vec] <;> omega

theorem fiber_eq : data.fiber ![p, q] = ((Finset.range (p + 1) ×ˢ Finset.range (q + 1)).image
    fun a => vec p q a.1 a.2 : Finset (Fin 4 → ℤ)) := by
  ext z
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · intro hz
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_vec hz
    exact ⟨x, y, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact vec_mem (by omega) (by omega)

/-- The number of states. -/
theorem ncard_fiber : (data.fiber ![p, q]).ncard = (p + 1) * (q + 1) := by
  rw [fiber_eq, ncard_coe_finset, Finset.card_image_of_injective, Finset.card_product,
    Finset.card_range, Finset.card_range]
  rintro ⟨x, y⟩ ⟨x', y'⟩ e
  have e0 := congrFun e 0
  have e2 := congrFun e 2
  simp only [vec, Matrix.cons_val] at e0 e2
  ext <;> dsimp only <;> omega

theorem reach {x y : ℕ} (hx : x ≤ p) (hy : y ≤ q) : (data.fiberGraph ![p, q]).Reachable
    ⟨_, vec_mem (Nat.zero_le p) (Nat.zero_le q)⟩ ⟨_, vec_mem hx hy⟩ := by
  have h1 : (data.fiberGraph ![p, q]).Reachable
      ⟨_, vec_mem (Nat.zero_le p) (Nat.zero_le q)⟩ ⟨_, vec_mem hx (Nat.zero_le q)⟩ := by
    induction x with
    | zero => exact .refl _
    | succ x ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (.inl ?_))
      have e : vec p q (x + 1) 0 - vec p q x 0 = ![1, -1, 0, 0] := by
        funext i; fin_cases i <;> simp [vec]
      change vec p q (x + 1) 0 - vec p q x 0 ∈ _
      rw [e]; simp [data]
  refine h1.trans ?_
  clear h1
  induction y with
  | zero => exact .refl _
  | succ y ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (.inl ?_))
    have e : vec p q x (y + 1) - vec p q x y = ![0, 0, 1, -1] := by
      funext i; fin_cases i <;> simp [vec]
    change vec p q x (y + 1) - vec p q x y ∈ _
    rw [e]; simp [data]

/-- The box as a `SingleFiber`. -/
def fiber (p q : ℕ) : SingleFiber data where
  rhs := ![p, q]
  finite := fiber_eq ▸ Finset.finite_toSet _
  nonempty := ⟨_, vec_mem (Nat.zero_le p) (Nat.zero_le q)⟩
  preconnected z w := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨w, hw⟩ := w
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_vec hz
    obtain ⟨x', y', hx', hy', rfl⟩ := exists_vec hw
    exact (reach hx hy).symm.trans (reach hx' hy')

theorem card_fiber : (fiber p q).card = (p + 1) * (q + 1) := by
  rw [← ncard_fiber, SingleFiber.card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  rfl

/-- The width sees the longer margin only. -/
theorem width_fiber : (fiber p q).width = max p q := by
  refine le_antisymm (Finset.sup_le fun x _ => Finset.sup_le fun y _ =>
    Geometry.supAbs_le_iff.2 fun i => ?_) (max_le ?_ ?_)
  · obtain ⟨⟨h0, h1, h2, h3⟩, e1, e2⟩ := mem_fiber.1 x.2
    obtain ⟨⟨h0', h1', h2', h3'⟩, e1', e2'⟩ := mem_fiber.1 y.2
    rw [Pi.sub_apply, abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · have h1 := (fiber p q).supAbs_le_width ⟨_, vec_mem le_rfl (Nat.zero_le q)⟩
      ⟨_, vec_mem (Nat.zero_le p) (Nat.zero_le q)⟩
    have h2 := (le_abs_self _).trans
      (Geometry.abs_le_supAbs (vec p q p 0 - vec p q 0 0) 0)
    simp only [vec, Pi.sub_apply, Matrix.cons_val] at h1 h2
    omega
  · have h1 := (fiber p q).supAbs_le_width ⟨_, vec_mem (Nat.zero_le p) le_rfl⟩
      ⟨_, vec_mem (Nat.zero_le p) (Nat.zero_le q)⟩
    have h2 := (le_abs_self _).trans
      (Geometry.abs_le_supAbs (vec p q 0 q - vec p q 0 0) 2)
    simp only [vec, Pi.sub_apply, Matrix.cons_val] at h1 h2
    omega

/-- The right hand side `(j, j³)` is `j (1, 1)` plus an element of `A ℕ⁴`; it is not on a ray. -/
theorem cubic_rhs (j : ℕ) : (fiber j (j ^ 3)).rhs =
      (j : ℤ) • (![1, 1] : Fin 2 → ℤ) + ![((0 : ℕ) : ℤ), ((j ^ 3 - j : ℕ) : ℤ)] ∧
    (data.fiber ![((0 : ℕ) : ℤ), ((j ^ 3 - j : ℕ) : ℤ)]).Nonempty := by
  have h : j ≤ j ^ 3 := Nat.le_self_pow (by norm_num) j
  refine ⟨funext fun i => ?_, _, vec_mem (Nat.zero_le _) (Nat.zero_le _)⟩
  fin_cases i
  · simp [fiber]
  · simp [fiber, Nat.cast_sub h]

/-- **Beyond a ray.** For `x₁ + x₂ = j`, `x₃ + x₄ = j³` the embedded copy for `j (1, 1)` has width
`j`, the fiber has width `j³` and `(j + 1) (j³ + 1)` states, and the mixing time has order `j⁶`. -/
theorem cubic_scales : (∀ j : ℕ, 1 ≤ j → (fiber j j).width = j ∧ (fiber j (j ^ 3)).width = j ^ 3 ∧
      (fiber j (j ^ 3)).card = (j + 1) * (j ^ 3 + 1)) ∧
    ∃ (c C : ℝ) (j₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ j ≥ j₀, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      Between c C ((fiber j (j ^ 3)).mixTime (fiber j (j ^ 3)).P ε : ℝ)
        ((j : ℝ) ^ 6 * Real.log (1 / ε)) := by
  have hw {j : ℕ} (hj : 1 ≤ j) : (fiber j (j ^ 3)).width = j ^ 3 := by
    rw [width_fiber, max_eq_right (Nat.le_self_pow (by norm_num) j)]
  refine ⟨fun j hj => ⟨by rw [width_fiber, max_self], hw hj, card_fiber⟩, ?_⟩
  obtain ⟨c, C, d₀, hc, hC, -, H⟩ := UniformOrder.uniform_order data
  refine ⟨c, C, max 1 ⌈d₀⌉₊, hc, hC, fun j hj ε e0 e1 => ?_⟩
  have hj1 : 1 ≤ j := (le_max_left _ _).trans hj
  have h1 := (H (fiber j (j ^ 3)) ((fiber j (j ^ 3)).width_pos_iff.1 (by
    rw [hw hj1]; positivity))).2.2 (by
      rw [hw hj1]
      refine (Nat.le_ceil d₀).trans (Nat.cast_le.2 (((le_max_right _ _).trans hj).trans ?_))
      exact Nat.le_self_pow (by norm_num) j) ε e0 e1
  rw [hw hj1] at h1
  have e : (((j ^ 3 : ℕ) : ℝ)) ^ 2 = (j : ℝ) ^ 6 := by push_cast; ring
  rwa [e] at h1

end Boxes

/-! ### An infeasible residue class -/

namespace Parity

/-- The constraint `2 x + 2 y = N`. -/
def data : MoveData 1 2 where
  A := !![2, 2]
  moves := {![1, -1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

/-- **`2 x + 2 y = N` is feasible exactly for even `N`**, although the real slice is not empty. -/
theorem feasible_eq : Feasible data ![1] = {N | 0 < N ∧ Even N} := by
  have hm {N : ℕ} {z : Fin 2 → ℤ} : z ∈ data.fiber ((N : ℤ) • ![1]) ↔
      (0 ≤ z 0 ∧ 0 ≤ z 1) ∧ 2 * z 0 + 2 * z 1 = N := by
    simp [MoveData.mem_fiber, data, funext_iff, dotProduct, Fin.sum_univ_two, Fin.forall_fin_succ]
  ext N
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have := (hm.1 hz).2
    exact Nat.even_iff.2 (by omega)
  · rintro ⟨k, rfl⟩
    exact ⟨![k, 0], hm.2 ⟨by simp, by simp; ring⟩⟩

theorem slice_nonempty : (slopeBody data ![1]).Nonempty :=
  ⟨toE ![0, 0] + WithLp.toLp 2 ![1 / 2, 0], by
    intro i; fin_cases i <;> simp, by
    intro i; fin_cases i; simp [data, Fin.sum_univ_two]⟩

end Parity

end ReflectedFiber.Dilation
