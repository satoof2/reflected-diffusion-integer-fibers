import ReflectedFiber.Applications.Clocks
import FiberMix.Main

/-!
# Choosing proposal weights

`paper/interval.tex`, "Choosing proposal weights". The fiber and the directions are fixed and the
gap of the half-lazy walk is a function of the weights.

* `energy_weights`: the energy is linear in the weights.
* `gap_concave`: the gap is concave.
* `gap_le_equal`: if the symmetries of the fiber act transitively on the directions, then equal
  weights maximize the gap. A symmetry is a permutation of the states together with a permutation of
  the directions such that pairs of states differing by `± g` are carried to pairs differing by `± τ g`.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open FiberMix (Weights Kernel Moves Slice State Proposal gap varSum)

variable {I J : Type*} [Fintype I] {A : Matrix J I ℤ} {B : Moves A} (T : Slice A B)

/-- The states `x` and `y` differ by the move `g` or by `-g`. -/
def Along (g : ↥B.val) (x y : State A T.b) : Prop := y.1 - x.1 = g.1 ∨ x.1 - y.1 = g.1

open Classical in
/-- The energy of the direction `g` alone. -/
def dirEnergy (g : ↥B.val) (f : State A T.b → ℝ) : ℝ :=
  (∑ x, ∑ y, if Along T g x y then (f x - f y) ^ 2 else 0) / 8

open Classical in
theorem P_w_eq_along (W : Weights B) {x y : State A T.b} (h : x ≠ y) :
    T.P_w W x y = ∑ g : ↥B.val, if Along T g x y then W.w g / 4 else 0 := by
  have e : T.P_w W x y = FiberMix.transition W x y / 2 := by
    change FiberMix.P_w W T.b x y = _
    rw [FiberMix.P_w_apply, ite_eq_right h, zero_add]
    rfl
  rw [e, FiberMix.transition]
  change (∑ a : ↥B.val × Bool, _) / 2 = _
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_bool]
  simp only [FiberMix.step_eq_iff h, FiberMix.signedVec, ite_true, Bool.false_eq_true, ite_false]
  have h1 : (-g.1 = y.1 - x.1) ↔ x.1 - y.1 = g.1 := by
    rw [neg_eq_iff_eq_neg, neg_sub, eq_comm]
  have h2 : (g.1 = y.1 - x.1) ↔ y.1 - x.1 = g.1 := eq_comm
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  by_cases ha : y.1 - x.1 = g.1
  · have hb : ¬ x.1 - y.1 = g.1 := fun hb => by
      refine (B.property.2 _ g.2).2.2 ?_
      rw [← ha, neg_sub, hb]
      exact g.2
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left (show Along T g x y from .inl ha)]
    ring
  · by_cases hb : x.1 - y.1 = g.1
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left (show Along T g x y from .inr hb)]
      ring
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (show ¬ Along T g x y from not_or.2 ⟨ha, hb⟩)]
      ring

/-- The energy is linear in the weights. -/
theorem energy_weights (W : Weights B) (f : State A T.b → ℝ) :
    FiberMix.E (T.P_w W) univ f = ∑ g, W.w g * dirEnergy T g f := by
  classical
  have key (x y : State A T.b) : T.P_w W x y * (f x - f y) ^ 2 =
      ∑ g : ↥B.val, W.w g / 4 * if Along T g x y then (f x - f y) ^ 2 else 0 := by
    by_cases h : x = y
    · subst h; simp
    · rw [P_w_eq_along T W h, sum_mul]
      refine sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
  unfold FiberMix.E dirEnergy
  simp only [key]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm, sum_div]
  refine sum_congr rfl fun g _ => ?_
  simp only [← mul_sum]
  ring

/-- The mixture of two weight vectors. -/
def mixture (W₁ W₂ : Weights B) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Weights B where
  w g := θ * W₁.w g + (1 - θ) * W₂.w g
  nonneg g := add_nonneg (mul_nonneg h0 (W₁.nonneg g)) (mul_nonneg (sub_nonneg.2 h1) (W₂.nonneg g))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, W₁.total, W₂.total]; ring

/-- **The gap is a concave function of the weights.** -/
theorem gap_concave (W₁ W₂ : Weights B) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ * gap (T.P_w W₁) + (1 - θ) * gap (T.P_w W₂) ≤ gap (T.P_w (mixture W₁ W₂ θ h0 h1)) := by
  obtain ⟨f, -, hv, he, -⟩ := FiberMix.gap_attained (T.P_w (mixture W₁ W₂ θ h0 h1))
  have h2 := FiberMix.rayleigh (T.P_w W₁) f
  have h3 := FiberMix.rayleigh (T.P_w W₂) f
  rw [hv, mul_one, energy_weights] at h2 h3
  have h4 : ∑ g, (mixture W₁ W₂ θ h0 h1).w g * dirEnergy T g f =
      θ * ∑ g, W₁.w g * dirEnergy T g f + (1 - θ) * ∑ g, W₂.w g * dirEnergy T g f := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by simp only [mixture]; ring
  rw [← he, energy_weights, h4]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 h0) (mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1))

/-! ### Symmetries -/

/-- The symmetries of the fiber, acting on states and on directions. -/
def symmetries : Subgroup (Equiv.Perm (State A T.b) × Equiv.Perm ↥B.val) where
  carrier := {σ | ∀ g x y, Along T (σ.2 g) (σ.1 x) (σ.1 y) ↔ Along T g x y}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ g x y => (hσ (τ.2 g) (τ.1 x) (τ.1 y)).trans (hτ g x y)
  inv_mem' := fun {σ} hσ g x y => by
    have h := hσ (σ.2.symm g) (σ.1.symm x) (σ.1.symm y)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

variable {T}

theorem dirEnergy_symm {σ : Equiv.Perm (State A T.b) × Equiv.Perm ↥B.val} (hσ : σ ∈ symmetries T)
    (g : ↥B.val) (f : State A T.b → ℝ) :
    dirEnergy T g (f ∘ σ.1) = dirEnergy T (σ.2 g) f := by
  classical
  unfold dirEnergy
  congr 1
  rw [← Equiv.sum_comp σ.1 fun x => ∑ y, if Along T (σ.2 g) x y then (f x - f y) ^ 2 else 0]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp σ.1 fun y => if Along T (σ.2 g) (σ.1 x) y then (f (σ.1 x) - f y) ^ 2 else 0]
  exact sum_congr rfl fun y _ => (if_congr (hσ g x y) rfl rfl).symm

theorem varSum_symm (σ : Equiv.Perm (State A T.b)) (f : State A T.b → ℝ) :
    varSum univ (f ∘ σ) = varSum univ f := by
  have h : FiberMix.avg univ (f ∘ σ) = FiberMix.avg univ f :=
    congrArg (· / _) (Equiv.sum_comp σ f)
  unfold varSum
  rw [h]
  exact Equiv.sum_comp σ fun x => (f x - FiberMix.avg univ f) ^ 2

/-- **Equal weights maximize the gap** if the symmetries act transitively on the directions. -/
theorem gap_le_equal (h : ∀ g g' : ↥B.val, ∃ σ ∈ symmetries T, σ.2 g = g') (W : Weights B) :
    gap (T.P_w W) ≤ gap T.P := by
  classical
  obtain ⟨f, -, hv, he, -⟩ := FiberMix.gap_attained T.P
  have : Fintype (symmetries T) := Fintype.ofFinite _
  have : Nonempty ↥B.val := B.property.1.to_subtype
  -- averaging over the group does not depend on the direction
  let F (g : ↥B.val) : ℝ := ∑ σ : symmetries T, dirEnergy T (σ.1.2 g) f
  have hF (g g' : ↥B.val) : F g = F g' := by
    obtain ⟨τ, hτ, rfl⟩ := h g g'
    exact (Equiv.sum_comp (Equiv.mulRight (⟨τ, hτ⟩ : symmetries T))
      fun σ : symmetries T => dirEnergy T (σ.1.2 g) f).symm
  let N : ℝ := Fintype.card (symmetries T)
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hs : (0 : ℝ) < B.val.card := Nat.cast_pos.2 B.property.1.card_pos
  have hsum (g : ↥B.val) : (B.val.card : ℝ) * F g = N * ∑ g', dirEnergy T g' f := by
    have h1 : ∑ g', F g' = N * ∑ g', dirEnergy T g' f := by
      change ∑ g', ∑ σ : symmetries T, dirEnergy T (σ.1.2 g') f = _
      rw [sum_comm, sum_congr rfl fun σ _ => Equiv.sum_comp σ.1.2 fun g' => dirEnergy T g' f,
        sum_const, card_univ, nsmul_eq_mul]
    rw [← h1, sum_congr rfl fun g' _ => hF g' g, sum_const, card_univ, Fintype.card_coe,
      nsmul_eq_mul]
  have hE : gap T.P = (∑ g', dirEnergy T g' f) / B.val.card := by
    rw [← he]
    change FiberMix.E (T.P_w (FiberMix.equalWeights B)) univ f = _
    rw [energy_weights, sum_div]
    refine sum_congr rfl fun g _ => ?_
    change 1 / (B.val.card : ℝ) * _ = _
    ring
  have hσ (σ : symmetries T) : gap (T.P_w W) ≤ ∑ g, W.w g * dirEnergy T (σ.1.2 g) f := by
    have h1 := FiberMix.rayleigh (T.P_w W) (f ∘ σ.1.1)
    rw [varSum_symm, hv, mul_one, energy_weights] at h1
    exact h1.trans_eq (sum_congr rfl fun g _ => by rw [dirEnergy_symm σ.2])
  have h2 : N * gap (T.P_w W) ≤ N * gap T.P := by
    calc N * gap (T.P_w W) = ∑ _σ : symmetries T, gap (T.P_w W) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ σ : symmetries T, ∑ g, W.w g * dirEnergy T (σ.1.2 g) f := sum_le_sum fun σ _ => hσ σ
      _ = ∑ g, W.w g * F g := by
          rw [sum_comm]
          exact sum_congr rfl fun g _ => (mul_sum _ _ _).symm
      _ = ∑ g, W.w g * (N * gap T.P) := by
          refine sum_congr rfl fun g _ => ?_
          rw [hE, ← mul_div_assoc, ← hsum g, mul_div_cancel_left₀ _ hs.ne']
      _ = N * gap T.P := by rw [← sum_mul, W.total, one_mul]
  exact le_of_mul_le_mul_left h2 hN

end ReflectedFiber.Assumptions
