import ReflectedFiber.Applications.Clocks.Test
import ReflectedFiber.Applications.UniformOrder
import FiberMix.Slow

/-!
# One coordinate of a weighted walk

Auxiliary statements for the examples of `paper/interval.tex`, Chapter 47.

* `coordinate_walk`: if only one move changes the coordinate `i`, then a function of `x i` sees an
  interval walk whose steps have the weight of that move.
* `segment_mulVec`, `exists_extension`: functions on the interval as functions on `ℤ` which are
  constant across the two ends. This encodes the rejected steps.
* `lazier`, `gap_lazier`: with probability `1 - p` nothing is done; the gap is multiplied by `p`.
* `lower_of_eigen`: an eigenvalue `1 - δ` gives `mix (1 / 4) ≥ 1 / (2 δ)`.
-/

noncomputable section

open Finset Matrix

namespace ReflectedFiber.Assumptions

open SingleFiber
open ReflectedFiber.Test (segData segRhs segState segFiber exists_segState)
open FiberMix (Weights Kernel Moves Slice State Proposal)

/-! ### The action of a weighted walk -/

section Coordinate

variable {I J : Type*} [Fintype I] {A : Matrix J I ℤ} {B : Moves A}

theorem K_w_mulVec (T : Slice A B) (W : Weights B) (f : State A T.b → ℝ) (x : State A T.b) :
    ((T.K_w W).mat *ᵥ f) x = ∑ g : ↥B.val, W.w g *
      ((f (FiberMix.step x (g, true)) + f (FiberMix.step x (g, false))) / 2) := by
  have h : ((T.K_w W).mat *ᵥ f) x =
      ∑ a : Proposal B, W.w a.1 / 2 * f (FiberMix.step x a) := by
    change ∑ y, FiberMix.transition W x y * f y = _
    simp only [FiberMix.transition, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  rw [h]
  change ∑ a : ↥B.val × Bool, _ = _
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [Fintype.sum_bool]
  ring

theorem coordinate_walk (T : Slice A B) (W : Weights B) (i j : I) (g₀ : ↥B.val)
    (hi : g₀.1 i = 1) (hj : g₀.1 j = -1) (h0 : ∀ l, l ≠ i → l ≠ j → g₀.1 l = 0)
    (hg : ∀ g : ↥B.val, g ≠ g₀ → g.1 i = 0) (N : ℕ)
    (hN : ∀ x : State A T.b, x.1 i + x.1 j = N) (ψ : ℤ → ℝ) (hl : ψ (-1) = ψ 0)
    (hr : ψ (N + 1) = ψ N) (x : State A T.b) :
    ((T.P_w W).mat *ᵥ fun y => ψ (y.1 i)) x = ψ (x.1 i) +
      W.w g₀ * (ψ (x.1 i + 1) + ψ (x.1 i - 1) - 2 * ψ (x.1 i)) / 4 := by
  classical
  have hval (a : Proposal B) : (FiberMix.step x a).1 i =
      if ∀ l, 0 ≤ (x.1 + FiberMix.signedVec a) l then x.1 i + FiberMix.signedVec a i else x.1 i := by
    unfold FiberMix.step
    split_ifs with h
    · erw [dite_eq_left h]; rfl
    · erw [dite_eq_right h]
  have hne (g : ↥B.val) (hgg : g ≠ g₀) (s : Bool) : (FiberMix.step x (g, s)).1 i = x.1 i := by
    rw [hval]
    split_ifs
    · cases s <;> simp [FiberMix.signedVec, hg g hgg]
    · rfl
  have hplus : ψ ((FiberMix.step x (g₀, true)).1 i) = ψ (x.1 i + 1) := by
    rw [hval]
    split_ifs with h
    · simp [FiberMix.signedVec, hi]
    · have hj0 : x.1 j = 0 := by
        by_contra hx
        refine h fun l => ?_
        have h1 := x.2.1 l
        have h2 := x.2.1 j
        simp only [Pi.add_apply, FiberMix.signedVec, ite_true]
        by_cases hli : l = i
        · subst hli; omega
        · by_cases hlj : l = j
          · subst hlj; omega
          · rw [h0 l hli hlj]; omega
      have := hN x
      rw [hj0, add_zero] at this
      rw [this, hr]
  have hminus : ψ ((FiberMix.step x (g₀, false)).1 i) = ψ (x.1 i - 1) := by
    rw [hval]
    split_ifs with h
    · simp [FiberMix.signedVec, hi, sub_eq_add_neg]
    · have hi0 : x.1 i = 0 := by
        by_contra hx
        refine h fun l => ?_
        have h1 := x.2.1 l
        have h2 := x.2.1 i
        simp only [Pi.add_apply, FiberMix.signedVec, Bool.false_eq_true, ite_false, Pi.neg_apply]
        by_cases hli : l = i
        · subst hli; omega
        · by_cases hlj : l = j
          · subst hlj; omega
          · rw [h0 l hli hlj]; omega
      rw [hi0, zero_sub, hl]
  have hterm (g : ↥B.val) : W.w g * ((ψ ((FiberMix.step x (g, true)).1 i) +
      ψ ((FiberMix.step x (g, false)).1 i)) / 2) = W.w g * ψ (x.1 i) +
        if g = g₀ then W.w g₀ * ((ψ (x.1 i + 1) + ψ (x.1 i - 1)) / 2 - ψ (x.1 i)) else 0 := by
    split_ifs with h
    · subst h
      rw [hplus, hminus]
      ring
    · rw [hne g h, hne g h]
      ring
  rw [FiberMix.P_w_mulVec, K_w_mulVec, sum_congr rfl fun g _ => hterm g, sum_add_distrib, ← sum_mul,
    W.total, sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

end Coordinate

/-! ### The interval -/

theorem seg_ext {n : ℕ} {z w : (segFiber n).State} (h : z.1 0 = w.1 0) : z = w := by
  obtain ⟨i, hi, rfl⟩ := exists_segState z
  obtain ⟨j, hj, rfl⟩ := exists_segState w
  have : i = j := by simpa [segState] using h
  subst this
  rfl

theorem nontrivial_seg {n : ℕ} (hn : 0 < n) : Nontrivial (segFiber n).State :=
  (one_lt_card_iff _).1 (Test.segFiber_one_lt_card.2 hn)

/-- A function on the interval, continued by its values at the two ends. -/
theorem exists_extension {n : ℕ} (φ : (segFiber n).State → ℝ) :
    ∃ ψ : ℤ → ℝ, ψ (-1) = ψ 0 ∧ ψ (n + 1) = ψ n ∧ ∀ z, φ z = ψ (z.1 0) := by
  refine ⟨fun t => φ (segState n (min t.toNat n) (min_le_right _ _)), rfl, ?_, fun z => ?_⟩
  · refine congrArg φ (seg_ext ?_)
    simp only [segState, cons_val_zero]
    omega
  · refine congrArg φ (seg_ext ?_)
    have h := (Test.mem_seg (L := n)).1 z.2
    simp only [segState, cons_val_zero]
    omega

theorem segment_mulVec {n : ℕ} (hn : 0 < n) (ψ : ℤ → ℝ) (hl : ψ (-1) = ψ 0)
    (hr : ψ (n + 1) = ψ n) (z : (segFiber n).State) :
    ((segFiber n).P *ᵥ fun y => ψ (y.1 0)) z =
      ψ (z.1 0) + (ψ (z.1 0 + 1) + ψ (z.1 0 - 1) - 2 * ψ (z.1 0)) / 4 := by
  have h := Test.segFiber_one_lt_card.2 hn
  have hm (g) (hg : g ∈ (Gaussian.fmMoves segData).val) : g = ![1, -1] := mem_singleton.1 hg
  have hW : (FiberMix.equalWeights (Gaussian.fmMoves segData)).w ⟨![1, -1], mem_singleton_self _⟩ =
      1 := by
    change 1 / (((Gaussian.fmMoves segData).val.card : ℕ) : ℝ) = 1
    rw [show (Gaussian.fmMoves segData).val.card = 1 from Test.seg_s]
    norm_num
  have h1 := coordinate_walk ((segFiber n).slice h) (FiberMix.equalWeights _) 0 1
    ⟨![1, -1], mem_singleton_self _⟩ (by simp) (by simp)
    (fun l h1 h2 => by fin_cases l <;> simp_all)
    (fun g hg => (hg (Subtype.ext (hm _ g.2))).elim) n
    (fun x => ((Test.mem_seg (L := n)).1 x.2).2.2) ψ hl hr z
  rw [hW, one_mul] at h1
  have h2 : (((segFiber n).slice h).P_w (FiberMix.equalWeights _)).mat = (segFiber n).P :=
    congrArg Kernel.mat (kernelP_slice h)
  rw [h2] at h1
  exact h1

/-! ### Added holding -/

section Lazier

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- With probability `p` make a step of `Q`, otherwise stay. -/
def lazier (Q : Kernel X) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Kernel X where
  mat x y := (1 - p) * (if x = y then 1 else 0) + p * Q x y
  nonneg x y := by
    have := mul_nonneg h0 (Q.nonneg x y)
    split_ifs <;> linarith
  row_sum x := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Q.row_sum, sum_ite_eq, ite_eq_left (mem_univ x)]
    ring
  symm x y := by simp only [Q.symm x y, eq_comm]

variable (Q : Kernel X) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

theorem lazier_mulVec (f : X → ℝ) (x : X) :
    ((lazier Q p h0 h1).mat *ᵥ f) x = f x + p * ((Q.mat *ᵥ f) x - f x) := by
  have e (y : X) : (lazier Q p h0 h1).mat x y * f y =
      (1 - p) * (if x = y then f y else 0) + p * (Q.mat x y * f y) := by
    change ((1 - p) * (if x = y then 1 else 0) + p * Q x y) * f y = _
    split_ifs <;> ring
  simp only [mulVec, dotProduct]
  rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq,
    ite_eq_left (mem_univ x)]
  ring

theorem energy_lazier (f : X → ℝ) :
    FiberMix.E (lazier Q p h0 h1) univ f = p * FiberMix.E Q univ f := by
  unfold FiberMix.E
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change ((1 - p) * (if x = y then 1 else 0) + p * Q x y) * _ = _
  split_ifs with h
  · subst h; ring
  · ring

theorem gap_lazier [Nontrivial X] :
    FiberMix.gap (lazier Q p h0 h1) = p * FiberMix.gap Q := by
  obtain ⟨f, -, hv, he, -⟩ := FiberMix.gap_attained (lazier Q p h0 h1)
  obtain ⟨f', -, hv', he', -⟩ := FiberMix.gap_attained Q
  have h2 := FiberMix.rayleigh Q f
  have h3 := FiberMix.rayleigh (lazier Q p h0 h1) f'
  rw [energy_lazier] at he h3
  rw [hv, mul_one] at h2
  rw [hv', mul_one, he'] at h3
  exact le_antisymm h3 ((mul_le_mul_of_nonneg_left h2 h0).trans_eq he)

end Lazier

/-! ### Lower bounds from an eigenvalue -/

theorem gap_kernelP_mem {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) [Nontrivial S.State] :
    0 < FiberMix.gap S.kernelP ∧ FiberMix.gap S.kernelP ≤ 1 := by
  have h1 := S.rho_kernelP_lt_one
  have h2 := Clocks.rho_nonneg S.kernelP
  rw [rho_kernelP_eq] at h1 h2
  exact ⟨sub_pos.2 h1, sub_le_self _ h2⟩

/-- An eigenvalue `1 - δ` bounds `mix (1 / 4)` from below. The hypothesis `ht` says that the threshold
is reached; without it `mixTime` would be `0` by convention. -/
theorem lower_of_eigen {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) (Q : Kernel S.State)
    {φ : S.State → ℝ} (hφ : φ ≠ 0) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1)
    (he : Q.mat *ᵥ φ = (1 - δ) • φ) (ht : ∃ t, S.worstTV Q.mat t ≤ 1 / 4) :
    1 / (2 * δ) ≤ (S.mixTime Q.mat (1 / 4) : ℝ) := by
  have hs : ∑ x, φ x = 0 := by
    have h2 := FiberMix.Spectral.sum_act Q φ
    rw [he] at h2
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h2
    have h3 : δ * ∑ x, φ x = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left h0.ne'
  have hm : S.worstTV Q.mat (S.mixTime Q.mat (1 / 4)) ≤ 1 / 4 :=
    Nat.sInf_mem (s := {t | S.worstTV Q.mat t ≤ 1 / 4}) ht
  have h2 := FiberMix.abs_pow_le_two_worstTV Q hφ hs he (S.mixTime Q.mat (1 / 4))
  rw [fm_worstTV_eq, abs_of_nonneg (by linarith)] at h2
  have h3 := one_add_mul_le_pow (a := -δ) (by linarith) (S.mixTime Q.mat (1 / 4))
  rw [← sub_eq_add_neg] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith

end ReflectedFiber.Assumptions
