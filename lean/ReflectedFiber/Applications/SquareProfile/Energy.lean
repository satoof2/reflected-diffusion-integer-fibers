import ReflectedFiber.Applications.SquareMesh.Family
import ReflectedFiber.Applications.ThinMargins.Isotropy
import ReflectedFiber.Walk

/-! `lem:energy` (`paper/evolution.tex`, lines 6–32): the discrete energy of the square tables as a
sum over the `(k choose 2)^2` rectangles, one orientation each, and the frame identity in the
tangent space. -/
noncomputable section
namespace ReflectedFiber.SquareProfile
open FiberMix FiberMix.Rect Finset SquareMesh ThinMargins Matrix
open scoped RealInnerProductSpace

section General
variable {m n : ℕ} {D : MoveData m n} {b : Fin m → ℤ} [Fintype (D.fiber b)]

open Classical in
private theorem energy_bilinear (f h : D.fiber b → ℝ) :
    ∑ z, f z * (h z - (D.P b *ᵥ h) z) = D.prob * ∑ g ∈ D.moves, ∑ z : D.fiber b,
      if hz : z.1 + g ∈ D.fiber b then
        (f ⟨z.1 + g, hz⟩ - f z) * (h ⟨z.1 + g, hz⟩ - h z) else 0 := by
  have hP : D.P b = Walk.transition D b := Gaussian.P_eq_transition
  have comm : ∑ z, h z * (D.P b *ᵥ f) z = ∑ z, f z * (D.P b *ᵥ h) z := by
    simp only [mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun w _ => by rw [D.P_comm w z]; ring
  have a := Walk.sum_mul_sub_eq_edges (D := D) (b := b) (f + h)
  have c := Walk.sum_mul_sub_eq_edges (D := D) (b := b) f
  have e := Walk.sum_mul_sub_eq_edges (D := D) (b := b) h
  rw [← hP] at a c e
  have l : ∑ z, (f+h) z * ((f+h) z - (D.P b *ᵥ (f+h)) z) =
      ∑ z, f z * (f z - (D.P b *ᵥ f) z) + ∑ z, h z * (h z - (D.P b *ᵥ h) z) +
        2 * ∑ z, f z * (h z - (D.P b *ᵥ h) z) := by
    have : ∑ z, h z * (f z - (D.P b *ᵥ f) z) = ∑ z, f z * (h z - (D.P b *ᵥ h) z) := by
      simp only [mul_sub, sum_sub_distrib, comm]
      congr 1
      exact sum_congr rfl fun z _ => mul_comm _ _
    rw [two_mul]
    nth_rw 1 [← this]
    simp only [← sum_add_distrib, mulVec_add, Pi.add_apply]
    exact sum_congr rfl fun z _ => by ring
  have r : ∑ g ∈ D.moves, ∑ z : D.fiber b, (if hz : z.1 + g ∈ D.fiber b then
        ((f+h) ⟨z.1 + g, hz⟩ - (f+h) z)^2 else 0) =
      ∑ g ∈ D.moves, ∑ z : D.fiber b, (if hz : z.1 + g ∈ D.fiber b then
        (f ⟨z.1 + g, hz⟩ - f z)^2 else 0) +
      ∑ g ∈ D.moves, ∑ z : D.fiber b, (if hz : z.1 + g ∈ D.fiber b then
        (h ⟨z.1 + g, hz⟩ - h z)^2 else 0) +
      2 * ∑ g ∈ D.moves, ∑ z : D.fiber b, (if hz : z.1 + g ∈ D.fiber b then
        (f ⟨z.1 + g, hz⟩ - f z) * (h ⟨z.1 + g, hz⟩ - h z) else 0) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => sum_congr rfl fun z _ => ?_
    split_ifs
    · simp only [Pi.add_apply]; ring
    · ring
  rw [l, r, c, e] at a
  change _ = 1 / (4 * (D.s:ℝ)) * _
  linarith
end General

variable (k : ℕ) [Nontrivial (Fin k)]

/-- The rectangles `(e_i - e_j)(e_l - e_m)ᵀ` with `i < j` and `l < m`. -/
abbrev rectangles : Finset (Fin k × Fin k → ℤ) := (rectMoves (Fin k) (Fin k)).val

/-- `x` is a nonnegative table with all margins `n`. -/
abbrev Legal (n : ℕ) (x : Fin k × Fin k → ℤ) : Prop :=
  (∀ p, 0 ≤ x p) ∧ (marginMat (Fin k) (Fin k)).mulVec x = margins (margin k n) (margin k n)

open Classical in
/-- The scaled difference along `g`, set to zero on a missing edge. -/
def diff {n : ℕ} (g : Fin k × Fin k → ℤ) (f : Point k n → ℝ) (x : Point k n) : ℝ :=
  if h : Legal k n (x.val + g) then
    n * (f ⟨x.val + g, h⟩ - f x) else 0

theorem card_rectangles : (rectangles k).card = k.choose 2 ^ 2 := by
  change (rectSet (Fin k) (Fin k)).card = _
  rw [card_rectSet, Fintype.card_fin, sq]

/-- First identity of `lem:energy`, with `p = 1/(k²(k-1)²)`. -/
theorem discrete_energy {n : ℕ} (hn : 0 < n) (f h : Point k n → ℝ) :
    (n:ℝ)^2 * ((Fintype.card (Point k n) : ℝ)⁻¹ *
        ∑ x, f x * (h x - ∑ y, (mesh k n hn).P x y * h y)) =
      1 / ((k:ℝ)^2*((k:ℝ)-1)^2) * ∑ g ∈ rectangles k,
        ((Fintype.card (Point k n) : ℝ)⁻¹ * ∑ x, diff k g f x * diff k g h x) := by
  classical
  let _ : Fintype ((data k).fiber (rhs k n)) :=
    (tableFiber_finite (side k) (side k) (margin k n) (margin k n)).fintype
  let e := states k n
  have H := energy_bilinear (D := data k) (b := rhs k n) (f ∘ e) (h ∘ e)
  have l : ∑ z, (f ∘ e) z * ((h ∘ e) z - ((data k).P (rhs k n) *ᵥ (h ∘ e)) z) =
      ∑ x, f x * (h x - ∑ y, (mesh k n hn).P x y * h y) := by
    rw [← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    have := (sum_congr rfl fun w _ => congrArg (· * h (e w)) (states_P k hn z w)).trans
      (e.sum_comp fun y => (mesh k n hn).P (e z) y * h y)
    exact congrArg (fun a => f (e z) * (h (e z) - a)) this
  have hm : (data k).moves = (rectangles k).image vecOfTable := by
    simp only [data, tableMoveData, rectangles]
  have r : (n:ℝ)^2 * ∑ g ∈ (data k).moves, ∑ z : (data k).fiber (rhs k n),
      (if hz : z.1 + g ∈ (data k).fiber (rhs k n) then
        ((f ∘ e) ⟨z.1 + g, hz⟩ - (f ∘ e) z) * ((h ∘ e) ⟨z.1 + g, hz⟩ - (h ∘ e) z) else 0) =
      ∑ g ∈ rectangles k, ∑ x, diff k g f x * diff k g h x := by
    rw [hm, sum_image fun _ _ _ _ h => vecOfTable_injective k k h, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_sum, ← e.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    have hv : ((e z).val + g) = (z.1 + vecOfTable g) ∘ cellEquiv k k := by
      funext p; simp [vecOfTable, e]
    have hi : z.1 + vecOfTable g ∈ (data k).fiber (rhs k n) ↔
        Legal k n ((e z).val + g) := by
      constructor
      · intro hz
        have := (e ⟨_,hz⟩).2
        rw [hv]; exact this
      · intro hz
        have := (e.symm ⟨_,hz⟩).2
        convert this using 1
        funext a
        obtain ⟨p,rfl⟩ := (cellEquiv k k).surjective a
        change _ = vecOfTable ((e z).val + g) _
        simp [vecOfTable, e]
    unfold diff
    by_cases hz : z.1 + vecOfTable g ∈ (data k).fiber (rhs k n)
    · rw [dite_eq_left hz, dite_eq_left (hi.1 hz), dite_eq_left (hi.1 hz)]
      have he : e ⟨_,hz⟩ = ⟨_, hi.1 hz⟩ := Subtype.ext hv.symm
      simp only [Function.comp_apply, he]
      ring
    · rw [dite_eq_right hz, dite_eq_right (mt hi.2 hz)]
      simp
  rw [l, tableMoveData_prob] at H
  rw [mul_left_comm, H, ← mul_sum, ← r]
  ring

/-- Second identity of `lem:energy`: `p ∑ g ⊗ g = d⁻¹ I` on the tangent space. -/
theorem frame (v : SquareBridge.E k) (hv : v ∈ SquareBridge.V k) :
    (1 / ((k:ℝ)^2*((k:ℝ)-1)^2)) • ∑ g ∈ (data k).moves,
        ⟪(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cellEquiv k k) v : E (k*k)), toE g⟫ • toE g =
      (SquareBridge.d k : ℝ)⁻¹ •
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cellEquiv k k) v : E (k*k)) := by
  have hc (p : Fin k × Fin k) : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (cellEquiv k k) v :
      E (k*k)) (cellEquiv k k p) = v p := by
    change v ((cellEquiv k k).symm (cellEquiv k k p)) = v p
    rw [Equiv.symm_apply_apply]
  rw [tableMoves_frame_sum (side k) (side k) _ (fun i => by simp only [hc]; exact hv.1 i)
    (fun j => by simp only [hc]; exact hv.2 j), smul_smul]
  congr 1
  have h2 := side k
  have h1 : (k:ℝ) ≠ 0 := by positivity
  have h3 : (k:ℝ)-1 ≠ 0 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast h2
    linarith
  rw [SquareBridge.d, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

end ReflectedFiber.SquareProfile
