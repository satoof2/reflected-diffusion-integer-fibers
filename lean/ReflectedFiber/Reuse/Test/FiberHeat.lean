import ReflectedFiber.Reuse.FiberHeat

/-! # Types and axioms of the reused FiberMix heat kernel estimates -/

open FiberMix

/-- The constants depend on `(A, B)` only. The lower bound needs `S.d x y ≤ t`. -/
example {I J : Type} [Fintype I] (A : Matrix J I ℤ) (B : Moves A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : Slice A B) (x y : State A S.b) (t : ℕ),
      max 1 (S.d x y) ≤ t →
      c * Real.exp (-C * (S.d x y : ℝ)^2 / t) ≤ (S.V x (Real.sqrt t) : ℝ) * (S.P ^ t) x y ∧
      (S.V x (Real.sqrt t) : ℝ) * (S.P ^ t) x y ≤ C * Real.exp (-c * (S.d x y : ℝ)^2 / t) :=
  heatBound A B

example {I J : Type} [Fintype I] {A : Matrix J I ℤ} {B : Moves A} (S : Slice A B)
    (x y : State A S.b) (t : ℕ) (h : t < S.d x y) : (S.P ^ t) x y = 0 :=
  P_pow_eq_zero_of_lt_dist S x y t h

#check @uniformDelmotte
#check @doeblin_at_R_sq
#check @TV_push_le
#check @worstTV_antitone

#print axioms heatBound
#print axioms P_pow_eq_zero_of_lt_dist
#print axioms uniformDelmotte
#print axioms doeblin_at_R_sq
#print axioms TV_push_le
#print axioms worstTV_antitone
