import ReflectedFiber.Reuse.FiberGeometry

/-!
# Types and axioms of the reused FiberMix geometry

Each `example` restates a declaration, so a change of its type breaks the build. In every
statement the constants come before the slice `S`, hence they do not depend on the right-hand side.
-/

open FiberMix

variable {I J : Type} [Fintype I]

/-- States of FiberMix and of `Core` are the same subtype. -/
example {m n : ℕ} (D : ReflectedFiber.MoveData m n) (b : Fin m → ℤ) :
    (D.fiber b : Type) = State D.A b := rfl

example {A : Matrix J I ℤ} (B : Moves A) (r : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ {b : J → ℤ} (x y : State A b), δ x y ≤ r →
      (graph A B b).Reachable x y →
      ∃ w : (graph A B b).Walk x y, w.length ≤ T ∧ ∀ z ∈ w.support, δ x z ≤ L B * T :=
  replace_walk B r

example (A : Matrix J I ℤ) (B : Moves A) :
    ∃ H CV CP : ℝ, 1 ≤ H ∧ 1 ≤ CV ∧ 1 ≤ CP ∧ ∀ S : Slice A B,
      (∀ x y : State A S.b, (δ x y : ℝ) / L B ≤ S.d x y ∧ (S.d x y : ℝ) ≤ H * δ x y) ∧
      ∀ (x : State A S.b) (r : ℝ), 0 < r →
        (S.V x (2*r) : ℝ) ≤ CV * S.V x r ∧
        ∀ f : State A S.b → ℝ,
          varSum (S.Q x r) f ≤ CP * r^2 * E S.P (S.Q x (2*r)) f :=
  geometry A B

example (A : Matrix J I ℤ) (B : Moves A) :
    ∃ CP : ℝ, 1 ≤ CP ∧ ∀ (S : Slice A B) (o : State A S.b) (r : ℝ), 0 < r →
      ∀ f : State A S.b → ℝ, varSum (Q B o r) f ≤ CP * r^2 * E S.P (Q B o (2*r)) f :=
  localPI A B

/-! The statements of these are printed by `#check`. -/

#check @metricBounds
#check @diameterBounds
#check @graphDouble
#check @volumeGrowth
#check @volumeLower
#check @volumeLower_real
#check @localTube
#check @tube_explicit
#check @load
#check @roundSeg_path
#check @net
#check @overlap
#check @sum_ball_pair_le
#check @P_of_adj
#check @P_w_diag
#check @P_diag

#print axioms replace_walk
#print axioms geometry
#print axioms localPI
#print axioms metricBounds
#print axioms diameterBounds
#print axioms graphDouble
#print axioms volumeGrowth
#print axioms volumeLower
#print axioms volumeLower_real
#print axioms localTube
#print axioms tube_explicit
#print axioms load
#print axioms roundSeg_path
#print axioms net
#print axioms overlap
#print axioms sum_ball_pair_le
#print axioms P_of_adj
#print axioms P_w_diag
#print axioms P_diag
