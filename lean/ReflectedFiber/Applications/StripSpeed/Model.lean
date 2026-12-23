import ReflectedFiber.Walk
import Mathlib.Tactic.FinCases

namespace ReflectedFiber.Applications.StripSpeed
open Filter

def D : MoveData 2 4 where
  A := !![1,1,0,0; 0,0,1,1]
  moves := {![1,-1,0,0], ![0,0,1,-1], ![1,-1,-1,1]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

abbrev X (m n : ℕ) := D.fiber ![(m : ℤ), (n : ℤ)]
variable {m n : ℕ}

theorem mem {z : Fin 4 → ℤ} : z ∈ X m n ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3) ∧
    z 0 + z 1 = m ∧ z 2 + z 3 = n := by
  simp [X, MoveData.mem_fiber, D, funext_iff, dotProduct, Fin.sum_univ_four,
    Fin.forall_fin_succ, and_assoc]

abbrev Box (m n : ℕ) := Fin (m+1) × Fin (n+1)

def encode (m n : ℕ) : Box m n ≃ X m n where
  toFun p := ⟨![p.1.val, (m : ℤ)-p.1.val, p.2.val, (n : ℤ)-p.2.val],
    mem.mpr (by simp; omega)⟩
  invFun z := by
    have h := mem.mp z.property
    exact (⟨(z.val 0).toNat, by omega⟩, ⟨(z.val 2).toNat, by omega⟩)
  left_inv p := by simp
  right_inv z := by
    have h := mem.mp z.property
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> omega

def step (a j : ℤ) := (a = 1 ∧ j = 0) ∨ (a = 0 ∧ j = 1) ∨ (a = 1 ∧ j = -1)

theorem forward (p q : Box m n) :
    (encode m n q).val - (encode m n p).val ∈ D.moves ↔
    step ((q.1.val : ℤ)-p.1.val) ((q.2.val : ℤ)-p.2.val) := by
  simp [D, encode, funext_iff, Fin.forall_fin_succ, step]
  omega

private theorem reach (a j : ℕ) (ha : a ≤ m) (hj : j ≤ n) :
    (D.fiberGraph ![m,n]).Reachable (encode m n (0,0))
      (encode m n (⟨a, by omega⟩, ⟨j, by omega⟩)) := by
  induction a with
  | zero =>
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ((forward _ _).mpr ?_)))
      simp [step]
  | succ a ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ((forward _ _).mpr ?_)))
    simp [step]

noncomputable def family (w : ℕ → ℕ) : FiberFamily D where
  scale k := k+1
  scale_pos _ := by omega
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs k := ![w k, k+1]
  finite k := by
    change (X (w k) (k+1)).Finite
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (encode (w k) (k+1)))
  nonempty k := ⟨_, (encode (w k) (k+1) (0,0)).property⟩
  preconnected k := by
    intro x y
    obtain ⟨⟨a,j⟩, rfl⟩ := (encode (w k) (k+1)).surjective x
    obtain ⟨⟨b,l⟩, rfl⟩ := (encode (w k) (k+1)).surjective y
    exact (reach (m := w k) (n := k+1) a j (by omega) (by omega)).symm.trans
      (reach b l (by omega) (by omega))

end ReflectedFiber.Applications.StripSpeed
