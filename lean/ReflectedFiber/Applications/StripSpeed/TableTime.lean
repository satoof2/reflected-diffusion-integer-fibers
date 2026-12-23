import ReflectedFiber.Applications.StripSpeed.Tables
import ReflectedFiber.Gaussian
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace ReflectedFiber.Applications.StripSpeed
noncomputable section
open Classical
variable {m n : ℕ}

def tableP (h : m ≤ n) : Matrix (Table m n) (Table m n) ℝ := fun p q =>
  if p = q then 1 / 2 + ((6 - Walk.degree (iso h p) : ℕ) : ℝ) * (1 / 12)
  else if transfer p q ∨ transfer q p then 1 / 12 else 0

def time {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α α ℝ) : ℕ :=
  sInf {t : ℕ | (⨆ z, 1 / 2 * ∑ y, |(P ^ t) z y - (Fintype.card α : ℝ)⁻¹|) ≤ 1 / 4}

def tableTime (h : m ≤ n) : ℕ :=
  letI := Fintype.ofEquiv _ (rectangle h).symm
  time (tableP h)

theorem transport {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P : Matrix β β ℝ) (Q : Matrix α α ℝ)
    (h : ∀ x y, P (e x) (e y) = Q x y) : time Q = time P := by
  have he : Q = Matrix.reindexAlgEquiv ℝ ℝ e.symm P := Matrix.ext fun x y => (h x y).symm
  unfold time
  congr 1
  ext t
  simp only [Set.mem_setOf_eq,he,← map_pow,Fintype.card_congr e]
  suffices (⨆ z, 1 / 2 * ∑ y, |(P ^ t) (e z) (e y) - (Fintype.card β : ℝ)⁻¹|) =
      (⨆ z, 1 / 2 * ∑ y, |(P ^ t) z y - (Fintype.card β : ℝ)⁻¹|) by rw [show
        Matrix.reindexAlgEquiv ℝ ℝ e.symm (P ^ t) = fun x y => (P ^ t) (e x) (e y) from rfl,this]
  rw [← e.surjective.iSup_comp (fun z => 1 / 2 * ∑ y, |(P ^ t) z y - (Fintype.card β : ℝ)⁻¹|)]
  exact iSup_congr fun z => congrArg (fun r : ℝ => 1 / 2 * r)
    (Equiv.sum_comp e (fun y => |(P ^ t) (e z) y - (Fintype.card β : ℝ)⁻¹|))

theorem table_eq (w : ℕ → ℕ) (k : ℕ) (h : w k ≤ k+1) :
    tableTime h = (family w).mixTime k (1/4) := by
  letI := Fintype.ofEquiv _ (rectangle h).symm
  let e : Table (w k) (k+1) ≃ (family w).State k := iso h
  refine transport e ((family w).P k) (tableP h) ?_
  intro p q
  rw [FiberFamily.P,Gaussian.P_eq_transition]
  exact probability h p q
end
end ReflectedFiber.Applications.StripSpeed
