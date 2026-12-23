/- Adapted from satoof2/sharp-mixing-birkhoff, commit
23f9bca3c1492cffa34dc6cb49937f84a3aa4876, BirkhoffMix/Matrix.lean.
Adapted with permission. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace ReflectedFiber.SquareBridge
open scoped RealInnerProductSpace

abbrev Cell (k : ℕ) := Fin k × Fin k
abbrev E (k : ℕ) := EuclideanSpace ℝ (Cell k)
def d (k : ℕ) := (k - 1)^2

def matrixEquiv (k : ℕ) : Matrix (Fin k) (Fin k) ℝ ≃ₗ[ℝ] E k where
  toFun A := WithLp.toLp 2 fun p => A p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : ℕ}

theorem norm_sq (x : E k) : ‖x‖^2 = ∑ p, x p ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs]

def V (k : ℕ) : Submodule ℝ (E k) where
  carrier := {x | (∀ i, ∑ j, x (i,j) = 0) ∧ ∀ j, ∑ i, x (i,j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    simp [Finset.sum_add_distrib, hx, hx', hy, hy']
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    simp [← Finset.mul_sum, hx, hx']

/-- Complete a line by appending its negative sum. -/
def completeLine (f : Fin k → ℝ) : Fin (k+1) → ℝ :=
  Fin.lastCases (-(∑ i, f i)) f

@[simp] theorem completeLine_castSucc (f : Fin k → ℝ) (i : Fin k) :
    completeLine f i.castSucc = f i := by simp [completeLine]

@[simp] theorem sum_completeLine (f : Fin k → ℝ) : ∑ i, completeLine f i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [completeLine]

private theorem line_ext {f g : Fin (k+1) → ℝ} (hf : ∑ i, f i = 0)
    (hg : ∑ i, g i = 0) (h : ∀ i : Fin k, f i.castSucc = g i.castSucc) : f = g := by
  funext i
  refine Fin.lastCases ?_ h i
  rw [Fin.sum_univ_castSucc] at hf hg
  simp_rw [h] at hf
  exact add_left_cancel (hf.trans hg.symm)

@[simp] theorem completeLine_last (f : Fin k → ℝ) :
    completeLine f (Fin.last k) = -∑ i, f i := by simp [completeLine]

def completeBlock (a : Cell k → ℝ) : V (k+1) :=
  ⟨WithLp.toLp 2 fun p => completeLine
    (fun i => completeLine (fun j => a (i,j)) p.2) p.1, by
    constructor
    · intro i
      induction i using Fin.lastCases with
      | cast i => simp
      | last =>
        simp only [completeLine_last, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        simp
    · intro j
      exact sum_completeLine (fun i => completeLine (fun t => a (i,t)) j)⟩

def blockEquiv (k : ℕ) : V (k+1) ≃ₗ[ℝ] (Cell k → ℝ) where
  toFun x p := x.val (p.1.castSucc,p.2.castSucc)
  invFun := completeBlock
  left_inv x := by
    apply Subtype.ext
    let y := completeBlock (fun p : Cell k => x.val (p.1.castSucc,p.2.castSucc))
    have hr (i : Fin k) : (fun j => y.val (i.castSucc,j)) =
        fun j => x.val (i.castSucc,j) :=
      line_ext (y.property.1 _) (x.property.1 _) (by intro j; simp [y, completeBlock])
    ext ⟨i,j⟩
    exact congrFun (line_ext (f := fun t => y.val (t,j)) (g := fun t => x.val (t,j))
      (y.property.2 j) (x.property.2 j) (fun t => congrFun (hr t) j)) i
  right_inv a := by funext p; simp [completeBlock]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_V (k : ℕ) : Module.finrank ℝ (V k) = d k := by
  cases k with
  | zero =>
    simp [d, Submodule.eq_bot_iff]
    intro x _
    ext p
    exact Fin.elim0 p.1
  | succ n => rw [(blockEquiv n).finrank_eq]; simp [Cell, d, pow_two]


end ReflectedFiber.SquareBridge
