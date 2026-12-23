import ReflectedFiber.Applications.StripSpeed.Labels

namespace ReflectedFiber.Applications.StripSpeed
open Finset
open scoped RealInnerProductSpace
noncomputable section

def A : Fin 4 → ℤ := ![1,-1,0,0]
def B : Fin 4 → ℤ := ![0,0,1,-1]
def G : Fin 4 → ℤ := ![1,-1,-1,1]

theorem prob : D.prob = 1/12 := by
  rw [MoveData.prob, show D.s = 3 by decide]
  norm_num

private theorem moves (f : (Fin 4 → ℤ) → ℝ) :
    ∑ g ∈ D.moves, f g = f A + f B + f G := by
  change ∑ g ∈ ({A,B,G} : Finset _), f g = _
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

def layers (m : ℕ) := (range (m+1)).image (layer m)
theorem inj (m : ℕ) : Function.Injective (layer m) := by
  intro i j h
  simpa [layer] using congrFun h ⟨0,by simp [short]⟩

theorem size (m : ℕ) : (layers m).card = m+1 := by
  rw [layers,card_image_of_injective _ (inj m),card_range]

private theorem jump (m a : ℕ) : layer m a + restr short A = layer m (a+1) := by
  funext ⟨i,hi⟩
  simp [short] at hi
  rcases hi with rfl|rfl <;> simp [layer,restr,A] <;> omega

private theorem diagonal : restr short G = restr short A := by
  funext ⟨i,hi⟩
  simp [short] at hi
  rcases hi with rfl|rfl <;> rfl

private theorem horizontal : restr short B = 0 := by
  funext ⟨i,hi⟩
  simp [short] at hi
  rcases hi with rfl|rfl <;> rfl

private theorem diagInner (l : E 4) : ⟪l,toE G⟫ = ⟪l,toE A⟫ - ⟪l,toE B⟫ := by
  rw [← inner_sub_right]
  congr 1
  ext i
  fin_cases i <;> norm_num [A,B,G]

private theorem sumJump (m : ℕ) (f : (short → ℤ) → ℝ) :
    ∑ y ∈ layers m with y + restr short A ∈ layers m, f y =
      ∑ a ∈ range m, f (layer m a) := by
  rw [sum_filter, layers, sum_image (inj m).injOn, sum_range_succ]
  simp only [jump, mem_image, (inj m).eq_iff, mem_range,
    exists_eq_right, Nat.add_lt_add_iff_right, lt_self_iff_false, ite_false, add_zero]
  exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)

def pair (x y : ℝ) := x^2 + (x-y)^2

theorem cost (m : ℕ) (l : E 4) (f : (short → ℤ) → ℝ) :
    D.cellCost short (layers m) l f =
    (m+1 : ℝ)*⟪l,toE B⟫^2 + ∑ a ∈ range m,
      pair (⟪l,toE A⟫ + f (layer m (a+1)) - f (layer m a)) ⟪l,toE B⟫ := by
  rw [MoveData.cellCost,moves,horizontal,diagonal]
  simp only [add_zero,add_sub_cancel_right,filter_mem_eq_inter,inter_self,
    sum_const, size, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [sumJump, sumJump, add_comm _ ((m+1 : ℝ)*_), add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [jump,diagInner,pair]
  ring

theorem wideCost (l : E 4) (f : ((∅ : Finset (Fin 4)) → ℤ) → ℝ) :
    D.cellCost ∅ {0} l f = ⟪l,toE B⟫^2 + pair ⟪l,toE A⟫ ⟪l,toE B⟫ := by
  rw [MoveData.cellCost,moves,sum_filter,sum_filter,sum_filter]
  simp [show ∀ g, restr (∅ : Finset (Fin 4)) g = 0 from fun _ => Subsingleton.elim _ _,
    diagInner,pair]
  ring
end
end ReflectedFiber.Applications.StripSpeed
