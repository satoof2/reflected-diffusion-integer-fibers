import ReflectedFiber.Applications.StripSpeed.Extraction
import ReflectedFiber.Applications.StripSpeed.Axis
namespace ReflectedFiber.Applications.StripSpeed
open scoped RealInnerProductSpace
noncomputable section

def speed (m : ℕ) : ℝ := (3 * (m : ℝ) + 2) / (24 * (m + 1))

theorem speed_pos (m : ℕ) : 0 < speed m := by unfold speed; positivity

private theorem half (y : ℝ) : pair (y/2) y = y^2/2 := by unfold pair; ring

private theorem lower (x y : ℝ) : y^2/2 ≤ pair x y := by
  unfold pair
  nlinarith [sq_nonneg (2*x-y)]

theorem leastFixed (m : ℕ) (v : axis) :
    IsLeast (D.cellValues axis short (layers m) v) (speed m * ⟪unitOp v,v⟫) := by
  rw [unitForm]
  have eq (y : ℝ) : speed m * y^2 =
      (1/12 : ℝ) / (m+1) * ((m+1)*y^2 + m*(y^2/2)) := by
    unfold speed
    field_simp
    ring
  rw [eq]
  constructor
  · obtain ⟨l,h,e⟩ := optimal v
    refine ⟨l,0,h,?_⟩
    rw [prob,size,cost,e,← projected h]
    simp [half]
  · rintro _ ⟨l,f,h,rfl⟩
    rw [prob,size,cost,← projected h,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add_right
    simpa using Finset.sum_le_sum (s := Finset.range m) (fun a _ =>
      lower (⟪l,toE A⟫ + f (layer m (a+1)) - f (layer m a)) ⟪l,toE B⟫)

theorem leastWide (v : axis) :
    IsLeast (D.cellValues axis ∅ {0} v) ((1/8 : ℝ) * ⟪unitOp v,v⟫) := by
  rw [unitForm]
  constructor
  · obtain ⟨l,h,e⟩ := optimal v
    refine ⟨l,0,h,?_⟩
    rw [prob,wideCost,e,half,← projected h]
    norm_num
    <;> ring
  · rintro _ ⟨l,f,h,rfl⟩
    rw [prob,wideCost,← projected h]
    norm_num
    linarith [lower ⟪l,toE A⟫ ⟪l,toE B⟫]

theorem positive {a : ℝ} (ha : 0 < a) : Body.IsPosDef (a • unitOp) where
  symm v w := (real_inner_smul_left (unitOp v) w a).trans
    ((congrArg (a * ·) (unitPos.symm v w)).trans (real_inner_smul_right v (unitOp w) a).symm)
  pos v hv := lt_of_lt_of_eq (mul_pos ha (unitPos.pos v hv))
    (real_inner_smul_left (unitOp v) v a).symm
end
end ReflectedFiber.Applications.StripSpeed
