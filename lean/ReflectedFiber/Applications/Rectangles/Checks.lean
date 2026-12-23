import ReflectedFiber.Applications.Rectangles

open FiberMix FiberMix.TwoExamples ReflectedFiber.Rectangles

example (n : ℕ) :
    twoWidth (triRow n) (triCol n) (3*n) = n ∧
    twoWidth (hexRow n) (hexCol n) (6*n) = 2*n ∧
    ∀ H, 2*n ≤ H → twoWidth (forcedMargin H n) (forcedMargin H n) (H+2*n) = 2*n :=
  ⟨triangle_width n, hex_width n, fun _ h => forced_width h⟩

-- With (0,0) forbidden, the unit margins force the other diagonal.
example (x : Rect.Table (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1))
    (h : x.val (0,0) = 0) : x.val (0,1) = 1 := by
  simpa [Fin.sum_univ_two, h] using Rect.Table.row x 0

#check endpoints
#print axioms endpoints
#check twoWay
#print axioms twoWay
#check Rect.exists_rect_step
#print axioms Rect.exists_rect_step
#check Rect.exists_walk_two_mul_le
#print axioms Rect.exists_walk_two_mul_le
#check Rect.D_le_R
#print axioms Rect.D_le_R
#check Rect.two_mul_R_le
#print axioms Rect.two_mul_R_le
#check rect_injOn_quads
#print axioms rect_injOn_quads
#check card_rectSet
#print axioms card_rectSet
#check triangle_card
#print axioms triangle_card
#check hex_card
#print axioms hex_card
#check forced_topLeft_bounds
#print axioms forced_topLeft_bounds
#check forcedModelEquiv_P
#print axioms forcedModelEquiv_P
#check hex6_disconnected_by_rectangles
#print axioms hex6_disconnected_by_rectangles
#check hex6_dist_and_R
#print axioms hex6_dist_and_R
