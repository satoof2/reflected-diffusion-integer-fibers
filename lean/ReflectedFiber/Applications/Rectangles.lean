import ReflectedFiber.Applications.UniformOrder
import FiberMix.TwoExamples
import FiberMix.Support

/-! Two-way tables, families.tex (co:two) and benchmarks.tex §§1–3. -/
noncomputable section
namespace ReflectedFiber.Rectangles
open FiberMix Finset

private theorem fin_order {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Moves A) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : Slice A B, Time T.P (1/4) a b ((T.D : ℝ)^2) := by
  obtain ⟨a,b,_,ha,hb,_,h⟩ := UniformOrder.uniform_order (MoveData.ofMoves A B)
  refine ⟨a,b,ha,hb,fun T => ?_⟩
  let S := SingleFiber.ofSlice (D := MoveData.ofMoves A B) T
  have hS : 1 < S.card := SingleFiber.one_lt_card_ofSlice (D := MoveData.ofMoves A B) T
  exact ⟨_, (S.hit_slice_P hS (by norm_num : (0 : ℝ) < 1/4)).2 rfl, (h S hS).2.1⟩

section Transport
variable {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ}
  (B : Moves A) {m n : ℕ} (e : Fin n ≃ X) (f : Fin m ≃ Y)

private def vec (v : X → ℤ) : Fin n → ℤ := v ∘ e

omit [Fintype X] in
private theorem inj : Function.Injective (vec e) :=
  fun _ _ h => funext (e.surjective.forall.mpr (congrFun h))

private def mat (A : Matrix Y X ℤ) := A.submatrix f e

omit [Fintype Y] in
private theorem mul (v : X → ℤ) :
    (mat e f A).mulVec (vec e v) = vec f (A.mulVec v) := by
  funext i
  exact e.sum_comp (fun j => A (f i) j * v j)

private def moves : Moves (mat e f A) := by
  classical
  refine ⟨B.val.image (vec e), B.property.1.image _, ?_⟩
  intro g hg
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
  obtain ⟨hn,hk,hs⟩ := B.property.2 v hv
  refine ⟨fun h => hn (inj e (a₂ := 0) h), by rw [mul,hk]; rfl, ?_⟩
  intro h
  obtain ⟨w,hw,he⟩ := mem_image.mp h
  exact hs ((show w = -v from inj e he) ▸ hw)

private def states (b : Y → ℤ) : State A b ≃ State (mat e f A) (vec f b) :=
  Equiv.ofBijective (fun x => ⟨vec e x.val, fun i => x.property.1 (e i),
    by rw [mul,x.property.2]⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (inj e (congrArg Subtype.val h))
    · intro y
      have hy : vec e (y.val ∘ e.symm) = y.val := funext fun i => by simp [vec]
      exact ⟨⟨y.val ∘ e.symm, fun i => y.property.1 (e.symm i), inj f (by rw [← mul (A := A) e f (y.val ∘ e.symm),hy,y.property.2])⟩,
        Subtype.ext hy⟩

omit [Fintype Y] in
private theorem adj {b : Y → ℤ} (x y : State A b) :
    Adj (moves B e f) (states e f b x) (states e f b y) ↔ Adj B x y := by
  classical
  simp only [Adj, mem_signed]
  change vec e (y.val - x.val) ∈ B.val.image (vec e) ∨
    vec e (-(y.val - x.val)) ∈ B.val.image (vec e) ↔ _
  simp only [Finset.mem_image, (inj e).eq_iff, exists_eq_right]

private theorem order (A : Matrix Y X ℤ) (B : Moves A) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : Slice A B, Time T.P (1/4) a b ((T.D : ℝ)^2) := by
  classical
  let u := (Fintype.equivFin X).symm
  let v := (Fintype.equivFin Y).symm
  let C := moves B u v
  obtain ⟨a,b,ha,hb,h⟩ := fin_order _ C
  refine ⟨a,b,ha,hb,fun T => ?_⟩
  let E := states (A := A) u v T.b
  let G : graph A B T.b ≃g graph _ C (vec v T.b) :=
    ⟨E, by intro x y; rw [graph_adj, graph_adj]; exact adj B u v x y⟩
  let : Finite (State (mat u v A) (vec v T.b)) := Finite.of_equiv _ E
  let U : Slice _ C := ⟨_, Finite.of_equiv _ E, E.symm.nontrivial, G.connected_iff.mp T.connected⟩
  have hw : U.D = T.D := by
    apply le_antisymm
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨x,rfl⟩ := E.surjective x
      obtain ⟨y,rfl⟩ := E.surjective y
      exact natAbs_le_D x y (u i)
    · apply (width_le_iff _ _ _).2
      intro x _ y _ i
      obtain ⟨i,rfl⟩ := u.surjective i
      exact natAbs_le_D (E x) (E y) i
  have M : ModelEquiv T.P U.P := ModelEquiv.of_offDiag E fun x y hxy => by
    have hn := E.injective.ne hxy
    change P C _ (E x) (E y) = P B _ x y
    by_cases ha' : Adj B x y
    · rw [P_of_adj ((adj B u v x y).2 ha'), P_of_adj ha']
      have hc : C.val.card = B.val.card := card_image_of_injective _ (inj u)
      rw [hc]
    · unfold P
      rw [P_w_apply, P_w_apply, ite_eq_right hn, ite_eq_right hxy,
        K_w_of_not_adj _ hn (mt (adj B u v x y).1 ha'), K_w_of_not_adj _ hxy ha']
  have : Nonempty (State (mat u v A) U.b) := U.nontrivial.to_nonempty
  exact (M.time_iff _ _ _ _).mp (hw ▸ h U)
end Transport

open Rect
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {r : I → ℕ} {c : J → ℕ} {N : ℕ}

/-- Both optima are attained separately, including for zero margins. -/
theorem endpoints (hr : ∑ i, r i = N) (hc : ∑ j, c j = N) (i : I) (j : J) :
    (∀ x : Table r c, ↑(r i + c j - N : ℕ) ≤ x.val (i,j) ∧
      x.val (i,j) ≤ ↑(min (r i) (c j))) ∧
    (∃ x : Table r c, x.val (i,j) = ↑(r i + c j - N : ℕ)) ∧
    (∃ x : Table r c, x.val (i,j) = ↑(min (r i) (c j))) := by
  refine ⟨fun x => ?_, exists_cell_eq_lower hr hc i j, exists_cell_eq_upper hr hc i j⟩
  have h := cell_ge_lower x i j
  rw [← Nat.cast_sum, hr] at h
  have := Table.nonneg x (i,j)
  exact ⟨by omega, by simpa using cell_le_min x i j⟩

/-- co:two, with constants chosen before the margins. -/
theorem twoWay (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [LinearOrder I] [LinearOrder J] [Nontrivial I] [Nontrivial J] :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (N : ℕ) (r : I → ℕ) (c : J → ℕ) (hr : ∑ i, r i = N) (hc : ∑ j, c j = N),
        D (marginMat I J) (margins r c) =
          min (min (univ.sup r) (univ.sup c)) (min (N - univ.sup r) (N - univ.sup c)) ∧
        (graph (marginMat I J) (rectMoves I J) (margins r c)).Connected ∧
        ∀ h : 1 < Fintype.card (Table r c),
          Time (twoSlice hr hc h).P (1/4) a b ((twoWidth r c N : ℝ)^2) := by
  obtain ⟨a,b,ha,hb,H⟩ := order _ (rectMoves I J)
  refine ⟨a,b,ha,hb,fun N r c hr hc => ?_⟩
  let := two_nonempty hr hc
  refine ⟨two_D_eq_width hr hc, Rect.connected, fun h => ?_⟩
  rw [← twoSlice_D hr hc h]
  exact H _

end ReflectedFiber.Rectangles
