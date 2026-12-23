import ReflectedFiber.Applications.UniformOrder
import FiberMix.Two

/-!
# Fibers with arbitrary finite index types

`MoveData m n` and `SingleFiber` use the index types `Fin m` and `Fin n`. Networks and slack
matrices have rows and columns indexed by vertices, arcs and constraints. For a matrix
`A : Matrix Y X ℤ` with moves `B` this file provides

* `data B : MoveData |Y| |X|`, obtained by numbering `X` and `Y`;
* `fiberEquiv B b`, the bijection of the two fibers, `single T`, the fiber as a `SingleFiber`, and
  `singleEquiv T`, the bijection of its states;
* `width_single`, `dist_single`, `kernel_single`, `hit_single`: width, graph distance, half-lazy
  kernel and thresholds agree.
* `uniform`: the estimates of `UniformOrder.uniform_order` with constants depending on `A, B`.
-/

noncomputable section

namespace ReflectedFiber.NetworkWidth

open FiberMix Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ} (B : Moves A)

/-- Numbering of the coordinates of a vector. -/
def renumber (v : X → ℤ) : Fin (Fintype.card X) → ℤ := v ∘ (Fintype.equivFin X).symm

@[simp] theorem renumber_apply (v : X → ℤ) (i : X) : renumber v (Fintype.equivFin X i) = v i := by
  simp [renumber]

theorem renumber_injective : Function.Injective (renumber (X := X)) :=
  fun _ _ h => funext ((Fintype.equivFin X).symm.surjective.forall.2 (congrFun h))

theorem renumber_surjective : Function.Surjective (renumber (X := X)) :=
  fun w => ⟨w ∘ Fintype.equivFin X, funext fun i => by simp [renumber]⟩

theorem renumber_mulVec (v : X → ℤ) :
    (A.submatrix (Fintype.equivFin Y).symm (Fintype.equivFin X).symm).mulVec (renumber v) =
      renumber (A.mulVec v) :=
  funext fun i => (Fintype.equivFin X).symm.sum_comp fun j => A ((Fintype.equivFin Y).symm i) j * v j

/-- The matrix `A` and the moves `B` with numbered rows and columns. -/
def data : MoveData (Fintype.card Y) (Fintype.card X) := by
  classical
  exact
  { A := A.submatrix (Fintype.equivFin Y).symm (Fintype.equivFin X).symm
    moves := B.val.image renumber
    moves_nonempty := B.property.1.image _
    ne_zero := by
      intro g hg h
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      exact (B.property.2 v hv).1 (renumber_injective (a₂ := 0) h)
    mulVec_eq_zero := by
      intro g hg
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      rw [renumber_mulVec, (B.property.2 v hv).2.1]
      rfl
    neg_notMem := by
      intro g hg h
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      obtain ⟨w, hw, he⟩ := mem_image.1 h
      exact (B.property.2 v hv).2.2 ((show w = -v from renumber_injective he) ▸ hw) }

theorem mem_data_moves {v : X → ℤ} : renumber v ∈ (data B).moves ↔ v ∈ B.val := by
  classical
  exact renumber_injective.mem_finset_image

theorem card_data_moves : (data B).s = B.val.card := by
  classical
  exact card_image_of_injective _ renumber_injective

/-- The fiber with numbered coordinates. -/
def fiberEquiv (b : Y → ℤ) : State A b ≃ (data B).fiber (renumber b) :=
  Equiv.ofBijective (fun x => ⟨renumber x.1, fun i => x.2.1 _,
    (renumber_mulVec x.1).trans (congrArg renumber x.2.2)⟩) <| by
    refine ⟨fun _ _ h => Subtype.ext (renumber_injective (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨v, hv⟩ := renumber_surjective y.1
    refine ⟨⟨v, fun i => ?_, renumber_injective ?_⟩, Subtype.ext hv⟩
    · rw [← renumber_apply v i, hv]
      exact y.2.1 _
    · rw [← renumber_mulVec, hv]
      exact y.2.2

@[simp] theorem fiberEquiv_val {b : Y → ℤ} (x : State A b) :
    (fiberEquiv B b x).1 = renumber x.1 := rfl

theorem fiberEquiv_adj {b : Y → ℤ} (x y : State A b) :
    ((data B).fiberGraph (renumber b)).Adj (fiberEquiv B b x) (fiberEquiv B b y) ↔
      (graph A B b).Adj x y := by
  rw [graph_adj, Adj, mem_signed, neg_sub, ← mem_data_moves, ← mem_data_moves]
  rfl

/-- The graph isomorphism. -/
def graphIso (b : Y → ℤ) : graph A B b ≃g (data B).fiberGraph (renumber b) :=
  ⟨fiberEquiv B b, fiberEquiv_adj B _ _⟩

variable {B} (T : Slice A B)

/-- A nontrivial connected fiber as a `SingleFiber`. -/
def single : SingleFiber (data B) where
  rhs := renumber T.b
  finite := Finite.of_equiv _ (fiberEquiv B T.b)
  nonempty := by
    obtain ⟨x⟩ := T.nontrivial.to_nonempty
    exact ⟨_, (fiberEquiv B T.b x).2⟩
  preconnected := ((graphIso B T.b).connected_iff.1 T.connected).preconnected

/-- The states of `single T`. -/
def singleEquiv : State A T.b ≃ (single T).State := fiberEquiv B T.b

@[simp] theorem singleEquiv_val (x : State A T.b) : (singleEquiv T x).1 = renumber x.1 := rfl

theorem one_lt_card_single : 1 < (single T).card :=
  (SingleFiber.one_lt_card_iff _).2 (singleEquiv T).symm.nontrivial

theorem card_single : (single T).card = Fintype.card (State A T.b) :=
  (Fintype.card_congr (singleEquiv T)).symm

theorem supAbs_single (x y : State A T.b) :
    Geometry.supAbs ((singleEquiv T x).1 - (singleEquiv T y).1) = δ x y := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      le_sup (f := fun j => ((x.1 - y.1) j).natAbs) (mem_univ ((Fintype.equivFin X).symm i))
  · refine Finset.sup_le fun j _ => ?_
    have h := le_sup (f := fun i => (((singleEquiv T x).1 - (singleEquiv T y).1) i).natAbs)
      (mem_univ (Fintype.equivFin X j))
    simp only [Pi.sub_apply, singleEquiv_val, renumber_apply] at h
    exact h

theorem width_single : (single T).width = T.D := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := (singleEquiv T).surjective x
    obtain ⟨y, rfl⟩ := (singleEquiv T).surjective y
    rw [supAbs_single]
    exact δ_le_D x y
  · refine Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
    exact (supAbs_single T x y).ge.trans (SingleFiber.supAbs_le_width _ _)

theorem dist_single (x y : State A T.b) :
    (single T).graph.dist (singleEquiv T x) (singleEquiv T y) = d B x y :=
  (graphIso B T.b).dist_eq x y

/-- The half-lazy kernels agree. -/
theorem kernel_single : KernelConj (singleEquiv T) T.P (single T).kernelP := by
  classical
  refine KernelConj.of_offDiag fun x y hxy => ?_
  have hne := (singleEquiv T).injective.ne hxy
  have hadj : ((data B).fiberGraph (single T).rhs).Adj (singleEquiv T x) (singleEquiv T y) ↔
      Adj B x y := (fiberEquiv_adj B x y).trans (graph_adj B x y)
  have h1 := (data B).P_apply_of_ne hne
  rw [MoveData.prob, card_data_moves] at h1
  refine h1.trans ?_
  change _ = P B T.b x y
  by_cases h : Adj B x y
  · rw [P_of_adj h, ite_eq_left (hadj.2 h)]
  · rw [ite_eq_right (mt hadj.1 h)]
    unfold P
    rw [P_w_apply, ite_eq_right hxy, K_w_of_not_adj _ hxy h]
    norm_num

/-- `mixTime` is the threshold of the original fiber. -/
theorem hit_single {ε : ℝ} (hε : 0 < ε) {t : ℕ} :
    letI := T.nontrivial.to_nonempty
    Hit T.P ε t ↔ (single T).mixTime (single T).P ε = t := by
  have := T.nontrivial.to_nonempty
  rw [← (single T).hit_P_iff hε]
  exact (hit_equiv (kernel_single T) ε t).symm

/-- The gap `1 - λ₂` of the half-lazy kernel. -/
def fiberGap {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) (h : 1 < S.card) : ℝ :=
  1 - (D.P_isHermitian S.rhs).eigenvalues₀ ⟨1, h⟩

/-- The three estimates of th:main for one fiber, relative to a width `W`. -/
def Order {m n : ℕ} {D : MoveData m n} (S : SingleFiber D) (h : 1 < S.card) (W : ℕ)
    (c C d₀ : ℝ) : Prop :=
  Between c C (fiberGap S h) ((W : ℝ) ^ 2)⁻¹ ∧
  Between c C (S.mixTime S.P (1 / 4) : ℝ) ((W : ℝ) ^ 2) ∧
  (d₀ ≤ W → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    Between c C (S.mixTime S.P ε : ℝ) ((W : ℝ) ^ 2 * Real.log (1 / ε)))

/-- `UniformOrder.uniform_order` for arbitrary finite index types. The constants depend only on
`A` and `B`. -/
theorem uniform (A : Matrix Y X ℤ) (B : Moves A) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ T : Slice A B, Order (single T) (one_lt_card_single T) T.D c C d₀ := by
  obtain ⟨c, C, d₀, hc, hC, hd, h⟩ := UniformOrder.uniform_order (data B)
  refine ⟨c, C, d₀, hc, hC, hd, fun T => ?_⟩
  have := h (single T) (one_lt_card_single T)
  rw [width_single] at this
  exact this

end ReflectedFiber.NetworkWidth
