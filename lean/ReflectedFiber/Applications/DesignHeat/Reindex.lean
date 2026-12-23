import ReflectedFiber.Applications.Clocks
import FiberMix.Two

/-!
# A slice with arbitrary index types as a single fiber

The families of the paper are indexed by `Fin m` and `Fin n`. A slice of FiberMix over finite types
is relabelled here without changing its walk.

* `fiber`: the relabelled fiber.
* `mixTime_fiber`: its mixing time is the first time at which the worst distance of the original walk
  is at most `ε`.
-/

noncomputable section

namespace ReflectedFiber.DesignHeat

open Finset FiberMix

variable {X Y : Type} [Fintype X] [Fintype Y] {A : Matrix Y X ℤ}
  (B : Moves A) {m n : ℕ} (e : Fin n ≃ X) (f : Fin m ≃ Y)

/-- Relabelled vectors. -/
def vec (v : X → ℤ) : Fin n → ℤ := v ∘ e

omit [Fintype X] in
theorem vec_injective : Function.Injective (vec e) :=
  fun _ _ h => funext (e.surjective.forall.mpr (congrFun h))

/-- The relabelled matrix. -/
def mat (A : Matrix Y X ℤ) : Matrix (Fin m) (Fin n) ℤ := A.submatrix f e

omit [Fintype Y] in
theorem mat_mulVec (v : X → ℤ) : (mat e f A).mulVec (vec e v) = vec f (A.mulVec v) := by
  funext i
  exact e.sum_comp (fun j => A (f i) j * v j)

/-- The relabelled moves. -/
def moves : Moves (mat e f A) := by
  classical
  refine ⟨B.val.image (vec e), B.property.1.image _, ?_⟩
  intro g hg
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
  obtain ⟨hn, hk, hs⟩ := B.property.2 v hv
  refine ⟨fun h => hn (vec_injective e (a₂ := 0) h), by rw [mat_mulVec, hk]; rfl, ?_⟩
  intro h
  obtain ⟨w, hw, he⟩ := mem_image.mp h
  exact hs ((show w = -v from vec_injective e he) ▸ hw)

omit [Fintype Y] in
theorem mem_moves {g : Fin n → ℤ} : g ∈ (moves B e f).val ↔ ∃ v ∈ B.val, vec e v = g := by
  classical
  exact mem_image

omit [Fintype Y] in
theorem card_moves : (moves B e f).val.card = B.val.card := by
  classical
  exact card_image_of_injective _ (vec_injective e)

/-- The relabelled states. -/
def states (b : Y → ℤ) : State A b ≃ State (mat e f A) (vec f b) :=
  Equiv.ofBijective (fun x => ⟨vec e x.val, fun i => x.property.1 (e i),
    by rw [mat_mulVec, x.property.2]⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (vec_injective e (congrArg Subtype.val h))
    · intro y
      have hy : vec e (y.val ∘ e.symm) = y.val := funext fun i => by simp [vec]
      exact ⟨⟨y.val ∘ e.symm, fun i => y.property.1 (e.symm i), vec_injective f
        (by rw [← mat_mulVec (A := A) e f (y.val ∘ e.symm), hy, y.property.2])⟩, Subtype.ext hy⟩

omit [Fintype Y] in
theorem states_apply (b : Y → ℤ) (x : State A b) (i : Fin n) :
    (states e f b x).1 i = x.1 (e i) := rfl

omit [Fintype Y] in
theorem adj {b : Y → ℤ} (x y : State A b) :
    Adj (moves B e f) (states e f b x) (states e f b y) ↔ Adj B x y := by
  classical
  simp only [Adj, mem_signed]
  change vec e (y.val - x.val) ∈ B.val.image (vec e) ∨
    vec e (-(y.val - x.val)) ∈ B.val.image (vec e) ↔ _
  simp only [Finset.mem_image, (vec_injective e).eq_iff, exists_eq_right]

variable {B}

/-- The relabelled slice. -/
def slice (T : Slice A B) : Slice (mat e f A) (moves B e f) where
  b := vec f T.b
  good := by
    let E := states (A := A) e f T.b
    let G' : graph A B T.b ≃g graph _ (moves B e f) (vec f T.b) :=
      ⟨E, by intro x y; rw [graph_adj, graph_adj]; exact adj B e f x y⟩
    exact ⟨Finite.of_equiv _ E, E.symm.nontrivial, G'.connected_iff.mp T.connected⟩

/-- Relabelling does not change the walk. -/
def modelEquiv (T : Slice A B) : ModelEquiv T.P (slice e f T).P :=
  ModelEquiv.of_offDiag
    (show State A T.b ≃ State (mat e f A) (slice e f T).b from states e f T.b) fun x y hxy => by
    classical
    have : Finite (State (mat e f A) (vec f T.b)) := (slice e f T).finite
    have hn := (states e f T.b).injective.ne hxy
    change P (moves B e f) _ (states e f T.b x) (states e f T.b y) = P B _ x y
    by_cases ha' : Adj B x y
    · rw [P_of_adj ((adj B e f x y).2 ha'), P_of_adj ha', card_moves]
    · unfold P
      rw [P_w_apply, P_w_apply, ite_eq_right hn, ite_eq_right hxy,
        K_w_of_not_adj _ hn (mt (adj B e f x y).1 ha'), K_w_of_not_adj _ hxy ha']

/-- The relabelled fiber. -/
def fiber (T : Slice A B) : SingleFiber (MoveData.ofMoves (mat e f A) (moves B e f)) :=
  SingleFiber.ofSlice (D := MoveData.ofMoves (mat e f A) (moves B e f)) (slice e f T)

omit [Fintype Y] in
theorem fiber_rhs (T : Slice A B) : (fiber e f T).rhs = vec f T.b := rfl

/-- The mixing time of a slice: the first time at which the worst distance is at most `ε`. -/
def sliceTime (T : Slice A B) (ε : ℝ) : ℕ := sInf {t | FiberMix.worstTV T.P t ≤ ε}

omit [Fintype Y] in
theorem sliceTime_eq_of_hit {T : Slice A B} {ε : ℝ} {t : ℕ} (h : Hit T.P ε t) :
    sliceTime T ε = t :=
  le_antisymm (Nat.sInf_le h.1) (le_csInf ⟨t, h.1⟩ fun s hs => by
    by_contra hlt
    exact absurd hs (not_le.2 (h.2 s (not_le.1 hlt))))

omit [Fintype Y] in
theorem mixTime_fiber (T : Slice A B) (ε : ℝ) :
    (fiber e f T).mixTime (fiber e f T).P ε = sliceTime T ε := by
  have h : 1 < (fiber e f T).card := SingleFiber.one_lt_card_ofSlice
    (D := MoveData.ofMoves (mat e f A) (moves B e f)) (slice e f T)
  rw [SingleFiber.mixTime, sliceTime]
  congr 1
  ext t
  have h1 := SingleFiber.worstTV_slice_P (S := fiber e f T) h t
  have h2 := (modelEquiv e f T).worstTV_eq t
  change (fiber e f T).worstTV _ t ≤ ε ↔ _
  rw [← h1]
  exact iff_of_eq (congrArg (· ≤ ε) h2)

end ReflectedFiber.DesignHeat
