import ReflectedFiber.Applications.SquareMesh.Metric
import ReflectedFiber.Applications.ThinMargins.TableData
import ReflectedFiber.GaussianHeat

/-! The square tables as fibers of one fixed `MoveData`, with the same states, graph distance and
transition matrix. This connects chapter 73 (meshes.tex 153–290) with the general theorems. -/
noncomputable section
namespace ReflectedFiber.SquareMesh
open FiberMix FiberMix.Rect Finset Filter ThinMargins

private theorem pow_transport {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (e : X ≃ Y) (A : Matrix X X ℝ) (B : Matrix Y Y ℝ)
    (h : ∀ x y, A x y = B (e x) (e y)) (t : ℕ) (x y : X) : (A^t) x y = (B^t) (e x) (e y) := by
  induction t generalizing y with
  | zero => simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff]
  | succ t ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
    exact sum_congr rfl fun v _ => by rw [ih v, h]

variable (k : ℕ) [Nontrivial (Fin k)]

theorem side : 2 ≤ k := by
  have : 1 < k := by simpa using Fintype.one_lt_card (α := Fin k)
  exact this

/-- The constraint matrix and the unit rectangles, reindexed by `Fin`. -/
abbrev data : MoveData (k+k) (k*k) := tableMoveData k k (side k) (side k)

abbrev rhs (n : ℕ) : Fin (k+k) → ℤ := tableRhs (margin k n) (margin k n)

def states (n : ℕ) : (data k).fiber (rhs k n) ≃ Point k n :=
  tableFiberEquiv (side k) (side k) (margin k n) (margin k n)

@[simp] theorem states_val {n : ℕ} (z : (data k).fiber (rhs k n)) (p : Fin k × Fin k) :
    (states k n z).val p = z.1 (cellEquiv k k p) := rfl

/-- The two move graphs agree. -/
def graphIso (n : ℕ) : (data k).fiberGraph (rhs k n) ≃g
    graph (marginMat (Fin k) (Fin k)) (rectMoves (Fin k) (Fin k))
      (margins (margin k n) (margin k n)) where
  toEquiv := states k n
  map_rel_iff' := by
    intro z w
    classical
    rw [graph_adj, MoveData.fiberGraph_adj]
    simp only [Adj, mem_signed, data, tableMoveData, mem_image]
    have h1 : vecOfTable ((states k n w).val - (states k n z).val) = w.1 - z.1 := by
      funext a
      obtain ⟨p,rfl⟩ := (cellEquiv k k).surjective a
      simp [vecOfTable]
    have h2 : vecOfTable (-((states k n w).val - (states k n z).val)) = z.1 - w.1 := by
      rw [vecOfTable_neg, h1, neg_sub]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨_, h, h1⟩
      · exact Or.inr ⟨_, h, h2⟩
    · rintro (⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩)
      · exact Or.inl (vecOfTable_injective k k (hvw.trans h1.symm) ▸ hv)
      · exact Or.inr (vecOfTable_injective k k (hvw.trans h2.symm) ▸ hv)

theorem states_dist {n : ℕ} (z w : (data k).fiber (rhs k n)) :
    FiberMix.d (rectMoves (Fin k) (Fin k)) (states k n z) (states k n w) =
      ((data k).fiberGraph (rhs k n)).dist z w := (graphIso k n).dist_eq z w

/-- The two walks have the same transition matrix. -/
theorem states_P {n : ℕ} (hn : 0 < n)
    (z w : (data k).fiber (rhs k n)) :
    (data k).P (rhs k n) z w = (mesh k n hn).P (states k n z) (states k n w) := by
  classical
  let _ : Fintype ((data k).fiber (rhs k n)) :=
    (tableFiber_finite (side k) (side k) (margin k n) (margin k n)).fintype
  let Q : Matrix ((data k).fiber (rhs k n)) ((data k).fiber (rhs k n)) ℝ :=
    fun z w => (mesh k n hn).P (states k n z) (states k n w)
  have h : Q = Walk.transition (data k) (rhs k n) := by
    refine Walk.eq_transition (fun z w hzw => ?_) fun z => ?_
    · have hiff := (graphIso k n).map_rel_iff (a := z) (b := w)
      split_ifs with ha
      · have hadj : Adj (rectMoves (Fin k) (Fin k)) (states k n z) (states k n w) :=
          (graph_adj _ _ _).1 (hiff.2 ha)
        refine (edgeWeight k n hn _ _ hadj).trans ?_
        rw [tableMoveData_s]; push_cast; ring
      · exact slice_P_eq_zero_of_not_adj (mesh k n hn) ((states k n).injective.ne hzw)
          fun h => ha (hiff.1 h)
    · exact ((states k n).sum_comp fun y => (mesh k n hn).P (states k n z) y).trans
        ((mesh k n hn).P.row_sum _)
  rw [Gaussian.P_eq_transition, ← h]

/-- Families of square tables with scale `L m` and margin `N m`. -/
def family (L N : ℕ → ℕ) (hL : ∀ m, 0 < L m) (hlim : Tendsto L atTop atTop) :
    FiberFamily (data k) :=
  tableFamily (side k) (side k) L hL hlim (fun m => margin k (N m)) (fun m => margin k (N m))
    fun _ => rfl

section
variable {L N : ℕ → ℕ} {hL : ∀ m, 0 < L m} {hlim : Tendsto L atTop atTop}

/-- The identification of the states of the family with the tables. -/
def toPoint (m : ℕ) : (family k L N hL hlim).State m ≃ Point k (N m) := states k (N m)

theorem toPoint_dist (m : ℕ) (z w : (family k L N hL hlim).State m) :
    FiberMix.d (rectMoves (Fin k) (Fin k)) (toPoint k m z) (toPoint k m w) =
      ((family k L N hL hlim).graph m).dist z w := states_dist k z w

theorem toPoint_card (m : ℕ) :
    (family k L N hL hlim).card m = Fintype.card (Point k (N m)) :=
  Fintype.card_congr (toPoint k m)

theorem toPoint_pow (m : ℕ) (hn : 0 < N m) (t : ℕ) (z w : (family k L N hL hlim).State m) :
    ((family k L N hL hlim).P m ^ t) z w =
      ((mesh k (N m) hn).P ^ t) (toPoint k m z) (toPoint k m w) :=
  pow_transport (toPoint k m) _ _ (states_P k hn) t z w

theorem toPoint_density (m : ℕ) (hn : 0 < N m) (t : ℕ) (z w : (family k L N hL hlim).State m) :
    (family k L N hL hlim).density m t z w =
      ((mesh k (N m) hn).M : ℝ) * ((mesh k (N m) hn).P ^ t) (toPoint k m z) (toPoint k m w) := by
  rw [FiberFamily.density, toPoint_pow k m hn, toPoint_card]
  rfl
end

/-- One fixed margin `n` as a family, for estimates that are uniform over all fibers. -/
abbrev single (n : ℕ) : FiberFamily (data k) :=
  family k (fun m => m+1) (fun _ => n) (fun m => m.succ_pos) (tendsto_add_atTop_nat 1)

end ReflectedFiber.SquareMesh
