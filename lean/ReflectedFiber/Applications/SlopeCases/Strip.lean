import ReflectedFiber.Consequences.Collapse

/-!
# Fibers of constant width along `L b + c`

`x + y = h`, `z = L`. The slope body is the point `(0, 0, 1)`, but the fibers have width `h` for all
`L`. So a point as slope body does not mean one-point fibers; compare `Dilation.card_eq_one` for
`c = 0`.
-/

noncomputable section

open Filter Set Topology
open ReflectedFiber.Contract (slopeBody IsAffine)
open ReflectedFiber.Collapse (width width_le_iff)

namespace ReflectedFiber.SlopeCases

/-! ### Fibers of constant width -/

namespace Strip

/-- The equations `x + y = h`, `z = L` with the move `(1, -1, 0)`. -/
def data : MoveData 2 3 where
  A := !![1, 1, 0; 0, 0, 1]
  moves := {![1, -1, 0]}
  moves_nonempty := by simp
  ne_zero := by decide
  mulVec_eq_zero := by decide
  neg_notMem := by decide

theorem mem_fiber {h L : ℤ} {z : Fin 3 → ℤ} : z ∈ data.fiber ![h, L] ↔
    (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2) ∧ z 0 + z 1 = h ∧ z 2 = L := by
  simp [MoveData.mem_fiber, data, funext_iff, dotProduct, Fin.sum_univ_three, Fin.forall_fin_succ]

/-- The state `(i, h - i, L)`. -/
def state (h L i : ℕ) (hi : i ≤ h) : data.fiber ![h, L] :=
  ⟨![i, h - i, L], mem_fiber.2 ⟨⟨by simp, by simpa using hi, by simp⟩, by simp, by simp⟩⟩

theorem exists_state {h L : ℕ} (z : data.fiber ![h, L]) : ∃ i, ∃ hi : i ≤ h, z = state h L i hi := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := mem_fiber.1 hz
  refine ⟨(z 0).toNat, by omega, Subtype.ext (funext fun j => ?_)⟩
  fin_cases j <;> simp [state] <;> omega

theorem reachable (h L i : ℕ) (hi : i ≤ h) :
    (data.fiberGraph ![h, L]).Reachable (state h L 0 h.zero_le) (state h L i hi) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (Or.inl ?_))
    simp only [state, data, Finset.mem_singleton]
    funext j
    fin_cases j <;> simp

/-- The fibers for all `L ≥ 1`. -/
def family (h : ℕ) : FiberFamily data where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  rhs k := ![h, (k + 1 : ℕ)]
  finite k := by
    refine (Set.finite_range fun i : Fin (h + 1) => (state h (k + 1) i (by omega)).1).subset
      fun z hz => ?_
    obtain ⟨i, hi, e⟩ := exists_state ⟨z, hz⟩
    exact ⟨⟨i, by omega⟩, (congrArg Subtype.val e).symm⟩
  nonempty k := ⟨_, (state h (k + 1) 0 h.zero_le).2⟩
  preconnected k z y := by
    obtain ⟨i, hi, rfl⟩ := exists_state z
    obtain ⟨j, hj, rfl⟩ := exists_state y
    exact (reachable h _ i hi).symm.trans (reachable h _ j hj)

theorem isAffine (h : ℕ) : IsAffine (family h) ![0, 1] ![h, 0] 1 where
  scale_eq _ := rfl
  rhs_eq k i := by fin_cases i <;> simp [family]

/-- The slope body is the point `(0, 0, 1)`. -/
theorem slope_eq : slopeBody data ![0, 1] = {WithLp.toLp 2 ![0, 0, 1]} := by
  ext x
  simp only [slopeBody, data, Fin.forall_fin_succ, Fin.sum_univ_three, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · intro h
    simp at h
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp

/-- The width is `h` for every `L`. -/
theorem width_family (h k : ℕ) : width (family h) k = h := by
  refine le_antisymm (width_le_iff.2 fun z y i => ?_) ?_
  · obtain ⟨a, ha, rfl⟩ := exists_state (h := h) (L := k + 1) z
    obtain ⟨b, hb, rfl⟩ := exists_state (h := h) (L := k + 1) y
    rw [abs_le]
    fin_cases i <;> simp [state] <;> omega
  · have h1 := width_le_iff.1 (le_refl (width (family h) k)) (state h (k + 1) h le_rfl)
      (state h (k + 1) 0 h.zero_le) 0
    simp only [state, Matrix.cons_val_zero, Nat.cast_zero, sub_zero, Nat.abs_cast] at h1
    exact_mod_cast h1

end Strip

end ReflectedFiber.SlopeCases
