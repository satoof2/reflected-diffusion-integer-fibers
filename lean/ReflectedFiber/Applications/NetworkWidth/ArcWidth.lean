import FiberMix.Flow

/-!
# Residual capacities, cut certificates and bridges

`paper/benchmarks.tex` L269–290. `F_e(i, j)` is `N.resMaxFlow l u x e`, the maximal flow from `i` to
`j` in the residual network with both copies of `e` deleted.
-/

noncomputable section

namespace ReflectedFiber.NetworkWidth

open FiberMix FiberMix.Network Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Network V E)
  {b : V → ℤ} {l u : E → ℤ}

/-- The values of the flow on `e` form the integer interval given by the residual capacities. -/
theorem arc_values (x : N.Flow b l u) (e : E) (m : ℤ) :
    (∃ y : N.Flow b l u, y.1 e = m) ↔
      x.1 e - min (x.1 e - l e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e)) ≤ m ∧
      m ≤ x.1 e + min (u e - x.1 e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e).symm) := by
  rw [← N.exists_feasible_eq_iff x.2 e m]
  exact ⟨fun ⟨y, h⟩ => ⟨y.1, y.2, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

/-- The width formula and its maximum over the arcs, from any feasible base flow. -/
theorem maxArcWidth_formula (x : N.Flow b l u) :
    (∀ e, (N.arcWidth b l u e : ℤ) =
      min (u e - x.1 e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e).symm) +
      min (x.1 e - l e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e))) ∧
    N.maxArcWidth b l u = univ.sup fun e =>
      (min (u e - x.1 e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e).symm) +
      min (x.1 e - l e) (N.resMaxFlow l u x.1 e (N.tail_ne_head e))).toNat := by
  refine ⟨N.widthArc x, sup_congr rfl fun e _ => ?_⟩
  rw [← N.widthArc x e, Int.toNat_natCast]

/-- Capacity of a cut `S` in the residual network without `e`: unused capacity on the other arcs
leaving `S` and removable flow on the other arcs entering `S`. -/
def residualCut (l u x : E → ℤ) (e : E) (S : Finset V) : ℤ :=
  ∑ a ∈ (N.outArcs S).erase e, (u a - x a) + ∑ a ∈ (N.inArcs S).erase e, (x a - l a)

omit [Fintype V] in
theorem cutCap_resDel (l u x : E → ℤ) (e : E) (S : Finset V) :
    (N.resDel e).cutCap (resCap l u x e) S = residualCut N l u x e S := by
  have hsub (f : E → ℤ) : ∑ a : {a : E // a ≠ e}, f a.1 = ∑ a ∈ univ.erase e, f a :=
    (sum_subtype (univ.erase e) (fun a => by simp) f).symm
  have h1 : (N.resDel e).cutCap (resCap l u x e) S =
      ∑ a : {a : E // a ≠ e}, ((if N.tail a.1 ∈ S ∧ N.head a.1 ∉ S then u a.1 - x a.1 else 0) +
        if N.head a.1 ∈ S ∧ N.tail a.1 ∉ S then x a.1 - l a.1 else 0) := by
    rw [cutCap, outArcs, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [h1, hsub fun a => (if N.tail a ∈ S ∧ N.head a ∉ S then u a - x a else 0) +
        if N.head a ∈ S ∧ N.tail a ∉ S then x a - l a else 0, sum_add_distrib, ← sum_filter,
    ← sum_filter, residualCut, outArcs, inArcs, filter_erase, filter_erase]

/-- **Cut certificate.** Two cuts give the exact width of `e`, and every pair of separating cuts
gives an upper bound. -/
theorem cut_certificate (x : N.Flow b l u) (e : E) :
    (∃ S T : Finset V, N.head e ∈ S ∧ N.tail e ∉ S ∧ N.tail e ∈ T ∧ N.head e ∉ T ∧
      (N.arcWidth b l u e : ℤ) = min (u e - x.1 e) (residualCut N l u x.1 e S) +
        min (x.1 e - l e) (residualCut N l u x.1 e T)) ∧
    ∀ S T : Finset V, N.head e ∈ S → N.tail e ∉ S → N.tail e ∈ T → N.head e ∉ T →
      (N.arcWidth b l u e : ℤ) ≤ min (u e - x.1 e) (residualCut N l u x.1 e S) +
        min (x.1 e - l e) (residualCut N l u x.1 e T) := by
  have hcap := N.resCap_nonneg x.2 e
  constructor
  · obtain ⟨-, S, -, hS, hS', h1⟩ :=
      (N.resDel e).exists_isFlow_and_cut_maxFlowVal hcap (N.tail_ne_head e).symm
    obtain ⟨-, T, -, hT, hT', h2⟩ :=
      (N.resDel e).exists_isFlow_and_cut_maxFlowVal hcap (N.tail_ne_head e)
    refine ⟨S, T, hS, hS', hT, hT', ?_⟩
    rw [← cutCap_resDel, ← cutCap_resDel, h1, h2]
    exact N.widthArc x e
  · intro S T hS hS' hT hT'
    rw [← cutCap_resDel, ← cutCap_resDel, N.widthArc x e]
    exact add_le_add
      (min_le_min_left _ ((N.resDel e).maxFlowVal_le_cutCap (N.tail_ne_head e).symm hS hS'))
      (min_le_min_left _ ((N.resDel e).maxFlowVal_le_cutCap (N.tail_ne_head e) hT hT'))

/-! ### Bridges -/

/-- A circulation vanishes on an arc which is the only one crossing some cut. -/
theorem circulation_bridge {S : Finset V} {e : E} (h : N.outArcs S ∪ N.inArcs S = {e})
    {z : E → ℤ} (hz : N.div z = 0) : z e = 0 := by
  have h0 := N.sum_div_eq_cut S z
  simp only [hz, Pi.zero_apply, sum_const_zero] at h0
  have hd : Disjoint (N.outArcs S) (N.inArcs S) :=
    disjoint_left.2 fun a h1 h2 => (mem_filter.1 h1).2.2 (mem_filter.1 h2).2.1
  have ho : N.outArcs S ⊆ {e} := h ▸ subset_union_left
  have hi : N.inArcs S ⊆ {e} := h ▸ subset_union_right
  rcases subset_singleton_iff.1 ho with h1 | h1 <;> rcases subset_singleton_iff.1 hi with h2 | h2
  · simp [h1, h2] at h
  · simpa [h1, h2] using h0.symm
  · simpa [h1, h2] using h0.symm
  · rw [h1, h2] at hd
    simp at hd

/-- A bridge has width zero for all supplies and bounds. -/
theorem arcWidth_bridge {S : Finset V} {e : E} (h : N.outArcs S ∪ N.inArcs S = {e}) (b : V → ℤ)
    (l u : E → ℤ) : N.arcWidth b l u e = 0 := by
  refine Nat.le_zero.1 (Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_)
  have := circulation_bridge N h (z := x.1 - y.1) (by rw [N.div_sub, x.2.2, y.2.2, sub_self])
  rw [Pi.sub_apply] at this
  simp [this]

/-- No cycle uses a bridge. -/
theorem cycle_bridge {S : Finset V} {e : E} (h : N.outArcs S ∪ N.inArcs S = {e}) {g : E → ℤ}
    (hg : g ∈ N.cycleVecs) : g e = 0 := circulation_bridge N h (N.cycleVecs_div hg)

end ReflectedFiber.NetworkWidth
