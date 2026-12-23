import ReflectedFiber.Applications.NetworkWidth.Transport
import ReflectedFiber.Applications.NetworkWidth.CycleWalk
import ReflectedFiber.Applications.NetworkWidth.ArcWidth
import ReflectedFiber.Applications.TransferModels.LimitBody
import ReflectedFiber.Applications.TransferModels.Mixing

/-!
# Network constraints

Chapter 48 (`paper/special.tex`, "Network constraints"). A family of capacitated flows on a fixed
network with supplies `b_k`, bounds `l_k ≤ x ≤ u_k` and scales `L_k → ∞`.

* `StrictLimit`: `b_k / L_k`, `l_k / L_k`, `u_k / L_k` converge, and the limiting real flow problem has
  a point which is strict at every arc lying on a cycle. Nothing is required at the other arcs, in
  particular at bridges.
* `StrictLimit.approx`: the varying supplies are corrected by a fixed right inverse of the incidence
  map, as in the paper.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Finset Filter Set Topology
open scoped RealInnerProductSpace

namespace ReflectedFiber.TransferModels.Flows

open FiberMix FiberMix.Network NetworkWidth ReflectedFiber.Columns ReflectedFiber.Consequences

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Network V E)

/-! ### Real flows -/

/-- Outflow minus inflow of a real flow. -/
def rdiv : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x v := ∑ e, (N.inc v e : ℝ) * x e
  map_add' x y := funext fun v => by simp [mul_add, sum_add_distrib]
  map_smul' c x := funext fun v => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq E] in
theorem rdiv_apply (x : E → ℝ) (v : V) : rdiv N x v = ∑ e, (N.inc v e : ℝ) * x e := rfl

omit [DecidableEq E] in
theorem rdiv_cast (x : E → ℤ) : rdiv N (fun e => (x e : ℝ)) = fun v => (N.div x v : ℝ) := by
  funext v
  simp [rdiv_apply, Network.div]

omit [DecidableEq E] in
theorem rdiv_cycle {g : E → ℤ} (hg : N.div g = 0) : rdiv N (fun e => (g e : ℝ)) = 0 := by
  rw [rdiv_cast, hg]
  funext v
  simp

omit [DecidableEq E] in
/-- A fixed right inverse of the incidence map on its image. -/
theorem exists_rightInverse : ∃ R : (V → ℝ) →ₗ[ℝ] (E → ℝ), ∀ x, rdiv N (R (rdiv N x)) = rdiv N x := by
  obtain ⟨R, hR⟩ := (rdiv N).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨R', hR'⟩ := R.exists_extend
  refine ⟨R', fun x => ?_⟩
  have h1 := LinearMap.congr_fun hR ⟨rdiv N x, x, rfl⟩
  have h2 : R' (rdiv N x) = R ⟨rdiv N x, x, rfl⟩ := LinearMap.congr_fun hR' ⟨rdiv N x, x, rfl⟩
  rw [h2]
  exact congrArg Subtype.val h1

/-! ### Families of flows -/

/-- A sequence of feasible integer flow problems on the network `N`. -/
structure Family where
  scale : ℕ → ℕ
  scale_pos : ∀ k, 0 < scale k
  tendsto_scale : Tendsto scale atTop atTop
  supply : ℕ → V → ℤ
  lower : ℕ → E → ℤ
  upper : ℕ → E → ℤ
  feasible : ∀ k, Nonempty (N.Flow (supply k) (lower k) (upper k))

variable {N}

/-- The lifted fibers `(x - l, u - x)` with the cycle walk of Corollary `co:flow`. -/
def Family.fibers (𝓕 : Family N) (hne : N.cycleVecs.Nonempty) :
    FiberFamily (data (N.flowMoves hne)) where
  scale := 𝓕.scale
  scale_pos := 𝓕.scale_pos
  tendsto_scale := 𝓕.tendsto_scale
  rhs k := renumber (N.flowRhs (𝓕.supply k) (𝓕.lower k) (𝓕.upper k))
  finite k := by
    have := Finite.of_equiv _ (fiberEquiv (N.flowMoves hne)
      (N.flowRhs (𝓕.supply k) (𝓕.lower k) (𝓕.upper k)))
    exact Set.toFinite _
  nonempty k := by
    obtain ⟨x⟩ := 𝓕.feasible k
    exact ⟨_, (fiberEquiv (N.flowMoves hne) _ (N.flowLift _ _ _ x)).2⟩
  preconnected k := by
    have := 𝓕.feasible k
    exact ((graphIso (N.flowMoves hne) _).connected_iff.1 (N.flow_connected hne)).preconnected

/-- The states of the `k`-th fiber are the feasible flows. -/
def Family.flowEquiv (𝓕 : Family N) (hne : N.cycleVecs.Nonempty) (k : ℕ) :
    N.Flow (𝓕.supply k) (𝓕.lower k) (𝓕.upper k) ≃ (𝓕.fibers hne).State k :=
  (N.flowLift _ _ _).trans (fiberEquiv (N.flowMoves hne) _)

/-- The coordinate `x_e - l_e` of the lift. -/
def low (e : E) : Fin (Fintype.card (E ⊕ E)) := Fintype.equivFin _ (Sum.inl e)

/-- The coordinate `u_e - x_e` of the lift. -/
def high (e : E) : Fin (Fintype.card (E ⊕ E)) := Fintype.equivFin _ (Sum.inr e)

omit [DecidableEq E] in
theorem forall_index {P : Fin (Fintype.card (E ⊕ E)) → Prop} :
    (∀ j, P j) ↔ (∀ e, P (low e)) ∧ ∀ e, P (high e) := by
  rw [(Fintype.equivFin (E ⊕ E)).surjective.forall, Sum.forall]
  rfl

/-- The point of the lifted space with the given coordinates. -/
def pair (y s : E → ℝ) : ReflectedFiber.E (Fintype.card (E ⊕ E)) :=
  WithLp.toLp 2 fun j => Sum.elim y s ((Fintype.equivFin _).symm j)

omit [DecidableEq E] in
@[simp] theorem pair_low (y s : E → ℝ) (e : E) : pair y s (low e) = y e := by simp [pair, low]

omit [DecidableEq E] in
@[simp] theorem pair_high (y s : E → ℝ) (e : E) : pair y s (high e) = s e := by simp [pair, high]

/-- The rows of the lifted matrix. -/
def vertexRow (v : V) : Fin (Fintype.card (V ⊕ E)) := Fintype.equivFin _ (Sum.inl v)

def arcRow (e : E) : Fin (Fintype.card (V ⊕ E)) := Fintype.equivFin _ (Sum.inr e)

omit [DecidableEq V] [DecidableEq E] in
theorem forall_row {P : Fin (Fintype.card (V ⊕ E)) → Prop} :
    (∀ r, P r) ↔ (∀ v, P (vertexRow v)) ∧ ∀ e, P (arcRow e) := by
  rw [(Fintype.equivFin (V ⊕ E)).surjective.forall, Sum.forall]
  rfl

variable (hne : N.cycleVecs.Nonempty)

theorem rowSum_eq (x : ReflectedFiber.E (Fintype.card (E ⊕ E))) (r : V ⊕ E) :
    rowSum (data (N.flowMoves hne)) x (Fintype.equivFin _ r) =
      ∑ a, (N.flowMat r a : ℝ) * x (Fintype.equivFin _ a) := by
  rw [rowSum, ← (Fintype.equivFin (E ⊕ E)).sum_comp]
  exact sum_congr rfl fun a _ => by simp [data]

theorem rowSum_vertex (x : ReflectedFiber.E (Fintype.card (E ⊕ E))) (v : V) :
    rowSum (data (N.flowMoves hne)) x (vertexRow v) = rdiv N (fun e => x (low e)) v := by
  rw [vertexRow, rowSum_eq, Fintype.sum_sum_type]
  simp [flowMat, rdiv_apply, low]

theorem rowSum_arc (x : ReflectedFiber.E (Fintype.card (E ⊕ E))) (e : E) :
    rowSum (data (N.flowMoves hne)) x (arcRow e) = x (low e) + x (high e) := by
  rw [arcRow, rowSum_eq, Fintype.sum_sum_type]
  simp [flowMat, low, high]

/-- The real kernel consists of the vectors `(z, -z)` with `z` a circulation. -/
theorem kernel_iff (x : ReflectedFiber.E (Fintype.card (E ⊕ E))) :
    (∀ r, rowSum (data (N.flowMoves hne)) x r = 0) ↔
      rdiv N (fun e => x (low e)) = 0 ∧ ∀ e, x (high e) = -x (low e) := by
  rw [forall_row]
  simp only [rowSum_vertex, rowSum_arc, funext_iff, Pi.zero_apply]
  refine and_congr Iff.rfl (forall_congr' fun e => ?_)
  constructor <;> intro h <;> linarith

/-- An arc which lies on a simple cycle. -/
def OnCycle (N : Network V E) (e : E) : Prop := ∃ g ∈ N.cycleVecs, g e ≠ 0

/-- An integer arc vector as a real vector. -/
def vec (g : E → ℤ) : EuclideanSpace ℝ E := WithLp.toLp 2 fun e => (g e : ℝ)

@[simp] theorem vec_apply (g : E → ℤ) (e : E) : vec g e = g e := rfl

/-- The circulation space, with the metric of the arc coordinates. -/
def circ (N : Network V E) : Submodule ℝ (EuclideanSpace ℝ E) :=
  (LinearMap.ker (rdiv N)).comap (WithLp.linearEquiv 2 ℝ (E → ℝ)).toLinearMap

theorem mem_circ {z : EuclideanSpace ℝ E} : z ∈ circ N ↔ rdiv N z.ofLp = 0 := Iff.rfl

theorem cycle_mem_circ {g : E → ℤ} (hg : g ∈ N.cycleVecs) : vec g ∈ circ N :=
  rdiv_cycle N (N.cycleVecs_div hg)

/-- **Cycle decomposition over the reals.** The simple cycles span the circulation space. -/
theorem circ_le_span : circ N ≤ Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))) := by
  intro z hz
  let i := Fintype.equivFin E
  let Φ : ReflectedFiber.E (Fintype.card E) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun x => WithLp.toLp 2 fun e => x (i e)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let x : ReflectedFiber.E (Fintype.card E) := WithLp.toLp 2 fun j => z (i.symm j)
  have hx := mem_span_int_solutions (fun v j => N.inc v (i.symm j)) x fun v => by
    have := congrFun (mem_circ.1 hz) v
    rw [rdiv_apply, ← i.symm.sum_comp] at this
    exact this
  have hzx : z = Φ x := by
    ext e
    change z e = z (i.symm (i e))
    rw [Equiv.symm_apply_apply]
  rw [hzx]
  have h1 := Submodule.mem_map_of_mem (f := Φ) hx
  rw [Submodule.map_span] at h1
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hd : N.div (fun a => y (i a)) = 0 := funext fun v => by
    rw [Pi.zero_apply, ← hy v, Network.div, ← i.symm.sum_comp]
    simp
  obtain ⟨L, hs, -, -⟩ := N.exists_decomp hd
  have hL : ∀ M : List N.SimpleCycle, vec (M.map SimpleCycle.vec).sum ∈
      Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))) := by
    intro M
    induction M with
    | nil =>
      have : vec (([] : List N.SimpleCycle).map SimpleCycle.vec).sum = 0 := by
        ext e; simp
      rw [this]
      exact Submodule.zero_mem _
    | cons c M ih =>
      have : vec ((c :: M).map SimpleCycle.vec).sum =
          vec c.vec + vec (M.map SimpleCycle.vec).sum := by
        ext e; simp
      rw [this]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨_, N.mem_cycleVecs.2 ⟨c, rfl⟩, rfl⟩) ih
  have h2 : Φ (toE y) = vec (L.map SimpleCycle.vec).sum := by
    ext e
    rw [vec_apply, hs]
    rfl
  exact h2 ▸ hL L

/-- A real circulation vanishes at an arc which lies on no cycle. -/
theorem circulation_eq_zero {e : E} (he : ¬OnCycle N e) {z : E → ℝ} (hz : rdiv N z = 0) :
    z e = 0 := by
  have h0 : ∀ y ∈ Submodule.span ℝ (vec '' (N.cycleVecs : Set (E → ℤ))), y e = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg, rfl⟩ := hy
      by_contra h
      exact he ⟨g, hg, fun h1 => h (by rw [vec_apply, h1, Int.cast_zero])⟩
    | zero => rfl
    | add a b _ _ ha hb => rw [PiLp.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [PiLp.smul_apply, ha, smul_zero]
  exact h0 (WithLp.toLp 2 z) (circ_le_span hz)

theorem rdiv_neg_zero {z : E → ℝ} (hz : rdiv N z = 0) : ∀ r,
    rowSum (data (N.flowMoves hne)) (pair z (-z)) r = 0 :=
  (kernel_iff hne _).2 ⟨by simpa using hz, fun e => by simp⟩

theorem frozen_low_iff (e : E) : Frozen (data (N.flowMoves hne)) (low e) ↔ ¬OnCycle N e := by
  constructor
  · rintro h ⟨g, hg, hge⟩
    have := h _ (rdiv_neg_zero hne (rdiv_cycle N (N.cycleVecs_div hg)))
    rw [pair_low] at this
    exact hge (by exact_mod_cast this)
  · exact fun he x hx => circulation_eq_zero he ((kernel_iff hne x).1 hx).1

theorem frozen_high_iff (e : E) : Frozen (data (N.flowMoves hne)) (high e) ↔ ¬OnCycle N e := by
  rw [← frozen_low_iff hne]
  exact forall₂_congr fun x hx => by rw [((kernel_iff hne x).1 hx).2 e, neg_eq_zero]

/-! ### Strict feasibility -/

/-- **Strict feasibility after scaling.** The balances and bounds converge, and the limiting flow
problem has a real point `x` which satisfies strictly every bound at an arc lying on a cycle. At the
other arcs the flow is determined by the balances and only the weak inequalities are recorded. -/
structure StrictLimit (𝓕 : Family N) (β : V → ℝ) (l u x : E → ℝ) : Prop where
  supply : ∀ v, Tendsto (fun k => (𝓕.supply k v : ℝ) / 𝓕.scale k) atTop (𝓝 (β v))
  lower : ∀ e, Tendsto (fun k => (𝓕.lower k e : ℝ) / 𝓕.scale k) atTop (𝓝 (l e))
  upper : ∀ e, Tendsto (fun k => (𝓕.upper k e : ℝ) / 𝓕.scale k) atTop (𝓝 (u e))
  balance : rdiv N x = β
  weak : ∀ e, l e ≤ x e ∧ x e ≤ u e
  strict : ∀ e, OnCycle N e → l e < x e ∧ x e < u e

variable {𝓕 : Family N} {β : V → ℝ} {l u x : E → ℝ}

/-- Strict feasibility gives the hypotheses for the limit body. -/
theorem StrictLimit.approx (h : StrictLimit 𝓕 β l u x) : ∃ p,
    Approx (𝓕.fibers hne) (fun r => Sum.elim (fun _ => 0) (fun _ => 1) ((Fintype.equivFin (V ⊕ E)).symm r))
      p (pair (x - l) (u - x)) := by
  obtain ⟨R, hR⟩ := exists_rightInverse N
  have hRc : Continuous R := R.continuous_of_finiteDimensional
  let b' : ℕ → V → ℝ := fun k v => (𝓕.supply k v : ℝ) / 𝓕.scale k
  let l' : ℕ → E → ℝ := fun k e => (𝓕.lower k e : ℝ) / 𝓕.scale k
  let u' : ℕ → E → ℝ := fun k e => (𝓕.upper k e : ℝ) / 𝓕.scale k
  let y : ℕ → E → ℝ := fun k => x + R (b' k - β)
  have hb : Tendsto b' atTop (𝓝 β) := tendsto_pi_nhds.2 h.supply
  have hl : Tendsto l' atTop (𝓝 l) := tendsto_pi_nhds.2 h.lower
  have hu : Tendsto u' atTop (𝓝 u) := tendsto_pi_nhds.2 h.upper
  have hy : Tendsto y atTop (𝓝 x) := by
    have h1 := (hRc.tendsto 0).comp (by simpa using hb.sub_const β)
    simpa [y] using h1.const_add x
  -- the scaled supplies are in the image of the incidence map
  have hdiv (k : ℕ) : rdiv N (y k) = b' k := by
    obtain ⟨z⟩ := 𝓕.feasible k
    have hz : rdiv N (fun e => (z.1 e : ℝ) / 𝓕.scale k) = b' k := by
      have h1 : (fun e => (z.1 e : ℝ) / 𝓕.scale k) =
          (𝓕.scale k : ℝ)⁻¹ • fun e => (z.1 e : ℝ) := funext fun e => by simp [div_eq_inv_mul]
      rw [h1, map_smul, rdiv_cast, z.2.2]
      exact funext fun v => by simp [b', div_eq_inv_mul]
    have h2 : b' k - β = rdiv N ((fun e => (z.1 e : ℝ) / 𝓕.scale k) - x) := by
      rw [map_sub, hz, h.balance]
    simp only [y]
    rw [map_add, h2, hR, ← h2, h.balance, add_sub_cancel]
  have hpair : Continuous fun a : (E → ℝ) × (E → ℝ) => pair a.1 a.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    rcases (Fintype.equivFin (E ⊕ E)).symm j with e | e <;> simp <;> fun_prop
  refine ⟨fun k => pair (y k - l' k) (u' k - y k), ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← (Fintype.equivFin (V ⊕ E)).sum_comp, Fintype.sum_sum_type]
    rcases h : (Fintype.equivFin (E ⊕ E)).symm j with e | e <;> simp [data, flowMat, h]
  · rw [forall_index]
    exact ⟨fun e => by simpa using (h.weak e).1, fun e => by simpa using (h.weak e).2⟩
  · rw [forall_index]
    simp only [frozen_low_iff, frozen_high_iff, not_not, pair_low, pair_high, Pi.sub_apply, sub_pos]
    exact ⟨fun e he => (h.strict e he).1, fun e he => (h.strict e he).2⟩
  · exact (hpair.tendsto (x - l, u - x)).comp ((hy.sub hl).prodMk_nhds (hu.sub hy))
  · refine .of_forall fun k => ?_
    rw [forall_row]
    refine ⟨fun v => ?_, fun e => ?_⟩
    · have e1 : (𝓕.fibers hne).rhs k (vertexRow v) = 𝓕.supply k v - N.div (𝓕.lower k) v := by
        change renumber _ _ = _
        rw [vertexRow, renumber_apply]
        rfl
      have e2 : rdiv N (l' k) v = (N.div (𝓕.lower k) v : ℝ) / 𝓕.scale k := by
        have h1 : l' k = (𝓕.scale k : ℝ)⁻¹ • fun e => (𝓕.lower k e : ℝ) :=
          funext fun e => by simp [l', div_eq_inv_mul]
        rw [h1, map_smul, rdiv_cast, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      rw [rowSum_vertex, e1]
      simp only [pair_low]
      change rdiv N (y k - l' k) v = _
      rw [map_sub, hdiv, Pi.sub_apply, e2, Int.cast_sub, sub_div]
      rfl
    · have e1 : (𝓕.fibers hne).rhs k (arcRow e) = 𝓕.upper k e - 𝓕.lower k e := by
        change renumber _ _ = _
        rw [arcRow, renumber_apply]
        rfl
      rw [rowSum_arc, e1, pair_low, pair_high, Int.cast_sub, sub_div]
      simp only [Pi.sub_apply, l', u']
      change _ = (𝓕.upper k e : ℝ) / 𝓕.scale k - (𝓕.lower k e : ℝ) / 𝓕.scale k
      ring

end ReflectedFiber.TransferModels.Flows
