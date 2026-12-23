import ReflectedFiber.Applications.NetworkWidth.CycleWalk
import ReflectedFiber.Applications.NetworkWidth.ArcWidth
import ReflectedFiber.Applications.NetworkWidth.Slack
import FiberMix.Support

/-!
# Network flows and integer programs

Chapter 14 (`paper/families.tex` L237–318) and Chapter 44 (`paper/benchmarks.tex` L247–308).

* `flow`: co:flow. For a fixed network with labeled arcs, parallel arcs allowed, the gap and the
  mixing times of the cycle walk have the orders of `(max_e w_e)²`. The constants are chosen before
  the supplies and the bounds.
* `hit_flow`, `CycleWalk.flowKernelP_apply`: the walk on flows, with uniform signed simple cycles and
  rejection at the bounds, has these mixing times.
* `flow_connected_distance`: the cycles connect all flows, with the distance bounds of Chapter 44.
* `ArcWidth.maxArcWidth_formula`, `ArcWidth.cut_certificate`: the width of an arc from one feasible
  flow, and its certificate by two cuts.
* `two_routes`, `two_routes_cycles`: the example of a bridge and two routes.
* `forbidden_cells`: two-way tables with a fixed support.
* `Slack.inequality`, `Slack.knapsack`, `Slack.interval_binary`: inequality descriptions.

The combinatorial proofs are those of FiberMix (commit `570a7f57`). The mixing times come from
`UniformOrder.uniform_order` through `Transport.uniform`.
-/

noncomputable section

namespace ReflectedFiber.NetworkWidth

open FiberMix FiberMix.Network Finset

section Flows

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Network V E)
  {b : V → ℤ} {l u : E → ℤ}

/-- The lifted fiber of the flows with supplies `b` and bounds `l ≤ x ≤ u`, for the matrix
`(B_G 0; I I)` and the moves `(h, -h)`, `h` a simple cycle. -/
def flowFiber (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u)) :
    SingleFiber (data (N.flowMoves hne)) := single (N.flowSlice hne hnt)

theorem one_lt_card_flowFiber (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u)) :
    1 < (flowFiber N hne hnt).card := one_lt_card_single _

/-- The states of `flowFiber` are the feasible flows. -/
def flowEquiv (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u)) :
    N.Flow b l u ≃ (flowFiber N hne hnt).State :=
  (N.flowLift b l u).trans (singleEquiv (N.flowSlice hne hnt))

theorem width_flowFiber (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u)) :
    (flowFiber N hne hnt).width = N.maxArcWidth b l u :=
  (width_single _).trans (N.flowLift_D_eq_maxArcWidth b l u)

/-- Thresholds of the cycle walk on flows are mixing times of the lifted fiber. -/
theorem hit_flow (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u)) {ε : ℝ}
    (hε : 0 < ε) {t : ℕ} :
    haveI := hnt.to_nonempty
    Hit (N.flowKernelP hne b l u) ε t ↔
      (flowFiber N hne hnt).mixTime (flowFiber N hne hnt).P ε = t := by
  have := hnt.to_nonempty
  have := (N.flowSlice hne hnt).nontrivial.to_nonempty
  have : Nonempty (State N.flowMat (N.flowRhs b l u)) := this
  rw [flowFiber, ← hit_single (N.flowSlice hne hnt) hε]
  exact (hit_equiv (N.flowKernelP_conj hne b l u) ε t).symm

/-- The simple cycles connect all feasible flows, and
`‖y - x‖_∞ ≤ d(x, y) ≤ ‖y - x‖₁ / 2`. -/
theorem flow_connected_distance (hne : N.cycleVecs.Nonempty) (hnt : Nontrivial (N.Flow b l u))
    (x y : N.Flow b l u) :
    (flowFiber N hne hnt).graph.Connected ∧
    maxAbs (y.1 - x.1) ≤
      (flowFiber N hne hnt).graph.dist (flowEquiv N hne hnt x) (flowEquiv N hne hnt y) ∧
    2 * (flowFiber N hne hnt).graph.dist (flowEquiv N hne hnt x) (flowEquiv N hne hnt y) ≤
      ∑ e, (y.1 e - x.1 e).natAbs := by
  have h := N.cycleReach hne x y
  have hd : (flowFiber N hne hnt).graph.dist (flowEquiv N hne hnt x) (flowEquiv N hne hnt y) =
      d (N.flowMoves hne) (N.flowLift b l u x) (N.flowLift b l u y) :=
    dist_single (N.flowSlice hne hnt) _ _
  have hs : maxAbs (y.1 - x.1) = maxAbs (x.1 - y.1) :=
    sup_congr rfl fun e _ => by rw [← Int.natAbs_neg, ← Pi.neg_apply, neg_sub]
  refine ⟨(flowFiber N hne hnt).connected, ?_, ?_⟩
  · rw [hd, hs, ← N.flowLift_delta]
    exact h.1
  · rw [hd]
    exact h.2

/-- **co:flow.** The constants depend only on the network. A network without cycles has no
nontrivial set of flows. -/
theorem flow :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ (b : V → ℤ) (l u : E → ℤ) (hnt : Nontrivial (N.Flow b l u)),
        ∃ hne : N.cycleVecs.Nonempty,
          Order (flowFiber N hne hnt) (one_lt_card_flowFiber N hne hnt) (N.maxArcWidth b l u)
            c C d₀ := by
  by_cases hne : N.cycleVecs.Nonempty
  · obtain ⟨c, C, d₀, hc, hC, hd, h⟩ := uniform N.flowMat (N.flowMoves hne)
    refine ⟨c, C, d₀, hc, hC, hd, fun b l u hnt => ⟨hne, ?_⟩⟩
    have h1 := h (N.flowSlice hne hnt)
    rwa [show (N.flowSlice hne hnt).D = N.maxArcWidth b l u from
      N.flowLift_D_eq_maxArcWidth b l u] at h1
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun b l u hnt =>
      absurd (N.subsingleton_flow_of_not_cycleVecs hne b l u) (not_subsingleton _)⟩

/-- co:flow for the walk on the flows themselves, at threshold `1 / 4`. -/
theorem flow_quarter :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (b : V → ℤ) (l u : E → ℤ) (hnt : Nontrivial (N.Flow b l u)),
        ∃ hne : N.cycleVecs.Nonempty, haveI := hnt.to_nonempty
          Time (N.flowKernelP hne b l u) (1 / 4) c C ((N.maxArcWidth b l u : ℝ) ^ 2) := by
  obtain ⟨c, C, _, hc, hC, _, h⟩ := flow N
  refine ⟨c, C, hc, hC, fun b l u hnt => ?_⟩
  obtain ⟨hne, h1⟩ := h b l u hnt
  exact ⟨hne, _, (hit_flow N hne hnt (by norm_num)).2 rfl, h1.2.1⟩

end Flows

/-! ### A bridge and two routes -/

/-- The only cycle goes up one route and down the other. -/
theorem two_routes_cycles :
    bridgeNet.cycleVecs = {![1, 1, -1, -1, 0], ![-1, -1, 1, 1, 0]} := by
  have hform {g : Fin 5 → ℤ} (hg : bridgeNet.div g = 0) :
      g = ![g 0, g 0, -g 0, -g 0, 0] := by
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    have h4 := congrFun hg 4
    simp [Network.div, inc, bridgeNet, Fin.sum_univ_five] at h0 h1 h2 h4
    funext i
    fin_cases i <;> simp <;> omega
  have hsub : ∀ g ∈ bridgeNet.cycleVecs, g = ![1, 1, -1, -1, 0] ∨ g = ![-1, -1, 1, 1, 0] := by
    intro g hg
    have h1 := hform (bridgeNet.cycleVecs_div hg)
    have h2 := bridgeNet.cycleVecs_ne_zero hg
    obtain ⟨C, rfl⟩ := bridgeNet.mem_cycleVecs.1 hg
    rcases C.vec_mem 0 with h | h | h <;> rw [h] at h1
    · exact absurd (h1.trans (by funext i; fin_cases i <;> rfl)) h2
    · exact .inl h1
    · exact .inr (h1.trans (by simp))
  have hneg : (-![1, 1, -1, -1, 0] : Fin 5 → ℤ) = ![-1, -1, 1, 1, 0] := by
    funext i; fin_cases i <;> rfl
  have hneg' : (-![-1, -1, 1, 1, 0] : Fin 5 → ℤ) = ![1, 1, -1, -1, 0] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨C, -⟩ := bridgeNet.exists_conformal (z := ![1, 1, -1, -1, 0])
    (by funext v; fin_cases v <;> decide) (fun h => by simpa using congrFun h 0)
  have hC := bridgeNet.mem_cycleVecs.2 ⟨C, rfl⟩
  have hC' := bridgeNet.neg_mem_cycleVecs hC
  ext g
  rw [mem_insert, mem_singleton]
  refine ⟨hsub g, ?_⟩
  rcases hsub _ hC with h | h <;> rw [h] at hC hC'
  · rw [hneg] at hC'
    rintro (rfl | rfl) <;> assumption
  · rw [hneg'] at hC'
    rintro (rfl | rfl) <;> assumption

/-- **A bridge and two routes.** The upper route carries `j` with
`max 0 (H - q) ≤ j ≤ min p H`. The bridge has width zero, and the time scale is the square of the
length of this interval. The constants do not depend on `H, p, q` or the bridge capacity `U`. -/
theorem two_routes :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ (H p q U : ℤ) (W : ℕ), 0 ≤ H → H ≤ U → 0 ≤ p → 0 ≤ q → 0 < W →
        (W : ℤ) = min p H - max 0 (H - q) →
        bridgeNet.arcWidth (bridgeSupply H) 0 (bridgeCap p q U) 4 = 0 ∧
        bridgeNet.maxArcWidth (bridgeSupply H) 0 (bridgeCap p q U) = W ∧
        ∃ (hne : bridgeNet.cycleVecs.Nonempty)
          (hnt : Nontrivial (bridgeNet.Flow (bridgeSupply H) 0 (bridgeCap p q U))),
          Order (flowFiber bridgeNet hne hnt) (one_lt_card_flowFiber _ hne hnt) W c C d₀ := by
  obtain ⟨c, C, d₀, hc, hC, hd, h⟩ := flow bridgeNet
  refine ⟨c, C, d₀, hc, hC, hd, fun H p q U W hH hU hp hq hW hWe => ?_⟩
  obtain ⟨h1, h2⟩ := bridgeNet_widths hH hU hp hq (by omega)
  have h3 : bridgeNet.maxArcWidth (bridgeSupply H) 0 (bridgeCap p q U) = W := by omega
  have hnt : Nontrivial (bridgeNet.Flow (bridgeSupply H) 0 (bridgeCap p q U)) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    refine hW.ne' (h3.symm.trans (Nat.le_zero.1 ?_))
    refine Finset.sup_le fun e _ => Finset.sup_le fun x _ => Finset.sup_le fun y _ => ?_
    simp [Subsingleton.elim x y]
  obtain ⟨hne, h4⟩ := h _ _ _ hnt
  exact ⟨h1, h3, hne, hnt, h3 ▸ h4⟩

/-- With `p = q = H` the width is `H`. -/
theorem two_routes_wide (H : ℤ) : min H H - max 0 (H - H) = H := by omega

/-- With `H = 2 k` and `p = q = k + 1` the width is two. -/
theorem two_routes_narrow {k : ℤ} (hk : 1 ≤ k) :
    min (k + 1) (2 * k) - max 0 (2 * k - (k + 1)) = 2 := by omega

/-! ### Tables with forbidden cells -/

/-- **Fixed supports.** For a set `S` of allowed cells the cycles of the bipartite graph connect the
tables with given margins, and the square of the largest cell range gives the order of the mixing
time. The constants depend only on `S`. -/
theorem forbidden_cells {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (S : Finset (I × J)) :
    ∃ c C d₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < d₀ ∧
      ∀ (n : ℕ) (r : I → ℕ) (k : J → ℕ) (_ : ∑ i, r i = n) (_ : Nontrivial (SupportTable S r k)),
        ∃ (hne : (supportNet S).cycleVecs.Nonempty)
          (hnt : Nontrivial ((supportNet S).Flow (supportSupply r k) 0 fun _ => (n : ℤ))),
          (flowFiber (supportNet S) hne hnt).graph.Connected ∧
          Order (flowFiber (supportNet S) hne hnt) (one_lt_card_flowFiber _ hne hnt)
            (maxRange S r k) c C d₀ := by
  obtain ⟨c, C, d₀, hc, hC, hd, h⟩ := flow (supportNet S)
  refine ⟨c, C, d₀, hc, hC, hd, fun n r k hr hT => ?_⟩
  have hnt := (supportTableEquiv S (c := k) hr).symm.nontrivial
  obtain ⟨hne, h1⟩ := h _ _ _ hnt
  refine ⟨hne, hnt, (flowFiber (supportNet S) hne hnt).connected, ?_⟩
  rw [maxRange_eq_maxArcWidth S hr]
  exact h1

end ReflectedFiber.NetworkWidth
