import ReflectedFiber.Applications.NetworkWidth

/-! Checks of the public types, of the hypotheses and of the axioms. -/

open FiberMix FiberMix.Network ReflectedFiber.NetworkWidth

/-- Two parallel arcs. -/
def twoArcs : Network (Fin 2) (Fin 2) where
  tail _ := 0
  head _ := 1
  tail_ne_head _ := by decide

/-- The pair of parallel arcs is a cycle. -/
example : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℤ) ∈ twoArcs.cycleVecs :=
  parallel_mem_cycleVecs twoArcs (by decide) rfl rfl

/-- The bridge of the example is found by the cut `{z}`, for all supplies and bounds. -/
example (b : Fin 5 → ℤ) (l u : Fin 5 → ℤ) : bridgeNet.arcWidth b l u 4 = 0 :=
  arcWidth_bridge bridgeNet (S := {4}) (by decide) b l u

/-- `flow_quarter` needs only two different feasible flows. -/
example {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (N : Network V E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : V → ℤ) (l u x y : E → ℤ) (hx : N.Feasible b l u x)
      (_ : N.Feasible b l u y), x ≠ y → ∃ hne : N.cycleVecs.Nonempty,
        haveI : Nonempty (N.Flow b l u) := ⟨⟨x, hx⟩⟩
        Time (N.flowKernelP hne b l u) (1 / 4) c C ((N.maxArcWidth b l u : ℝ) ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := flow_quarter N
  exact ⟨c, C, hc, hC, fun b l u x y hx hy hxy =>
    h b l u ⟨⟨x, hx⟩, ⟨y, hy⟩, fun e => hxy (congrArg Subtype.val e)⟩⟩

#check @ReflectedFiber.NetworkWidth.flow
#print axioms ReflectedFiber.NetworkWidth.flow
#check @ReflectedFiber.NetworkWidth.flow_quarter
#print axioms ReflectedFiber.NetworkWidth.flow_quarter
#check @ReflectedFiber.NetworkWidth.hit_flow
#print axioms ReflectedFiber.NetworkWidth.hit_flow
#check @ReflectedFiber.NetworkWidth.flowKernelP_apply
#print axioms ReflectedFiber.NetworkWidth.flowKernelP_apply
#check @ReflectedFiber.NetworkWidth.feasible_add_iff
#print axioms ReflectedFiber.NetworkWidth.feasible_add_iff
#check @ReflectedFiber.NetworkWidth.lift_nonneg_iff
#print axioms ReflectedFiber.NetworkWidth.lift_nonneg_iff
#check @ReflectedFiber.NetworkWidth.signed_flowMoves
#print axioms ReflectedFiber.NetworkWidth.signed_flowMoves
#check @ReflectedFiber.NetworkWidth.width_flowFiber
#print axioms ReflectedFiber.NetworkWidth.width_flowFiber
#check @ReflectedFiber.NetworkWidth.flow_connected_distance
#print axioms ReflectedFiber.NetworkWidth.flow_connected_distance
#check @ReflectedFiber.NetworkWidth.cycle_decomposition
#print axioms ReflectedFiber.NetworkWidth.cycle_decomposition
#check @ReflectedFiber.NetworkWidth.parallel_mem_cycleVecs
#print axioms ReflectedFiber.NetworkWidth.parallel_mem_cycleVecs
#check @ReflectedFiber.NetworkWidth.antiparallel_mem_cycleVecs
#print axioms ReflectedFiber.NetworkWidth.antiparallel_mem_cycleVecs
#check @ReflectedFiber.NetworkWidth.arc_values
#print axioms ReflectedFiber.NetworkWidth.arc_values
#check @ReflectedFiber.NetworkWidth.maxArcWidth_formula
#print axioms ReflectedFiber.NetworkWidth.maxArcWidth_formula
#check @ReflectedFiber.NetworkWidth.cutCap_resDel
#print axioms ReflectedFiber.NetworkWidth.cutCap_resDel
#check @ReflectedFiber.NetworkWidth.cut_certificate
#print axioms ReflectedFiber.NetworkWidth.cut_certificate
#check @ReflectedFiber.NetworkWidth.circulation_bridge
#print axioms ReflectedFiber.NetworkWidth.circulation_bridge
#check @ReflectedFiber.NetworkWidth.arcWidth_bridge
#print axioms ReflectedFiber.NetworkWidth.arcWidth_bridge
#check @ReflectedFiber.NetworkWidth.cycle_bridge
#print axioms ReflectedFiber.NetworkWidth.cycle_bridge
#check @ReflectedFiber.NetworkWidth.two_routes_cycles
#print axioms ReflectedFiber.NetworkWidth.two_routes_cycles
#check @ReflectedFiber.NetworkWidth.two_routes
#print axioms ReflectedFiber.NetworkWidth.two_routes
#check @ReflectedFiber.NetworkWidth.forbidden_cells
#print axioms ReflectedFiber.NetworkWidth.forbidden_cells
#check @ReflectedFiber.NetworkWidth.slack_norm
#print axioms ReflectedFiber.NetworkWidth.slack_norm
#check @ReflectedFiber.NetworkWidth.maxRowAbsSum_eq_norm
#print axioms ReflectedFiber.NetworkWidth.maxRowAbsSum_eq_norm
#check @ReflectedFiber.NetworkWidth.slack_uniform
#print axioms ReflectedFiber.NetworkWidth.slack_uniform
#check @ReflectedFiber.NetworkWidth.slack_adj
#print axioms ReflectedFiber.NetworkWidth.slack_adj
#check @ReflectedFiber.NetworkWidth.hit_slack
#print axioms ReflectedFiber.NetworkWidth.hit_slack
#check @ReflectedFiber.NetworkWidth.inequality
#print axioms ReflectedFiber.NetworkWidth.inequality
#check @ReflectedFiber.NetworkWidth.knapsack
#print axioms ReflectedFiber.NetworkWidth.knapsack
#check @ReflectedFiber.NetworkWidth.knapsack_small
#print axioms ReflectedFiber.NetworkWidth.knapsack_small
#check @ReflectedFiber.NetworkWidth.interval_binary
#print axioms ReflectedFiber.NetworkWidth.interval_binary
#check @ReflectedFiber.NetworkWidth.uniform
#print axioms ReflectedFiber.NetworkWidth.uniform
#check @ReflectedFiber.NetworkWidth.hit_single
#print axioms ReflectedFiber.NetworkWidth.hit_single
#check @ReflectedFiber.NetworkWidth.width_single
#print axioms ReflectedFiber.NetworkWidth.width_single
#check @ReflectedFiber.NetworkWidth.dist_single
#print axioms ReflectedFiber.NetworkWidth.dist_single
#check @ReflectedFiber.NetworkWidth.kernel_single
#print axioms ReflectedFiber.NetworkWidth.kernel_single
#check @FiberMix.Network.exists_decomp
#print axioms FiberMix.Network.exists_decomp
#check @FiberMix.Network.prefix_between
#print axioms FiberMix.Network.prefix_between
#check @FiberMix.Network.maxEqMinCut
#print axioms FiberMix.Network.maxEqMinCut
#check @FiberMix.Network.widthArc
#print axioms FiberMix.Network.widthArc
#check @FiberMix.Network.feasible_iff_maxFlow
#print axioms FiberMix.Network.feasible_iff_maxFlow
#check @FiberMix.Network.feasFlow_val_eq_posSupply_iff_saturated
#print axioms FiberMix.Network.feasFlow_val_eq_posSupply_iff_saturated
#check @FiberMix.Network.bridgeNet_feasible_iff
#print axioms FiberMix.Network.bridgeNet_feasible_iff
#check @FiberMix.slackEquiv_ineqStep
#print axioms FiberMix.slackEquiv_ineqStep
#check @FiberMix.ineqStep_eq_self_iff
#print axioms FiberMix.ineqStep_eq_self_iff
#check @FiberMix.projOrig_injective_on_ker
#print axioms FiberMix.projOrig_injective_on_ker
#check @FiberMix.ineqWidth_eq_sup_min_max
#print axioms FiberMix.ineqWidth_eq_sup_min_max
