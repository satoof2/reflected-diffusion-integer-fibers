import ReflectedFiber.Applications.TransferModels

/-! Checks of the hypotheses, of the public types and of the axioms. -/

set_option linter.unusedSimpArgs false

open FiberMix FiberMix.Network Filter Topology ReflectedFiber ReflectedFiber.NetworkWidth
open ReflectedFiber.TransferModels

/-! ### Particles on graphs -/

/-- The path on four sites: Theorem A holds and the coefficient has two different eigenvalues. -/
example : ∃ (S : ScalingLimit (Sites.family (Sites.path 4) (Sites.path_connected (by norm_num))
      (by norm_num))) (C : S.V →L[ℝ] S.V), Sites.IsLimit _ _ _ S C ∧
    ∃ (a b : ℝ) (v w : S.V), a ≠ b ∧ v ≠ 0 ∧ w ≠ 0 ∧ C v = a • v ∧ C w = b • w := by
  obtain ⟨S, C, h⟩ := Sites.exists_limit (Sites.path 4) (Sites.path_connected (by norm_num))
    (by norm_num)
  exact ⟨S, C, h, h.exists_unequal_eigenvalues (Sites.path_ne_top (by norm_num))⟩

/-- The three-route problem of the chart exists. -/
example : ∃ (S : ScalingLimit Chart.threeFamily) (C : S.V →L[ℝ] S.V),
    Sites.IsLimit ⊤ Chart.three_connected (by norm_num) S C := Sites.exists_limit _ _ _

/-! ### A saturated bridge -/

theorem scale_limit (a : ℕ → ℕ) (ha : ∀ k, a k = k + 1) :
    Tendsto (fun k : ℕ => (((k : ℤ) + 1 : ℤ) : ℝ) / (a k : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun k : ℕ => ?_
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [ha]; push_cast
  exact (div_self this).symm

/-- `H = p = q = U = L`: the bridge has no free capacity. -/
def saturated : Flows.Family bridgeNet where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  supply k := bridgeSupply (k + 1)
  lower _ := 0
  upper k := bridgeCap (k + 1) (k + 1) (k + 1)
  feasible k := ⟨⟨![0, 0, k + 1, k + 1, k + 1], (bridgeNet_feasible_iff _ _ _ _ _).2 (by
    simp; omega)⟩⟩

/-- The capacity of the bridge need not be strict: the limiting time is `4 H(ε)`. -/
example : ∃ hne : bridgeNet.cycleVecs.Nonempty, ∃ κ,
    Body.IsHeatKernel (Set.Icc (0 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ) κ ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun k => ((saturated.fibers hne).mixTime k ε : ℝ) / (saturated.scale k : ℝ) ^ 2)
        atTop (𝓝 (4 * Body.mixTime (Set.Icc (0 : ℝ) 1) κ ε)) := by
  have h1 := scale_limit saturated.scale fun _ => rfl
  obtain ⟨hne, -, h⟩ := Flows.bridge_two_routes saturated (Hk := fun k => (k : ℤ) + 1)
    (pk := fun k => (k : ℤ) + 1) (qk := fun k => (k : ℤ) + 1) (Uk := fun k => (k : ℤ) + 1) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) h1 h1 h1 h1
    (by norm_num : max (0 : ℝ) (1 - 1) < min 1 1)
  obtain ⟨κ, hκ⟩ := Flows.exists_unitKernel
  refine ⟨hne, κ, hκ, fun ε h0 h2 => ?_⟩
  have := h κ hκ ε h0 h2
  norm_num at this
  exact this

/-! ### Two edge-disjoint cycles -/

/-- Two pairs of parallel arcs in series. -/
def seriesNet : Network (Fin 3) (Fin 4) where
  tail := ![0, 0, 1, 1]
  head := ![1, 1, 2, 2]
  tail_ne_head := by decide

/-- The two cycles have no common arc, and there is no other cycle. -/
theorem series_disjoint :
    Flows.DisjointCycles seriesNet {![1, -1, 0, 0], ![0, 0, 1, -1]} where
  cycles g := by
    have n1 : (-![1, -1, 0, 0] : Fin 4 → ℤ) = ![-1, 1, 0, 0] := by decide
    have n2 : (-![0, 0, 1, -1] : Fin 4 → ℤ) = ![0, 0, -1, 1] := by decide
    have m1 : ![1, -1, 0, 0] ∈ seriesNet.cycleVecs := by
      have := parallel_mem_cycleVecs seriesNet (e := 0) (e' := 1) (by decide) rfl rfl
      convert this using 1; decide
    have m2 : ![0, 0, 1, -1] ∈ seriesNet.cycleVecs := by
      have := parallel_mem_cycleVecs seriesNet (e := 2) (e' := 3) (by decide) rfl rfl
      convert this using 1; decide
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg]
    constructor
    · intro hg
      have h0 := congrFun (seriesNet.cycleVecs_div hg) 0
      have h2 := congrFun (seriesNet.cycleVecs_div hg) 2
      have hz := seriesNet.cycleVecs_ne_zero hg
      obtain ⟨c, rfl⟩ := seriesNet.mem_cycleVecs.1 hg
      replace h0 : c.vec (0 : Fin 4) + c.vec (1 : Fin 4) = 0 := by
        simpa [Network.div, inc, seriesNet, Fin.sum_univ_four] using h0
      replace h2 : c.vec (2 : Fin 4) + c.vec (3 : Fin 4) = 0 := by
        have : -c.vec (2 : Fin 4) + -c.vec (3 : Fin 4) = 0 := by
          simpa [Network.div, inc, seriesNet, Fin.sum_univ_four] using h2
        omega
      have hlen : (c.len : ℤ) ≤ 3 := by
        have := Fintype.card_le_of_injective _ c.vert_inj
        simp at this
        exact_mod_cast this
      rw [← c.sum_abs_vec, Fin.sum_univ_four] at hlen
      have h1 : c.vec (1 : Fin 4) = -c.vec (0 : Fin 4) := by omega
      have h3 : c.vec (3 : Fin 4) = -c.vec (2 : Fin 4) := by omega
      have e : c.vec = ![c.vec (0 : Fin 4), -c.vec (0 : Fin 4), c.vec (2 : Fin 4),
          -c.vec (2 : Fin 4)] := by
        funext i
        fin_cases i
        exacts [rfl, h1, rfl, h3]
      have v0 : c.vec (0 : Fin 4) = 0 ∨ c.vec (0 : Fin 4) = 1 ∨ c.vec (0 : Fin 4) = -1 := c.vec_mem 0
      have v2 : c.vec (2 : Fin 4) = 0 ∨ c.vec (2 : Fin 4) = 1 ∨ c.vec (2 : Fin 4) = -1 := c.vec_mem 2
      rw [h1, h3] at hlen
      rw [e] at hz ⊢
      rcases v0 with a | a | a <;> rcases v2 with b | b | b <;> rw [a, b] at hlen hz ⊢ <;>
        revert hlen hz <;> decide
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact m1
      · exact m2
      · exact seriesNet.neg_mem_cycleVecs m1
      · exact seriesNet.neg_mem_cycleVecs m2
  neg_notMem := by decide
  disjoint := by decide

/-- Supply `L` and capacities `L` in both pairs. -/
def series : Flows.Family seriesNet where
  scale k := k + 1
  scale_pos k := k.succ_pos
  tendsto_scale := tendsto_add_atTop_nat 1
  supply k := ![k + 1, 0, -(k + 1)]
  lower _ := 0
  upper k _ := k + 1
  feasible k := ⟨⟨![k + 1, 0, k + 1, 0], by
    refine ⟨fun e => ?_, funext fun v => ?_⟩
    · fin_cases e <;> simp <;> omega
    · fin_cases v <;> simp [Network.div, inc, seriesNet, Fin.sum_univ_four]⟩⟩

theorem series_strict : Flows.StrictLimit series ![1, 0, -1] 0 1 (fun _ => 1 / 2) where
  supply v := by
    have h1 := scale_limit series.scale fun _ => rfl
    fin_cases v
    · simpa [series] using h1
    · simp [series]
    · exact h1.neg.congr fun k => by rw [← neg_div, ← Int.cast_neg]; rfl
  lower e := by simp [series]
  upper e := by simpa [series] using scale_limit series.scale fun _ => rfl
  balance := by
    funext v
    fin_cases v <;> simp [Flows.rdiv_apply, inc, seriesNet, Fin.sum_univ_four] <;> norm_num
  weak e := by simp; norm_num
  strict e _ := by simp; norm_num

/-- The hypotheses for two edge-disjoint cycles are satisfiable. -/
example (hne : seriesNet.cycleVecs.Nonempty) :=
  Flows.tendsto_disjoint hne series_strict series_disjoint

/-! ### Types and axioms -/

#check @ReflectedFiber.TransferModels.Sites.siteData_prob
#check @ReflectedFiber.TransferModels.Sites.reachable
#check @ReflectedFiber.TransferModels.Sites.exists_limit
#check @ReflectedFiber.TransferModels.Sites.IsLimit.quadratic
#check @ReflectedFiber.TransferModels.Sites.IsLimit.exists_unequal_eigenvalues
#check @ReflectedFiber.TransferModels.Sites.IsLimit.conormal_apply
#check @ReflectedFiber.TransferModels.Sites.IsLimit.conormal_neg_iff
#check @ReflectedFiber.TransferModels.Sites.complete_apply
#check @ReflectedFiber.TransferModels.Sites.path_connected
#check @ReflectedFiber.TransferModels.Sites.path_ne_top
#check @ReflectedFiber.TransferModels.Sites.rateOne_eq
#check @ReflectedFiber.TransferModels.Sites.hasSum_rateOne
#check @ReflectedFiber.TransferModels.Flows.circ_le_span
#check @ReflectedFiber.TransferModels.Flows.StrictLimit
#check @ReflectedFiber.TransferModels.Flows.StrictLimit.approx
#check @ReflectedFiber.TransferModels.Flows.cycleOp_apply
#check @ReflectedFiber.TransferModels.Flows.isPosDef_cycleOp
#check @ReflectedFiber.TransferModels.Flows.arcVariance_eq_zero_iff
#check @ReflectedFiber.TransferModels.Flows.arcVariance_eq_moves
#check @ReflectedFiber.TransferModels.Flows.bridge_variance
#check @ReflectedFiber.TransferModels.Flows.bridge_flow_constant
#check @ReflectedFiber.TransferModels.Flows.exists_limit
#check @ReflectedFiber.TransferModels.Flows.Limit.projection
#check @ReflectedFiber.TransferModels.Flows.tendsto_mixTime
#check @ReflectedFiber.TransferModels.Flows.hit_flow
#check @ReflectedFiber.TransferModels.Flows.DisjointCycles.coefficient
#check @ReflectedFiber.TransferModels.Flows.DisjointCycles.exists_box
#check @ReflectedFiber.TransferModels.Flows.tendsto_disjoint
#check @ReflectedFiber.TransferModels.Flows.tendsto_oneCycle
#check @ReflectedFiber.TransferModels.Flows.exists_unitKernel
#check @ReflectedFiber.TransferModels.Flows.bridge_two_routes
#check @ReflectedFiber.TransferModels.Chart.chartOp_smul_iff
#check @ReflectedFiber.TransferModels.Chart.chart_conormal
#check @ReflectedFiber.TransferModels.Chart.threeNet_cycles
#check @ReflectedFiber.TransferModels.Chart.gram_three
#check @ReflectedFiber.TransferModels.Chart.chartOp_three
#check @ReflectedFiber.TransferModels.Chart.coefficient_mul_gram
#check @ReflectedFiber.TransferModels.Chart.push_three
#check @ReflectedFiber.TransferModels.Chart.chartOp_three_not_scalar
#check @ReflectedFiber.TransferModels.Chart.coords_body
#check @ReflectedFiber.TransferModels.Chart.heatKernel_three

#print axioms ReflectedFiber.TransferModels.rowSum
#print axioms ReflectedFiber.TransferModels.rowSum_add
#print axioms ReflectedFiber.TransferModels.rowSum_sub
#print axioms ReflectedFiber.TransferModels.rowSum_smul
#print axioms ReflectedFiber.TransferModels.rowSum_move
#print axioms ReflectedFiber.TransferModels.polytope
#print axioms ReflectedFiber.TransferModels.Frozen
#print axioms ReflectedFiber.TransferModels.total
#print axioms ReflectedFiber.TransferModels.norm_le_total
#print axioms ReflectedFiber.TransferModels.isCompact_polytope
#print axioms ReflectedFiber.TransferModels.rowSum_state
#print axioms ReflectedFiber.TransferModels.exists_state_near
#print axioms ReflectedFiber.TransferModels.Approx
#print axioms ReflectedFiber.TransferModels.Approx.exists_slack
#print axioms ReflectedFiber.TransferModels.Approx.self_mem
#print axioms ReflectedFiber.TransferModels.Approx.eventually_near
#print axioms ReflectedFiber.TransferModels.Approx.exists_smul_mem
#print axioms ReflectedFiber.TransferModels.Approx.exists_scalingLimit
#print axioms ReflectedFiber.TransferModels.Approx.mem_K_iff
#print axioms ReflectedFiber.TransferModels.Approx.mem_V_iff
#print axioms ReflectedFiber.TransferModels.Approx.move_mem_V
#print axioms ReflectedFiber.TransferModels.Approx.mem_tight_iff
#print axioms ReflectedFiber.TransferModels.Approx.isSmoothFace
#print axioms ReflectedFiber.TransferModels.Approx.exists_operator
#print axioms ReflectedFiber.TransferModels.tendsto_mixTime
#print axioms ReflectedFiber.TransferModels.worstTV_chart
#print axioms ReflectedFiber.TransferModels.mixTime_chart
#print axioms ReflectedFiber.TransferModels.Sites.transfer
#print axioms ReflectedFiber.TransferModels.Sites.transfer_apply
#print axioms ReflectedFiber.TransferModels.Sites.transfer_self
#print axioms ReflectedFiber.TransferModels.Sites.neg_transfer
#print axioms ReflectedFiber.TransferModels.Sites.transfer_eq
#print axioms ReflectedFiber.TransferModels.Sites.sum_transfer
#print axioms ReflectedFiber.TransferModels.Sites.pairs
#print axioms ReflectedFiber.TransferModels.Sites.mem_pairs
#print axioms ReflectedFiber.TransferModels.Sites.transfer_injOn
#print axioms ReflectedFiber.TransferModels.Sites.card_pairs
#print axioms ReflectedFiber.TransferModels.Sites.exists_adj
#print axioms ReflectedFiber.TransferModels.Sites.laplacian
#print axioms ReflectedFiber.TransferModels.Sites.laplacian_mulVec
#print axioms ReflectedFiber.TransferModels.Sites.laplacian_mulVec'
#print axioms ReflectedFiber.TransferModels.Sites.laplacian_quadratic
#print axioms ReflectedFiber.TransferModels.Sites.pairs_nonempty
#print axioms ReflectedFiber.TransferModels.Sites.siteData
#print axioms ReflectedFiber.TransferModels.Sites.siteData_s
#print axioms ReflectedFiber.TransferModels.Sites.siteData_prob
#print axioms ReflectedFiber.TransferModels.Sites.mem_fiber
#print axioms ReflectedFiber.TransferModels.Sites.move_mem
#print axioms ReflectedFiber.TransferModels.Sites.add_transfer_mem
#print axioms ReflectedFiber.TransferModels.Sites.reachable_walk
#print axioms ReflectedFiber.TransferModels.Sites.reachable
#print axioms ReflectedFiber.TransferModels.Sites.family
#print axioms ReflectedFiber.TransferModels.Sites.center
#print axioms ReflectedFiber.TransferModels.Sites.rowSum_siteData
#print axioms ReflectedFiber.TransferModels.Sites.approx
#print axioms ReflectedFiber.TransferModels.Sites.sum_moves
#print axioms ReflectedFiber.TransferModels.Sites.inner_transfer
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit
#print axioms ReflectedFiber.TransferModels.Sites.exists_limit
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit.quadratic
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit.eq_top_of_scalar
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit.exists_unequal_eigenvalues
#print axioms ReflectedFiber.TransferModels.Sites.laplacian_congr
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit.conormal_apply
#print axioms ReflectedFiber.TransferModels.Sites.IsLimit.conormal_neg_iff
#print axioms ReflectedFiber.TransferModels.Sites.complete_apply
#print axioms ReflectedFiber.TransferModels.Sites.path
#print axioms ReflectedFiber.TransferModels.Sites.path_connected
#print axioms ReflectedFiber.TransferModels.Sites.path_ne_top
#print axioms ReflectedFiber.TransferModels.Sites.rateOne
#print axioms ReflectedFiber.TransferModels.Sites.rateOne_eq
#print axioms ReflectedFiber.TransferModels.Sites.hasSum_rateOne
#print axioms ReflectedFiber.TransferModels.Flows.rdiv
#print axioms ReflectedFiber.TransferModels.Flows.rdiv_apply
#print axioms ReflectedFiber.TransferModels.Flows.rdiv_cast
#print axioms ReflectedFiber.TransferModels.Flows.rdiv_cycle
#print axioms ReflectedFiber.TransferModels.Flows.exists_rightInverse
#print axioms ReflectedFiber.TransferModels.Flows.Family
#print axioms ReflectedFiber.TransferModels.Flows.Family.fibers
#print axioms ReflectedFiber.TransferModels.Flows.Family.flowEquiv
#print axioms ReflectedFiber.TransferModels.Flows.low
#print axioms ReflectedFiber.TransferModels.Flows.high
#print axioms ReflectedFiber.TransferModels.Flows.forall_index
#print axioms ReflectedFiber.TransferModels.Flows.pair
#print axioms ReflectedFiber.TransferModels.Flows.pair_low
#print axioms ReflectedFiber.TransferModels.Flows.pair_high
#print axioms ReflectedFiber.TransferModels.Flows.vertexRow
#print axioms ReflectedFiber.TransferModels.Flows.arcRow
#print axioms ReflectedFiber.TransferModels.Flows.forall_row
#print axioms ReflectedFiber.TransferModels.Flows.rowSum_eq
#print axioms ReflectedFiber.TransferModels.Flows.rowSum_vertex
#print axioms ReflectedFiber.TransferModels.Flows.rowSum_arc
#print axioms ReflectedFiber.TransferModels.Flows.kernel_iff
#print axioms ReflectedFiber.TransferModels.Flows.OnCycle
#print axioms ReflectedFiber.TransferModels.Flows.vec
#print axioms ReflectedFiber.TransferModels.Flows.vec_apply
#print axioms ReflectedFiber.TransferModels.Flows.circ
#print axioms ReflectedFiber.TransferModels.Flows.mem_circ
#print axioms ReflectedFiber.TransferModels.Flows.cycle_mem_circ
#print axioms ReflectedFiber.TransferModels.Flows.circ_le_span
#print axioms ReflectedFiber.TransferModels.Flows.circulation_eq_zero
#print axioms ReflectedFiber.TransferModels.Flows.rdiv_neg_zero
#print axioms ReflectedFiber.TransferModels.Flows.frozen_low_iff
#print axioms ReflectedFiber.TransferModels.Flows.frozen_high_iff
#print axioms ReflectedFiber.TransferModels.Flows.StrictLimit
#print axioms ReflectedFiber.TransferModels.Flows.StrictLimit.approx
#print axioms ReflectedFiber.TransferModels.Flows.cycleOp
#print axioms ReflectedFiber.TransferModels.Flows.cycleOp_apply
#print axioms ReflectedFiber.TransferModels.Flows.inner_cycleOp
#print axioms ReflectedFiber.TransferModels.Flows.eq_zero_of_orthogonal
#print axioms ReflectedFiber.TransferModels.Flows.isPosDef_cycleOp
#print axioms ReflectedFiber.TransferModels.Flows.arcVariance
#print axioms ReflectedFiber.TransferModels.Flows.arcVariance_eq_zero_iff
#print axioms ReflectedFiber.TransferModels.Flows.not_onCycle_bridge
#print axioms ReflectedFiber.TransferModels.Flows.bridge_variance
#print axioms ReflectedFiber.TransferModels.Flows.flowBody
#print axioms ReflectedFiber.TransferModels.Flows.pair_injective
#print axioms ReflectedFiber.TransferModels.Flows.inner_pair
#print axioms ReflectedFiber.TransferModels.Flows.toE_liftVec
#print axioms ReflectedFiber.TransferModels.Flows.sum_moves
#print axioms ReflectedFiber.TransferModels.Flows.prob_eq
#print axioms ReflectedFiber.TransferModels.Flows.chartMap
#print axioms ReflectedFiber.TransferModels.Flows.chartMap_coe
#print axioms ReflectedFiber.TransferModels.Flows.inner_adjoint
#print axioms ReflectedFiber.TransferModels.Flows.chart_coefficient
#print axioms ReflectedFiber.TransferModels.Flows.Limit
#print axioms ReflectedFiber.TransferModels.Flows.exists_limit
#print axioms ReflectedFiber.TransferModels.Flows.Limit.preimage
#print axioms ReflectedFiber.TransferModels.Flows.Limit.projection
#print axioms ReflectedFiber.TransferModels.Flows.flowBody_regular
#print axioms ReflectedFiber.TransferModels.Flows.tendsto_mixTime
#print axioms ReflectedFiber.TransferModels.Flows.hit_flow
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.mem_cycle
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.value
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.exists_arc
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.sum_even
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.card
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.nonempty
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.comb
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.comb_coe
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.comb_apply
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.comb_injective
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.comb_surjective
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.params
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.params_apply
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.coefficient
#print axioms ReflectedFiber.TransferModels.Flows.DisjointCycles.exists_box
#print axioms ReflectedFiber.TransferModels.Flows.isPosDef_smul_id
#print axioms ReflectedFiber.TransferModels.Flows.tendsto_disjoint
#print axioms ReflectedFiber.TransferModels.Flows.tendsto_oneCycle
#print axioms ReflectedFiber.TransferModels.Flows.exists_unitKernel
#print axioms ReflectedFiber.TransferModels.Flows.bridge_two_routes
#print axioms ReflectedFiber.TransferModels.Chart.chartOp
#print axioms ReflectedFiber.TransferModels.Chart.gram
#print axioms ReflectedFiber.TransferModels.Chart.chartOp_apply
#print axioms ReflectedFiber.TransferModels.Chart.inner_gram
#print axioms ReflectedFiber.TransferModels.Chart.adjoint_adjoint_symm
#print axioms ReflectedFiber.TransferModels.Chart.chartOp_gram
#print axioms ReflectedFiber.TransferModels.Chart.chartOp_smul_iff
#print axioms ReflectedFiber.TransferModels.Chart.chart_conormal
#print axioms ReflectedFiber.TransferModels.Chart.threeNet
#print axioms ReflectedFiber.TransferModels.Chart.threeNet_cycles
#print axioms ReflectedFiber.TransferModels.Chart.three_connected
#print axioms ReflectedFiber.TransferModels.Chart.threeFamily
#print axioms ReflectedFiber.TransferModels.Chart.matT
#print axioms ReflectedFiber.TransferModels.Chart.matG
#print axioms ReflectedFiber.TransferModels.Chart.coords
#print axioms ReflectedFiber.TransferModels.Chart.coords_apply
#print axioms ReflectedFiber.TransferModels.Chart.coords_symm
#print axioms ReflectedFiber.TransferModels.Chart.three_scalar
#print axioms ReflectedFiber.TransferModels.Chart.gram_three
#print axioms ReflectedFiber.TransferModels.Chart.chartOp_three
#print axioms ReflectedFiber.TransferModels.Chart.coefficient_mul_gram
#print axioms ReflectedFiber.TransferModels.Chart.coefficient_eq_sum
#print axioms ReflectedFiber.TransferModels.Chart.push_three
#print axioms ReflectedFiber.TransferModels.Chart.chartOp_three_not_scalar
#print axioms ReflectedFiber.TransferModels.Chart.drawnTriangle
#print axioms ReflectedFiber.TransferModels.Chart.coords_body
#print axioms ReflectedFiber.TransferModels.Chart.heatKernel_three
#print axioms ReflectedFiber.TransferModels.Flows.arcVariance_eq_moves
#print axioms ReflectedFiber.TransferModels.Flows.bridge_flow_constant
