import ReflectedFiber.Applications.ThinMargins
import ReflectedFiber.Applications.TriangleFold.Heat
import ReflectedFiber.Consequences.NoCutoff

/-!
# The `2 × 3` tables with row sums `(n, 2n)` and column sums `(n, n, n)`

The time scale is the square of the total count `N = 3n`. The scaling limit of the family is mapped
to `tri` by the first row divided by `n`.

* `effective_eq`: the effective matrix of Theorem A is `1/2` in the Frobenius metric of the tables.
* `chartEquiv_speed`: in the coordinates of the first row divided by `n` it is `9/4`.
* `table_worstTV`: the worst TV distance of the limiting diffusion is the integral of the appendix.
* `table_profile`, `table_mixing`: the walk on the tables converges to it on the scale `N²`.
-/

noncomputable section

namespace ReflectedFiber.TriangleFold

open Real MeasureTheory Set Filter Topology ReflectedFiber.ThinMargins
open scoped RealInnerProductSpace

/-- Row sums `(n, 2n)`, column sums `(n, n, n)`, `n = k + 1`, on the scale `N = 3n`. -/
def data : ThinMarginData 2 2 2 3 3 3 where
  hr := le_rfl
  hrM := le_rfl
  hMR := le_rfl
  hs := by norm_num
  hsN := le_rfl
  hNS := le_rfl
  scale k := 3 * (k + 1)
  scale_pos k := by positivity
  tendsto_scale := (tendsto_add_atTop_nat 1).const_mul_atTop' (by norm_num)
  rowSum k := ![k + 1, 2 * (k + 1)]
  colSum k := fun _ => k + 1
  total_eq k := by simp [Fin.sum_univ_two]; ring
  α := ![1 / 3, 2 / 3]
  β := fun _ => 1 / 3
  α_pos i := by fin_cases i <;> norm_num
  β_pos j := by norm_num
  row_lim i := by
    have hne (k : ℕ) : ((k : ℝ) + 1) ≠ 0 := by positivity
    fin_cases i
    · refine tendsto_const_nhds.congr fun k => ?_
      have := hne k
      simp
      field_simp
    · refine tendsto_const_nhds.congr fun k => ?_
      have := hne k
      simp
      field_simp
  col_lim j := by
    have hne (k : ℕ) : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [dite_eq_left j.2]
    refine tendsto_const_nhds.congr fun k => ?_
    have := hne k
    push_cast
    field_simp
  row_div i _ := by
    fin_cases i
    · exact tendsto_add_atTop_nat 1
    · exact (tendsto_add_atTop_nat 1).const_mul_atTop' (by norm_num)
  col_div j _ := tendsto_add_atTop_nat 1
  rowBound _ := 0
  colBound _ := 0
  row_fixed i hi := absurd i.2 (by omega)
  col_fixed j hj := absurd j.2 (by omega)

/-- The scaling limit of the tables. -/
abbrev lim := data.tailScalingLimit

/-- The entry of a displacement in row `i` and column `j`. -/
def entry (v : E (2 * 3)) (i : Fin 2) (j : Fin 3) : ℝ := v (cellEquiv 2 3 (i, j))

theorem mem_V {v : E (2 * 3)} : v ∈ lim.V ↔
    (∀ i, ∑ j, entry v i j = 0) ∧ ∀ j, ∑ i, entry v i j = 0 := by
  rw [data.tailScalingLimit_V_eq]
  refine ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨fun i j hij => (hij ⟨i.2, j.2⟩).elim, h.1, h.2⟩⟩

theorem entries (v : lim.V) : entry v 0 0 = -(entry v 0 1 + entry v 0 2) ∧
    entry v 1 0 = entry v 0 1 + entry v 0 2 ∧ entry v 1 1 = -entry v 0 1 ∧
    entry v 1 2 = -entry v 0 2 := by
  obtain ⟨h1, h2⟩ := mem_V.1 v.2
  have a := h1 0
  have b := h2 0
  have c := h2 1
  have d := h2 2
  simp only [Fin.sum_univ_three, Fin.sum_univ_two] at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem inner_entries (v w : lim.V) : ⟪v, w⟫ =
    2 * (2 * (entry v 0 1 * entry w 0 1) + entry v 0 1 * entry w 0 2 + entry v 0 2 * entry w 0 1 +
      2 * (entry v 0 2 * entry w 0 2)) := by
  have h : ⟪v, w⟫ = ∑ i, ∑ j, entry v i j * entry w i j := by
    rw [Submodule.coe_inner, PiLp.inner_apply, ← (cellEquiv 2 3).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [entry, mul_comm]
  obtain ⟨a, b, c, d⟩ := entries v
  obtain ⟨a', b', c', d'⟩ := entries w
  rw [h]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, a, b, c, d, a', b', c', d']
  ring

/-- The linear part of the map from displacements of tables to the plane of the triangle. -/
def chartLinear : lim.V →ₗ[ℝ] V where
  toFun v := embed (3 * entry v 0 1, 3 * entry v 0 2)
  map_add' v w := by
    rw [← map_add]; congr 1
    ext <;> simp [entry] <;> ring
  map_smul' c v := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    ext <;> simp [entry] <;> ring

/-- The chart is a similarity with squared ratio `9/2`. -/
theorem inner_chartLinear (v w : lim.V) : ⟪chartLinear v, chartLinear w⟫ = 9 / 2 * ⟪v, w⟫ := by
  change ⟪embed _, embed _⟫ = _
  rw [inner_embed, inner_entries, dot]
  ring

theorem chartLinear_bijective : Function.Bijective chartLinear := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h := inner_chartLinear v v
    rw [hv, inner_zero_left] at h
    have h' : ⟪v, v⟫ = 0 := by linarith
    exact inner_self_eq_zero.1 h'
  · intro w
    obtain ⟨p, rfl⟩ := embed.surjective w
    let c : Fin 3 → ℝ := ![-(p.1 + p.2) / 3, p.1 / 3, p.2 / 3]
    let s : Fin 2 → ℝ := ![1, -1]
    let v : E (2 * 3) := WithLp.toLp 2 fun a => s ((cellEquiv 2 3).symm a).1 * c ((cellEquiv 2 3).symm a).2
    have he (i : Fin 2) (j : Fin 3) : entry v i j = s i * c j := by
      simp [entry, v]
    have hv : v ∈ lim.V := by
      rw [mem_V]
      constructor
      · intro i
        simp only [he, Fin.sum_univ_three, ← mul_add]
        have : c 0 + c 1 + c 2 = 0 := by simp [c]; ring
        rw [this, mul_zero]
      · intro j
        simp [he, Fin.sum_univ_two, s]
    refine ⟨⟨v, hv⟩, ?_⟩
    change embed (3 * entry v 0 1, 3 * entry v 0 2) = embed p
    congr 1
    simp only [he]
    ext <;> simp [s, c] <;> ring

/-- The linear part of the chart as an equivalence. -/
def chartEquiv : lim.V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective chartLinear chartLinear_bijective).toContinuousLinearEquiv

theorem chartEquiv_apply (v : lim.V) :
    chartEquiv v = embed (3 * entry v 0 1, 3 * entry v 0 2) := rfl

/-- The chart of the limit body: the first row divided by `n`, with the vertex `(1, 0, 0)` at zero. -/
abbrev tableChart := Neumann.chart chartEquiv (embed (1 / 3, 1 / 3))

theorem tableChart_apply (v : lim.V) :
    tableChart v = embed (3 * entry v 0 1 + 1 / 3, 3 * entry v 0 2 + 1 / 3) := by
  rw [Neumann.chart_apply, chartEquiv_apply, ← map_add]
  congr 1
  ext <;> simp [add_comm]

/-- **The limit body of the tables is the triangle.** -/
theorem body_eq : tableChart ⁻¹' tri = lim.body := by
  ext v
  rw [mem_preimage, tableChart_apply, embed_mem_tri, mem_triP]
  have hm : data.totalMass = 1 := by
    rw [ThinMarginData.totalMass, Fin.sum_univ_two]
    simp [data]; norm_num
  have hz (i : Fin 2) (j : Fin 3) : data.interiorPoint (cellEquiv 2 3 (i, j)) =
      data.α i * (1 / 3) := by
    rw [data.interiorPoint_apply, dite_eq_left i.2, dite_eq_left j.2, hm, div_one]
    rfl
  have h0 : data.α 0 = 1 / 3 := rfl
  have h1 : data.α 1 = 2 / 3 := rfl
  obtain ⟨a, b, c, d⟩ := entries v
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨(v : E (2 * 3)) + data.interiorPoint, ⟨?_, ?_, ?_, ?_⟩, add_sub_cancel_right _ _⟩
    · intro u
      obtain ⟨⟨i, j⟩, rfl⟩ := (cellEquiv 2 3).surjective u
      rw [PiLp.add_apply, hz]
      change 0 ≤ entry v i j + _
      have b0 : entry v 0 1 ≤ 2 / 9 := by linarith
      have b1 : entry v 0 2 ≤ 2 / 9 := by linarith
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, a, b, c, d, h0, h1] <;> linarith
    · intro i j hij
      exact (hij ⟨i.2, j.2⟩).elim
    · intro i
      have h5 := (mem_V.1 v.2).1 i
      have h6 : ∀ j : Fin 3, ((v : E (2 * 3)) + data.interiorPoint) (cellEquiv 2 3 (i, j)) =
          entry v i j + data.α i * (1 / 3) := fun j => by rw [PiLp.add_apply, hz]; rfl
      refine (Finset.sum_congr rfl fun j _ => h6 j).trans ?_
      rw [Finset.sum_add_distrib, h5]
      simp
      ring
    · intro j
      have h5 := (mem_V.1 v.2).2 j
      have h6 : ∀ i : Fin 2, ((v : E (2 * 3)) + data.interiorPoint) (cellEquiv 2 3 (i, j)) =
          entry v i j + data.α i * (1 / 3) := fun i => by rw [PiLp.add_apply, hz]; rfl
      refine (Finset.sum_congr rfl fun i _ => h6 i).trans ?_
      rw [Finset.sum_add_distrib, h5, Fin.sum_univ_two, h0, h1]
      change (0 : ℝ) + _ = 1 / 3
      norm_num
  · rintro ⟨x, hx, hxv⟩
    have h2 (j : Fin 3) : 0 ≤ entry v 0 j + 1 / 9 := by
      have h3 := hx.1 (cellEquiv 2 3 (0, j))
      have h4 : (x - data.interiorPoint) (cellEquiv 2 3 (0, j)) = entry v 0 j := by
        rw [entry, ← hxv]
      rw [PiLp.sub_apply, hz, h0] at h4
      linarith
    have k0 := h2 0
    have k1 := h2 1
    have k2 := h2 2
    rw [a] at k0
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- **The effective matrix of the tables is `1/2`** in the Frobenius metric. -/
theorem effective_eq {C : lim.V →L[ℝ] lim.V} (hC : IsEffective lim data.tailBoundedLabels C) :
    C = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ lim.V := by
  have h := (effective_allDiverging_speed data hC).2
  rw [h]
  congr 1
  norm_num

/-- **The generator is `(9/4) Δ`** in the coordinates of the first row divided by `n`. -/
theorem chartEquiv_speed (w : V) : speed w = chartEquiv
    (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ lim.V) ((chartEquiv : lim.V →L[ℝ] V).adjoint w)) := by
  obtain ⟨u, rfl⟩ := chartEquiv.surjective w
  have h : (chartEquiv : lim.V →L[ℝ] V).adjoint (chartEquiv u) = (9 / 2 : ℝ) • u := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (inner_chartLinear u v).trans (real_inner_smul_left u v (9 / 2)).symm
  rw [h, speed_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, map_smul,
    smul_smul]
  norm_num

variable {C : lim.V →L[ℝ] lim.V} {q : ℝ → lim.V → lim.V → ℝ} {t : ℝ}

/-- The distance from every start of the limiting table diffusion is that of the triangle. -/
theorem table_tv (hC : IsEffective lim data.tailBoundedLabels C)
    (hq : Body.IsHeatKernel lim.body C q) {q' : ℝ → V → V → ℝ}
    (hq' : Body.IsHeatKernel tri speed q') (ht : 0 < t) {x : lim.V} (hx : x ∈ lim.body) :
    Body.tv lim.body q t x = Body.tv tri q' t (tableChart x) := by
  have h1 := Neumann.isHeatKernel_comp_chart chartEquiv (embed (1 / 3, 1 / 3)) chartEquiv_speed hq'
  rw [body_eq] at h1
  rw [← effective_eq hC] at h1
  rw [← Neumann.tv_comp_chart, body_eq, Body.tv, Body.tv]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Body.ae_mem_vol lim.isCompact_body] with y hy
  rw [hq.eq lim.isCompact_body (Profile.convex_body lim) (Columns.interior_nonempty lim)
    hC.toIsPosDef h1 ht hx hy]

/-- **The worst TV distance of the limiting table diffusion is the integral of the appendix.** -/
theorem table_worstTV (hC : IsEffective lim data.tailBoundedLabels C)
    (hq : Body.IsHeatKernel lim.body C q) (ht : 0 < t) :
    Body.worstTV lim.body q t = ∫ p in Set.Icc (0 : P) (1, 1),
      |∑' k : Half, exp (-2 * π ^ 2 * t * Q (k : Index).1 (k : Index).2) *
        cos (2 * π * ((k : Index).1 * p.1 + (k : Index).2 * p.2))| := by
  obtain ⟨q', hq', -⟩ := exists_heatKernel
  rw [← worstTV_eq_half hq' ht]
  let e : lim.body ≃ tri :=
    { toFun x := ⟨tableChart x, (Set.ext_iff.1 body_eq (x : lim.V)).2 x.2⟩
      invFun y := ⟨tableChart.symm y, by
        rw [← body_eq, mem_preimage, Homeomorph.apply_symm_apply]; exact y.2⟩
      left_inv x := Subtype.ext (tableChart.symm_apply_apply x)
      right_inv y := Subtype.ext (tableChart.apply_symm_apply y) }
  exact e.iSup_congr fun x => (table_tv hC hq hq' ht x.2).symm

/-- The limiting profile of the tables. -/
def profile (t : ℝ) : ℝ := ∫ p in Set.Icc (0 : P) (1, 1),
  |∑' k : Half, exp (-2 * π ^ 2 * t * Q (k : Index).1 (k : Index).2) *
    cos (2 * π * ((k : Index).1 * p.1 + (k : Index).2 * p.2))|

/-- **The walk on the tables converges to the profile on the scale `N²`**, uniformly in time. -/
theorem table_profile : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t > 0,
    |data.tailFamily.worstTV k (data.tailFamily.clock k t) - profile t| < ε := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim data.tailBoundedLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef
  have hp := NeumannKernel.kernelProperties_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef hq
  have hk := Kernel.kernelLimit lim data.tailBoundedLabels hC hq
  intro ε hε
  filter_upwards [Profile.profileLimit hq hp hk ε hε] with k h t ht
  have h1 := h t ht
  rwa [table_worstTV hC hq ht] at h1

/-- The profile decreases strictly from one to zero. -/
theorem profile_strict : StrictAntiOn profile (Ioi 0) ∧ Tendsto profile (𝓝[>] 0) (𝓝 1) ∧
    Tendsto profile atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim data.tailBoundedLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef
  have hp := NeumannKernel.kernelProperties_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef hq
  obtain ⟨h1, h2, h3⟩ := Profile.strictProfile_body hq hp
  have e (t : ℝ) (ht : 0 < t) : Body.worstTV lim.body q t = profile t := table_worstTV hC hq ht
  refine ⟨h1.congr fun t ht => e t ht, h2.congr' ?_, h3.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using e t ht
  · filter_upwards [eventually_gt_atTop 0] with t ht using e t ht

/-- A limit of scaled mixing times along the tail is a limit along the whole family. -/
theorem tendsto_mixTime_of_tail {r M R s N S : ℕ} (d : ThinMarginData r M R s N S) {ε τ : ℝ}
    (h : Tendsto (fun k => (d.tailFamily.mixTime k ε : ℝ) / (d.tailFamily.scale k : ℝ) ^ 2)
      atTop (𝓝 τ)) :
    Tendsto (fun k => (d.family.mixTime k ε : ℝ) / (d.family.scale k : ℝ) ^ 2) atTop (𝓝 τ) :=
  (tendsto_add_atTop_iff_nat (f := fun k => (d.family.mixTime k ε : ℝ) / (d.family.scale k : ℝ) ^ 2)
    d.tailIndex).1 h

/-- **The limiting coefficient of the mixing time.** For each accuracy `ε` there is exactly one time
`τ` at which the profile equals `ε`, and the mixing times of the tables divided by `N²` tend to it.
Here `n = k + 1` and `N = 3 (k + 1)`, for all `k`. -/
theorem table_mixing {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ τ, 0 < τ ∧ profile τ = ε ∧ (∀ s, 0 < s → profile s = ε → s = τ) ∧
      Tendsto (fun k => (data.family.mixTime k ε : ℝ) / (data.family.scale k : ℝ) ^ 2)
        atTop (𝓝 τ) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective lim data.tailBoundedLabels
  obtain ⟨q, hq, -⟩ := NeumannKernel.exists_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef
  have hp := NeumannKernel.kernelProperties_heatKernel lim.isCompact_body
    (Profile.convex_body lim) (Columns.interior_nonempty lim) hC.toIsPosDef hq
  have hk := Kernel.kernelLimit lim data.tailBoundedLabels hC hq
  obtain ⟨a, b⟩ := NoCutoff.mixTime_spec hq hp h0 h1
  rw [table_worstTV hC hq a] at b
  refine ⟨_, a, b, fun s hs h => profile_strict.1.injOn hs a (h.trans b.symm), ?_⟩
  exact tendsto_mixTime_of_tail data (NoCutoff.tendsto_mixTime hq hp hk h0 h1)

/-- The margins and the scale of the family. -/
theorem data_spec (k : ℕ) : data.rowSum k = ![k + 1, 2 * (k + 1)] ∧ data.colSum k = (fun _ => k + 1) ∧
    data.family.scale k = 3 * (k + 1) := ⟨rfl, rfl, rfl⟩

end ReflectedFiber.TriangleFold
