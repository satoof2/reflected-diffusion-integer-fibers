import ReflectedFiber.Applications.OrderOfLimits.Inner
import ReflectedFiber.Applications.OrderOfLimits.Outer

/-!
# Iterated and simultaneous limits

`th:discrete` (square.tex), its obstruction along `n = k` (`prop:obstruction`), and the example with
additional margins at the end of chapter 18 (tables.tex). `T` counts proposals and `L`, `n`, `k` are
integers. No exchange of limits is assumed or concluded: the iterated limits and the bounds along
the diagonal are separate theorems about the same walks.

Iterated limits, `n → ∞` (`L → ∞`) first, then `k → ∞`:
* `discrete`: `T^σ_{k,n}(α) / (k n²)` has the iterated limit `1/2`, for `n I` and the worst start.
* `discrete_tv`: the distance after `⌊c k n²⌋` proposals has the iterated limit `1` for `c < 1/2`
  and `0` for `c > 1/2`.
* `added`: with `k` additional margins `⌊√L⌋` on each side, `T(ε) / (k L²)` has the limit `2`.

Simultaneous limits:
* `discrete_diag`, `discrete_diag_tv`: along `n = k` the ratio of `discrete` tends to infinity, and
  the distance after `⌊(1-δ) k³ log k⌋` proposals tends to one.
* `added_diag`: along `L = k`, `liminf T(ε) / (k³ log k) ≥ 8`. `added_diag_atTop`: the ratio of
  `added` tends to infinity.

No upper bound along the diagonals is claimed.
-/

noncomputable section
namespace ReflectedFiber.OrderOfLimits

open Filter Set Topology
open SquareReflection (hit)
open SquareMixing (MixStart Fσ unitHeatKernel unitHeatKernel_spec)

/-- `lim_{k → ∞} lim_{n → ∞} f k n = a`: the inner limits exist for every fixed `k ≥ 2`, and
they converge. Nothing is said about `f` along sequences with `k` and `n` tending to infinity
together. -/
def IteratedLimit (f : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ l : ℕ → ℝ, (∀ k ≥ 2, Tendsto (f k) atTop (𝓝 (l k))) ∧ Tendsto l atTop (𝓝 a)

private theorem nontriv {k : ℕ} (h : 2 ≤ k) : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h

/-! ### Iterated limits -/

/-- **`th:discrete`, times**, for `σ = I` and the worst start. The inner limit is
`(k-1)² τ_k^σ(α) / k`. -/
theorem discrete (σ : MixStart) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IteratedLimit (fun k n => (squareTime σ k n α : ℝ) / (k * (n : ℝ) ^ 2)) (1 / 2) := by
  refine ⟨fun k => ((k : ℝ) - 1) ^ 2 * hit (Fσ unitHeatKernel σ k) α / k, fun k hk => ?_, ?_⟩
  · have := nontriv hk
    refine ((inner_time k (unitHeatKernel_spec k hk) σ hα.1 hα.2).div_const (k : ℝ)).congr
      fun n => ?_
    rw [div_div, mul_comm]
  · simpa using outer_time unitHeatKernel_spec σ hα 1 1

/-- **`th:discrete`, distances**, after `⌊c k n²⌋` proposals. -/
theorem discrete_tv (σ : MixStart) {c : ℝ} (hc : 0 < c) (hne : c ≠ 1 / 2) :
    IteratedLimit (fun k n => squareTV σ k n ⌊c * k * (n : ℝ) ^ 2⌋₊)
      (if c < 1 / 2 then 1 else 0) := by
  refine ⟨fun k => Fσ unitHeatKernel σ k (c * k / ((k : ℝ) - 1) ^ 2), fun k hk => ?_,
    outer_tv unitHeatKernel_spec σ hc hne⟩
  have := nontriv hk
  have : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  exact inner_tv k (unitHeatKernel_spec k hk) σ (by positivity)

/-- **Additional margins, iterated limit.** The inner limit is `(2k-1)² τ_k^*(ε) / k`. -/
theorem added {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IteratedLimit (fun k L => (addedTime k L ε : ℝ) / (k * (L : ℝ) ^ 2)) 2 := by
  refine ⟨fun k => (2 * (k : ℝ) - 1) ^ 2 * hit (Fσ unitHeatKernel .worst k) ε / k,
    fun k hk => ?_, ?_⟩
  · refine ((inner_added hk (unitHeatKernel_spec k hk) hε.1 hε.2).div_const (k : ℝ)).congr
      fun L => ?_
    rw [div_div, mul_comm]
  · have h := outer_time unitHeatKernel_spec .worst hε 2 1
    norm_num at h ⊢
    exact h

/-! ### Simultaneous limits -/

/-- **`prop:obstruction`, times**: along `n = k` the ratio of `discrete` diverges,
for both starts. -/
theorem discrete_diag (σ : MixStart) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (squareTime σ k k α : ℝ) / (k * (k : ℝ) ^ 2)) atTop atTop := by
  cases σ with
  | vertex =>
    refine (DiagonalLimit.square_mixingTimeFrom_div_cube hα.1 hα.2).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have := nontriv hk
    rw [dite_eq_left hk, squareTime_vertex_diag, ← pow_succ']
  | worst =>
    refine (DiagonalLimit.square_mixingTime_div_cube hα.1 hα.2).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have := nontriv hk
    rw [squareTime_worst_diag, ← pow_succ']

/-- **`prop:obstruction`, distances**, for both starts. -/
theorem discrete_diag_tv (σ : MixStart) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (fun k : ℕ => squareTV σ k k ⌊(1 - δ) * ((k : ℝ) ^ 3 * Real.log k)⌋₊) atTop
      (𝓝 1) := by
  have hv : Tendsto (fun k : ℕ => squareTV .vertex k k ⌊(1 - δ) * ((k : ℝ) ^ 3 * Real.log k)⌋₊)
      atTop (𝓝 1) := by
    refine (DiagonalLimit.square_tv_tendsto_one hδ hδ').congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have := nontriv hk
    rw [dite_eq_left hk, squareTV_vertex_diag]
    rfl
  cases σ with
  | vertex => exact hv
  | worst =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 2] with k hk <;> have := nontriv hk <;>
      rw [squareTV_worst]
    · rw [squareTV_vertex]
      exact Profile.tv_le_worstTV' _ _ _ _
    · exact (Profile.worstTV_mem_Icc _ _ _).2

/-- **Additional margins, simultaneous limit** along `L = k`, on the scale `k³ log k`. This is a
lower bound; the matching upper bound is open. -/
theorem added_diag {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ((8 : ℝ) : EReal) ≤ liminf (fun k : ℕ =>
      (((addedTime k k ε : ℝ) / ((k : ℝ) ^ 3 * Real.log k) : ℝ) : EReal)) atTop := by
  refine (DiagonalLimit.added_mixingTime_liminf hε.1 hε.2).trans_eq (liminf_congr ?_)
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [addedTime_diag hk]
  rfl

/-- The iterated limit `2` of `added` is not the limit along `L = k`. -/
theorem added_diag_atTop {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => (addedTime k k ε : ℝ) / (k * (k : ℝ) ^ 2)) atTop atTop := by
  have h := eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (show (1 : ℝ) < 8 by norm_num)) (added_diag hε))
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h, eventually_ge_atTop 2] with k h1 hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hl := Real.log_pos hk1
  have h2 := EReal.coe_lt_coe_iff.1 h1
  rw [lt_div_iff₀ (by positivity), one_mul] at h2
  rw [Function.comp_apply, le_div_iff₀ (by positivity)]
  calc _ = (k : ℝ) ^ 3 * Real.log k := by ring
    _ ≤ _ := h2.le

end ReflectedFiber.OrderOfLimits
