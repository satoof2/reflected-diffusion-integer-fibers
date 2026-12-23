import ReflectedFiber.Applications.CellTime.Bridge
import ReflectedFiber.Applications.CellTime.Interval
import ReflectedFiber.Applications.FiniteCells.Test

/-!
# Two tables with identical limiting intervals

`paper/computation.tex`, the section of the same name. The `4 × 4` tables have margins `L, L` in two
rows and two columns. The other two margins on each side are

* `1, 1` in `twoUnits`: 34 labels, `D = 33 / 646`, free cell speed `33 / 2584`;
* `⌊√L⌋, 1` in `rootUnit`: 10 labels, `D = 23 / 304`, free cell speed `23 / 1216`. The margin
  `⌊√L⌋` diverges, so it belongs to the free margins and is not part of the labels.

`twoUnits_mixTime` and `rootUnit_mixTime` are limits for the actual half-lazy walks along every
`L = 1, 2, …`, at every fixed accuracy `0 < ε < 1`. The time `H ε` belongs to the unit interval with
generator `∂²`; it is characterized by `BoxHeat.H_spec`.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.CellTime

open Finset Filter Topology ThinMargins ThinMargins.ThinMarginData UnitMargins FiniteCells
open ReflectedFiber.Applications
open scoped RealInnerProductSpace

/-! ### Appending a unit margin to a table that already has bounded margins -/

section Append

variable {r M R s N S : ℕ}

private theorem snoc_unit_lim {n p : ℕ} (hpn : p ≤ n) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    {a : ℕ → Fin n → ℕ} {α : Fin p → ℝ} (ha : ∀ i : Fin n, Tendsto (fun k => (a k i : ℝ) / L k)
      atTop (𝓝 (if h : i.1 < p then α ⟨i.1, h⟩ else 0))) (i : Fin (n + 1)) :
    Tendsto (fun k => (snoc (a k) 1 i : ℝ) / L k) atTop
      (𝓝 (if h : i.1 < p then α ⟨i.1, h⟩ else 0)) := by
  induction i using Fin.lastCases with
  | last => simpa [Nat.not_lt.2 hpn] using const_sublinear hL 1
  | cast i => simpa using ha i

private theorem snoc_div {n q : ℕ} (hq : q ≤ n) {a : ℕ → Fin n → ℕ}
    (ha : ∀ i : Fin n, i.1 < q → Tendsto (fun k => a k i) atTop atTop) (i : Fin (n + 1))
    (hi : i.1 < q) : Tendsto (fun k => snoc (a k) 1 i) atTop atTop := by
  induction i using Fin.lastCases with
  | last => exact absurd hi (Nat.not_lt.2 hq)
  | cast i => simpa using ha i hi

private theorem snoc_fixed {n q : ℕ} {a : ℕ → Fin n → ℕ} {B : Fin n → ℕ}
    (ha : ∀ i : Fin n, q ≤ i.1 → ∀ k, a k i = B i) (i : Fin (n + 1)) (hi : q ≤ i.1) (k : ℕ) :
    snoc (a k) 1 i = snoc B 1 i := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simpa using ha i hi k

/-- One more row and one more column of sum one. The existing margins may be bounded. -/
def appendUnit (d : ThinMarginData r M R s N S) : ThinMarginData r M (R + 1) s N (S + 1) where
  hr := d.hr
  hrM := d.hrM
  hMR := d.hMR.trans R.le_succ
  hs := d.hs
  hsN := d.hsN
  hNS := d.hNS.trans S.le_succ
  scale := d.scale
  scale_pos := d.scale_pos
  tendsto_scale := d.tendsto_scale
  rowSum k := snoc (d.rowSum k) 1
  colSum k := snoc (d.colSum k) 1
  total_eq k := by rw [sum_snoc, sum_snoc, d.total_eq]
  α := d.α
  β := d.β
  α_pos := d.α_pos
  β_pos := d.β_pos
  row_lim := snoc_unit_lim d.hrR d.tendsto_scale d.row_lim
  col_lim := snoc_unit_lim d.hsS d.tendsto_scale d.col_lim
  row_div := snoc_div d.hMR d.row_div
  col_div := snoc_div d.hNS d.col_div
  rowBound := snoc d.rowBound 1
  colBound := snoc d.colBound 1
  row_fixed := snoc_fixed d.row_fixed
  col_fixed := snoc_fixed d.col_fixed

end Append

/-! ### The two families -/

/-- The `4 × 4` tables with row and column sums `L, L, 1, 1`. -/
def twoUnits : ThinMarginData 2 2 4 2 2 4 := appendUnit (appendUnit (square 2 le_rfl))

/-- The `4 × 4` tables with row and column sums `L, L, ⌊√L⌋, 1`. -/
def rootUnit : ThinMarginData 2 3 4 2 3 4 := addUnit (addRoot (square 2 le_rfl))

theorem twoUnits_margins (k : ℕ) :
    twoUnits.rowSum k = ![k + 1, k + 1, 1, 1] ∧ twoUnits.colSum k = ![k + 1, k + 1, 1, 1] := by
  constructor <;> funext i <;> fin_cases i <;> first | rfl | exact one_mul _

theorem rootUnit_margins (k : ℕ) :
    rootUnit.rowSum k = ![k + 1, k + 1, (k + 1).sqrt, 1] ∧
      rootUnit.colSum k = ![k + 1, k + 1, (k + 1).sqrt, 1] := by
  constructor <;> funext i <;> fin_cases i <;> first | rfl | exact one_mul _

/-- Each signed rectangle has proposal probability `1 / 144` in both families. -/
theorem proposal_prob : twoUnits.moveData.prob = 1 / 144 ∧ rootUnit.moveData.prob = 1 / 144 := by
  have h : (tableMoveData 4 4 (by norm_num) (by norm_num)).prob = 1 / 144 := by
    rw [tableMoveData_prob]; norm_num
  exact ⟨h, h⟩

private theorem twoUnits_row (i : Fin 4) (hi : 2 ≤ i.1) : twoUnits.rowBound i = 1 := by
  fin_cases i
  · simp at hi
  · simp at hi
  · rfl
  · rfl

private theorem twoUnits_col (i : Fin 4) (hi : 2 ≤ i.1) : twoUnits.colBound i = 1 :=
  twoUnits_row i hi

/-! ### Labels and speeds -/

/-- **34 labels** when both extra margins are one. -/
theorem card_twoUnits : #twoUnits.tailBoundedLabels.Y = 34 := by
  refine (card_thinY (M := 2) (N := 2) (b := 2) twoUnits twoUnits_row twoUnits_col).trans ?_
  rw [length_labels]
  decide

/-- **10 labels** when one extra margin is `⌊√L⌋`. -/
theorem card_rootUnit : #rootUnit.tailBoundedLabels.Y = 10 :=
  UnitMargins.card_thinY rootUnit rfl rfl

/-- `D = 33 / 646` for the margins `L, L, 1, 1`. -/
theorem effective_twoUnits : IsEffective twoUnits.tailScalingLimit twoUnits.tailBoundedLabels
    ((33 / 646 : ℝ) • ContinuousLinearMap.id ℝ twoUnits.tailScalingLimit.V) :=
  effective_of_hasSpeed (M := 2) (N := 2) (b := 2) twoUnits twoUnits_row twoUnits_col
    FiniteCells.Test.speed_2_2_2

/-- `D = 23 / 304` for the margins `L, L, ⌊√L⌋, 1`. -/
theorem effective_rootUnit : IsEffective rootUnit.tailScalingLimit rootUnit.tailBoundedLabels
    ((23 / 304 : ℝ) • ContinuousLinearMap.id ℝ rootUnit.tailScalingLimit.V) := by
  have h := effective_addUnit (addRoot (square 2 le_rfl))
  rw [show unitSpeed (2 + 1) (2 + 1) = 23 / 304 by norm_num [unitSpeed]] at h
  exact h

/-! ### The limits -/

private theorem twoUnits_one : (∀ i, twoUnits.α i = 1) ∧ ∀ j, twoUnits.β j = 1 :=
  ⟨fun _ => Nat.cast_one, fun _ => Nat.cast_one⟩

private theorem rootUnit_one : (∀ i, rootUnit.α i = 1) ∧ ∀ j, rootUnit.β j = 1 :=
  ⟨fun _ => Nat.cast_one, fun _ => Nat.cast_one⟩

/-- **Margins `L, L, 1, 1`.** For every fixed `0 < ε < 1`, `T_L(ε) / L² → 2584 H(ε) / 33`. -/
theorem twoUnits_mixTime {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (twoUnits.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (2584 * BoxHeat.H ε / 33)) := by
  have h := tendsto_mixTime twoUnits (fun _ => rfl) twoUnits_one.1 twoUnits_one.2
    effective_twoUnits h0 h1
  rwa [show BoxHeat.H ε / (33 / 646 / 4) = 2584 * BoxHeat.H ε / 33 by ring] at h

/-- **Margins `L, L, ⌊√L⌋, 1`.** For every fixed `0 < ε < 1`, `T_L(ε) / L² → 1216 H(ε) / 23`. -/
theorem rootUnit_mixTime {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun k => (rootUnit.family.mixTime k ε : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) atTop
      (𝓝 (1216 * BoxHeat.H ε / 23)) := by
  have h := tendsto_mixTime rootUnit (fun _ => rfl) rootUnit_one.1 rootUnit_one.2
    effective_rootUnit h0 h1
  rwa [show BoxHeat.H ε / (23 / 304 / 4) = 1216 * BoxHeat.H ε / 23 by ring] at h

/-- Both limiting intervals have length one in the free cell. -/
theorem freeCell_intervals :
    (fun x : E (4 * 4) => x (cellEquiv 4 4 (0, 0))) '' twoUnits.transportPolytope = Set.Icc 0 1 ∧
      (fun x : E (4 * 4) => x (cellEquiv 4 4 (0, 0))) '' rootUnit.transportPolytope =
        Set.Icc 0 1 :=
  ⟨freeCell_image twoUnits twoUnits_one.1 twoUnits_one.2,
    freeCell_image rootUnit rootUnit_one.1 rootUnit_one.2⟩

/-- **The difference persists.** The limits are different at every fixed accuracy. -/
theorem limits_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    1216 * BoxHeat.H ε / 23 < 2584 * BoxHeat.H ε / 33 := by
  have h := (BoxHeat.H_spec h0 h1).1
  linarith

end ReflectedFiber.CellTime
