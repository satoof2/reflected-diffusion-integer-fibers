import ReflectedFiber.Applications.UnitMargins.Compare
import ReflectedFiber.Applications.UnitMargins.Families
import ReflectedFiber.Applications.UnitMargins.Speed

/-!
# The cost of adding a unit margin on each side

`paper/tables.tex`, "An extra row and column of sum one", and `paper/transport.tex`, "A unit margin
on each side".

* `effective_square`, `effective_squareUnit`: the speeds `D₀ = 1 / (k - 1)²` and
  `D₁ = (2 k² + 5) / ((k + 1)² (2 k² + 1))` in the Frobenius metric.
* `square_mixTime_ratio`, `square_relaxTime_ratio`: both time ratios converge to `D₀ / D₁`, at every
  fixed accuracy `0 < ε < 1`. For `k = 3` the limit is `76 / 23`.
* `triangle_*`: the ratios `78 / 17` and `250 / 29` for the `2 × 3` tables.
* `addUnit_mixTime_ratio`, `addUnit_relaxTime_ratio`: the same for all `M × N` tables whose margins
  all diverge, with arbitrary limits of the surviving margins.

The families consist of the actual tables with the half-lazy rectangle walk. The hypotheses of
Theorem A (`ScalingLimit`, `BoundedLabels`) are constructed in ThinMargins. The limits hold for the
full sequence, not only for the tail on which the label set is constant. The dimensions are fixed;
no uniformity in `k` is claimed.
-/

set_option autoImplicit false

noncomputable section

namespace ReflectedFiber.UnitMargins

open Filter Topology ThinMargins Contract

/-! ### Speeds -/

/-- The speed when all margins diverge. -/
def divSpeed (M N : ℕ) : ℝ := 1 / (((M : ℝ) - 1) * ((N : ℝ) - 1))

variable {r s M N : ℕ}

/-- When all margins diverge, the effective matrix is `divSpeed M N` times the identity. -/
theorem effective_free (d : ThinMarginData r M M s N N) :
    IsEffective d.tailScalingLimit d.tailBoundedLabels
      (divSpeed M N • ContinuousLinearMap.id ℝ d.tailScalingLimit.V) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective d.tailScalingLimit d.tailBoundedLabels
  have h := (effective_allDiverging_speed d hC).2
  rw [divSpeed, ← h]
  exact hC

/-- With an extra row and column of sum one it is `unitSpeed M N` times the identity. -/
theorem effective_addUnit (d : ThinMarginData r M M s N N) :
    IsEffective (addUnit d).tailScalingLimit (addUnit d).tailBoundedLabels
      (unitSpeed M N • ContinuousLinearMap.id ℝ (addUnit d).tailScalingLimit.V) := by
  obtain ⟨C, hC⟩ := Cell.exists_isEffective (addUnit d).tailScalingLimit (addUnit d).tailBoundedLabels
  have h := effective_unit (addUnit d) rfl rfl hC
  rw [← h]
  exact hC

/-- **The speed before augmentation**, `D₀ = 1 / (k - 1)²`. -/
theorem effective_square (k : ℕ) (hk : 2 ≤ k) :
    IsEffective (square k hk).tailScalingLimit (square k hk).tailBoundedLabels
      ((1 / ((k : ℝ) - 1) ^ 2) • ContinuousLinearMap.id ℝ (square k hk).tailScalingLimit.V) := by
  have e : 1 / ((k : ℝ) - 1) ^ 2 = divSpeed k k := by rw [divSpeed, sq]
  rw [e]
  exact effective_free (square k hk)

/-- **The speed with an extra row and column of sum one**,
`D₁ = (2 k² + 5) / ((k + 1)² (2 k² + 1))`. -/
theorem effective_squareUnit (k : ℕ) (hk : 2 ≤ k) :
    IsEffective (addUnit (square k hk)).tailScalingLimit (addUnit (square k hk)).tailBoundedLabels
      (((2 * (k : ℝ) ^ 2 + 5) / (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) ^ 2 + 1))) •
        ContinuousLinearMap.id ℝ (addUnit (square k hk)).tailScalingLimit.V) := by
  have e : (2 * (k : ℝ) ^ 2 + 5) / (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) ^ 2 + 1)) =
      unitSpeed k k := by rw [unitSpeed, sq, sq]
  rw [e]
  exact effective_addUnit (square k hk)

/-! ### Ratios for general tables -/

section General

variable (d : ThinMarginData r M M s N N)

/-- One unit margin on each side multiplies the mixing time at every fixed accuracy by
`D₀ / D₁`. -/
theorem addUnit_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit d).family.mixTime n ε : ℝ) / d.family.mixTime n ε) atTop
      (𝓝 (divSpeed M N / unitSpeed M N)) :=
  mixTime_ratio (effective_free d) (effective_addUnit d) rfl rfl rfl h0 h1

/-- One unit margin on each side multiplies the relaxation time by `D₀ / D₁`. -/
theorem addUnit_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit d).family n / relaxTime d.family n) atTop
      (𝓝 (divSpeed M N / unitSpeed M N)) :=
  relaxTime_ratio (effective_free d) (effective_addUnit d) rfl rfl rfl

/-- A margin `⌊√L⌋` and a unit margin on each side. -/
theorem addRoot_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit (addRoot d)).family.mixTime n ε : ℝ) / d.family.mixTime n ε) atTop
      (𝓝 (divSpeed M N / unitSpeed (M + 1) (N + 1))) :=
  mixTime_ratio (effective_free d) (effective_addUnit (addRoot d)) rfl rfl rfl h0 h1

theorem addRoot_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit (addRoot d)).family n / relaxTime d.family n) atTop
      (𝓝 (divSpeed M N / unitSpeed (M + 1) (N + 1))) :=
  relaxTime_ratio (effective_free d) (effective_addUnit (addRoot d)) rfl rfl rfl

end General

/-! ### Equal margins -/

section Square

variable (k : ℕ) (hk : 2 ≤ k)

theorem square_ratio_eq (hk : 2 ≤ k) : divSpeed k k / unitSpeed k k =
    (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ 2 * ((2 * (k : ℝ) ^ 2 + 1) / (2 * (k : ℝ) ^ 2 + 5)) := by
  have h : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [divSpeed, unitSpeed, ← sq, ← sq, ← sq]
  field_simp

/-- **The cost of an extra row and column of sum one**, at every fixed accuracy:
`T_{L,1}(ε) / T_{L,0}(ε) → ((k + 1) / (k - 1))² (2 k² + 1) / (2 k² + 5)`. -/
theorem square_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit (square k hk)).family.mixTime n ε : ℝ) /
        (square k hk).family.mixTime n ε) atTop
      (𝓝 ((((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ 2 *
        ((2 * (k : ℝ) ^ 2 + 1) / (2 * (k : ℝ) ^ 2 + 5)))) :=
  square_ratio_eq k hk ▸ addUnit_mixTime_ratio (square k hk) h0 h1

/-- The relaxation times have the same ratio. -/
theorem square_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit (square k hk)).family n /
        relaxTime (square k hk).family n) atTop
      (𝓝 ((((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ 2 *
        ((2 * (k : ℝ) ^ 2 + 1) / (2 * (k : ℝ) ^ 2 + 5)))) :=
  square_ratio_eq k hk ▸ addUnit_relaxTime_ratio (square k hk)

/-- For `k = 3` the ratio is `76 / 23`. -/
theorem three_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit (square 3 (by norm_num))).family.mixTime n ε : ℝ) /
      (square 3 (by norm_num)).family.mixTime n ε) atTop (𝓝 (76 / 23)) := by
  convert square_mixTime_ratio 3 (by norm_num) h0 h1 using 2
  norm_num

theorem three_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit (square 3 (by norm_num))).family n /
      relaxTime (square 3 (by norm_num)).family n) atTop (𝓝 (76 / 23)) := by
  convert square_relaxTime_ratio 3 (by norm_num) using 2
  norm_num

end Square

/-! ### The triangle

The statements hold for every family of `2 × 3` tables with diverging margins of order `L`; see
`triangle` for the row sums `L, 2 L` and column sums `L, L, L`. -/

section Triangle

/-- The speeds `1 / 2`, `17 / 156` and `29 / 500`. -/
theorem triangle_speeds :
    divSpeed 2 3 = 1 / 2 ∧ unitSpeed 2 3 = 17 / 156 ∧ unitSpeed 3 4 = 29 / 500 := by
  norm_num [divSpeed, unitSpeed]

variable (d : ThinMarginData 2 2 2 3 3 3)

/-- Unit margins on both sides: `78 / 17`. -/
theorem triangle_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit d).family.mixTime n ε : ℝ) / d.family.mixTime n ε) atTop
      (𝓝 (78 / 17)) := by
  convert addUnit_mixTime_ratio d h0 h1 using 2
  norm_num [triangle_speeds]

theorem triangle_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit d).family n / relaxTime d.family n) atTop
      (𝓝 (78 / 17)) := by
  convert addUnit_relaxTime_ratio d using 2
  norm_num [triangle_speeds]

/-- Margins `⌊√L⌋` and `1` on both sides: `250 / 29`. -/
theorem triangleRoot_mixTime_ratio {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Tendsto (fun n => ((addUnit (addRoot d)).family.mixTime n ε : ℝ) / d.family.mixTime n ε) atTop
      (𝓝 (250 / 29)) := by
  convert addRoot_mixTime_ratio d h0 h1 using 2
  norm_num [triangle_speeds]

theorem triangleRoot_relaxTime_ratio :
    Tendsto (fun n => relaxTime (addUnit (addRoot d)).family n / relaxTime d.family n) atTop
      (𝓝 (250 / 29)) := by
  convert addRoot_relaxTime_ratio d using 2
  norm_num [triangle_speeds]

end Triangle

end ReflectedFiber.UnitMargins
