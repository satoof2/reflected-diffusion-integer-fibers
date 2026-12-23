import ReflectedFiber.Applications.Dilation
import ReflectedFiber.Applications.BoxHeat

/-!
# The mixing time of the four-variable family

`paper/arithmetic.tex`, "Every period from four variables". The displayed formula is
`Dilation.FourVariables.coefficient` of Dilation, so there is no new proof module. This file checks
that the statement is the one of the paper, and applies it:

* the examples unfold the fibers, the moves, the proposal probability and the mixing time;
* `layer_speeds`: the interval of length `1 / d`, and the speeds `5 / 48` and `1 / 12` per residue;
* `time_explicit`: the formula with `L ≥ 1` as the variable and an explicit error;
* `time_dvd`, `time_not_dvd`: the limits along each residue class;
* `time_interval_clock`: the formula in the clock of the interval walk of Interval.
-/

noncomputable section

namespace ReflectedFiber.PeriodTime.Test

open Filter Set Topology ReflectedFiber.Contract ReflectedFiber.Period ReflectedFiber.Applications
open ReflectedFiber.Dilation (unitTime)
open scoped RealInnerProductSpace

/-! ### The objects of the paper -/

/-- The equations `d (x + y) + u = L + d`, `u + v = d` in nonnegative integers, `L = k + 1`. -/
example (d k : ℕ) (x y u v : ℤ) : ![x, y, u, v] ∈ (data d).fiber (rhs d k) ↔
    (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ v) ∧ d * (x + y) + u = (k + 1 : ℤ) + d ∧ u + v = d := by
  simpa using mem_fiber (d := d) (k := k) (z := ![x, y, u, v])

/-- The three directions, each sign with probability `1 / 12`. -/
example {d : ℕ} (hd : 0 < d) :
    (data d).moves = {![1, -1, 0, 0], ![-1, 0, (d : ℤ), -d], ![0, -1, (d : ℤ), -d]} ∧
      (data d).prob = 1 / 12 := ⟨rfl, prob_eq hd⟩

/-- `T_L(ε)` is the first time at which the worst total variation distance of the half-lazy walk to
the uniform law is at most `ε`, and the scale is `L`. -/
example {d : ℕ} (hd : 0 < d) (k : ℕ) (ε : ℝ) :
    (family d hd).scale k = k + 1 ∧ (family d hd).P k = (data d).P (rhs d k) ∧
    (family d hd).mixTime k ε =
      sInf {m : ℕ | (⨆ z : (family d hd).State k, 1 / 2 * ∑ w : (family d hd).State k,
        |((family d hd).P k ^ m) z w - (Fintype.card ((family d hd).State k) : ℝ)⁻¹|) ≤ ε} :=
  ⟨rfl, rfl, rfl⟩

/-- `H(ε)` is the time of `∂²` on the unit interval. It is the same number as in BoxHeat and CellTime,
and one quarter of the time of Interval. -/
theorem clocks (ε : ℝ) : unitTime ε = BoxHeat.H ε ∧ Interval.H ε = 4 * unitTime ε :=
  ⟨rfl, by unfold unitTime; ring⟩

/-! ### The interval and the speeds -/

/-- On every residue the limit body is a segment along `d⁻¹ (1, -1, 0, 0)`, so `x / L` ranges over an
interval of length `1 / d`. The effective matrix is `5 / 48` for `d ∣ L` and `1 / 12` otherwise, in
the coordinate `x`. Here `L ≡ r + 1`. -/
theorem layer_speeds {d : ℕ} (hd : 0 < d) : ∃ (S : ScalingLimit (family d hd)) (a w : S.V),
    (w : E 4) = (d : ℝ)⁻¹ • toE ![1, -1, 0, 0] ∧
    S.body = (fun x : ℝ => a + x • w) '' Icc 0 1 ∧
    ∀ r, (∀ h : d ∣ r + 1, ∃ C, IsEffective (S.subseq _ (residue_strictMono hd r))
        (labels hd r _ (mem_two hd h)) C ∧
        ∀ v : S.V, ⟪C v, v⟫ = 5 / 48 * ⟪(v : E 4), toE ![1, -1, 0, 0]⟫ ^ 2) ∧
      ∀ h : ¬ d ∣ r + 1, ∃ C, IsEffective (S.subseq _ (residue_strictMono hd r))
        (labels hd r _ (mem_one hd h)) C ∧
        ∀ v : S.V, ⟪C v, v⟫ = 1 / 12 * ⟪(v : E 4), toE ![1, -1, 0, 0]⟫ ^ 2 := by
  obtain ⟨S, a, w, hw, hK⟩ := Dilation.FourVariables.exists_segment hd
  have hB : toE moveB ∈ S.V := by
    have : toE moveB = (d : ℝ) • (w : E 4) := by rw [hw, smul_inv_smul₀ (by positivity)]
    rw [this]
    exact S.V.smul_mem _ w.2
  refine ⟨S, a, w, hw, hK, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (residue_strictMono hd r))
      (labels hd r _ (mem_two hd h))
    exact ⟨C, hC, fun v => speed_two hd hB (hC.formula v)⟩
  · obtain ⟨C, hC, -⟩ := Cell.theoremA (S.subseq _ (residue_strictMono hd r))
      (labels hd r _ (mem_one hd h))
    exact ⟨C, hC, fun v => speed_one hd hB _ _ (hC.formula v)⟩

/-! ### The time -/

variable {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)

include h0 h1

/-- **The displayed formula**, for all sizes `L` and with the error written out. -/
theorem time_explicit {η : ℝ} (hη : 0 < η) : ∃ L₀ : ℕ, ∀ L ≥ L₀, 0 < L →
    |((family d (by omega)).mixTime (L - 1) ε : ℝ) / (L : ℝ) ^ 2 -
      BoxHeat.H ε / (d : ℝ) ^ 2 * if d ∣ L then 48 / 5 else 12| < η := by
  have h := Dilation.FourVariables.coefficient hd h0 h1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h η hη)
  refine ⟨k₀ + 1, fun L hL hL0 => ?_⟩
  have h2 := hk (L - 1) (by omega)
  have e : (family d (by omega)).scale (L - 1) = L := Nat.sub_add_cancel hL0
  rwa [Real.dist_eq, sub_zero, e] at h2

/-- Any sequence of sizes on which `d ∣ L` has a constant truth value. -/
private theorem time_along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hp : ∀ q, 0 < φ q) {c : ℝ}
    (hc : ∀ q, (if d ∣ φ q then (48 / 5 : ℝ) else 12) = c) :
    Tendsto (fun q => ((family d (by omega)).mixTime (φ q - 1) ε : ℝ) / (φ q : ℝ) ^ 2) atTop
      (𝓝 (BoxHeat.H ε / (d : ℝ) ^ 2 * c)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨L₀, hL⟩ := time_explicit hd h0 h1 hη
  filter_upwards [hφ.eventually_ge_atTop L₀] with q hq
  have := hL _ hq (hp q)
  rwa [hc] at this

/-- `L = d (q + 1)`: the limit is `48 / 5 · H(ε) / d²`. -/
theorem time_dvd : Tendsto (fun q => ((family d (by omega)).mixTime (d * (q + 1) - 1) ε : ℝ) /
    ((d * (q + 1) : ℕ) : ℝ) ^ 2) atTop (𝓝 (BoxHeat.H ε / (d : ℝ) ^ 2 * (48 / 5))) :=
  time_along hd h0 h1 (φ := fun q => d * (q + 1))
    (tendsto_atTop_mono (fun q => by change q ≤ _; nlinarith) tendsto_id) (fun q => by positivity)
    fun q => ite_eq_left (dvd_mul_right _ _)

/-- `L = d q + r` with `0 < r < d`: the limit is `12 · H(ε) / d²`. -/
theorem time_not_dvd {r : ℕ} (hr : 0 < r) (hrd : r < d) :
    Tendsto (fun q => ((family d (by omega)).mixTime (d * q + r - 1) ε : ℝ) /
      ((d * q + r : ℕ) : ℝ) ^ 2) atTop (𝓝 (BoxHeat.H ε / (d : ℝ) ^ 2 * 12)) :=
  time_along hd h0 h1 (φ := fun q => d * q + r)
    (tendsto_atTop_mono (fun q => by change q ≤ _; nlinarith) tendsto_id) (fun q => by omega)
    fun q => ite_eq_right fun h =>
      absurd (Nat.le_of_dvd hr ((Nat.dvd_add_right (dvd_mul_right d q)).1 h)) (by omega)

/-- **The clock of Interval.** There the half-lazy walk on `0, …, L` has the time `Interval.H ε`,
with speed `1 / 4`. In this unit the factors are `12 / 5` and `3`. -/
theorem time_interval_clock : HasCoefficient (family d (by omega)) ε
    fun L => Interval.H ε / (d : ℝ) ^ 2 * if d ∣ L then 12 / 5 else 3 := by
  convert Dilation.FourVariables.coefficient hd h0 h1 using 2 with L
  rw [(clocks ε).2]
  split_ifs <;> ring

omit hd in
/-- An instance: `d = 2`, `ε = 1 / 4`. The two limits are positive and different. -/
example : Tendsto (fun q => ((family 2 two_pos).mixTime (2 * (q + 1) - 1) (1 / 4) : ℝ) /
      ((2 * (q + 1) : ℕ) : ℝ) ^ 2) atTop (𝓝 (12 / 5 * BoxHeat.H (1 / 4))) ∧
    Tendsto (fun q => ((family 2 two_pos).mixTime (2 * q + 1 - 1) (1 / 4) : ℝ) /
      ((2 * q + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 (3 * BoxHeat.H (1 / 4))) ∧
    0 < 12 / 5 * BoxHeat.H (1 / 4) ∧ 12 / 5 * BoxHeat.H (1 / 4) < 3 * BoxHeat.H (1 / 4) := by
  have hH := (BoxHeat.H_spec (ε := 1 / 4) (by norm_num) (by norm_num)).1
  refine ⟨?_, ?_, by positivity, by linarith⟩
  · convert time_dvd (d := 2) le_rfl (ε := 1 / 4) (by norm_num) (by norm_num) using 2
    push_cast; ring
  · convert time_not_dvd (d := 2) le_rfl (ε := 1 / 4) (by norm_num) (by norm_num) one_pos
      one_lt_two using 2
    push_cast; ring

omit h0 h1

/-! ### Statements and axioms -/

#check @Dilation.FourVariables.coefficient
#check @Dilation.FourVariables.card_family
#check @Dilation.FourVariables.exists_segment
#check @Dilation.unit_time
#check @clocks
#check @layer_speeds
#check @time_explicit
#check @time_dvd
#check @time_not_dvd
#check @time_interval_clock
#print axioms Dilation.FourVariables.coefficient
#print axioms Dilation.FourVariables.card_family
#print axioms Dilation.FourVariables.exists_segment
#print axioms Dilation.unit_time
#print axioms BoxHeat.H_spec
#print axioms clocks
#print axioms layer_speeds
#print axioms time_explicit
#print axioms time_dvd
#print axioms time_not_dvd
#print axioms time_interval_clock

end ReflectedFiber.PeriodTime.Test
