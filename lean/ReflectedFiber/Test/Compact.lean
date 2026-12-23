module

public import ReflectedFiber.CompactContract

/-!
# Tests for `ReflectedFiber.Compact`

The constant `1` converges strongly to `1`, and the unit spikes `√M 1_z` show that the energy bound
in `tendsto_massOn` cannot be dropped.
-/

public section

open Filter Topology

namespace ReflectedFiber.Test.Compact

open ReflectedFiber.Compact

variable {m n : ℕ} {D : MoveData m n} {F : FiberFamily D}

theorem strong_one (S : ScalingLimit F) : S.Strong (fun _ _ => 1) fun _ => 1 := by
  have := isProbabilityMeasure (measureLimit S)
  exact ⟨MeasureTheory.memLp_const 1, fun δ hδ => ⟨fun _ => 1, continuous_const, by simpa using hδ,
    .of_forall fun k => by simpa [FiberFamily.inner] using hδ⟩⟩

open Classical in
/-- The function of norm one supported at `z`. -/
noncomputable def spike (k : ℕ) (z : F.State k) : F.State k → ℝ :=
  fun w => if w = z then √(F.card k) else 0

theorem massOn_spike (k : ℕ) (z : F.State k) : massOn F k {z} (spike k z) = 1 := by
  have h : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  simp [massOn, spike, h]

theorem inner_spike (k : ℕ) (z : F.State k) : F.inner k (spike k z) (spike k z) = 1 := by
  have h : (F.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (F.card_pos k).ne'
  simp [FiberFamily.inner, spike, h]

/-- The energies of unit spikes are unbounded as soon as the number of states tends to infinity. -/
theorem spike_energy_unbounded (S : ScalingLimit F) (z : ∀ k, F.State k)
    (hc : Tendsto F.card atTop atTop) :
    ¬ ∃ B, ∀ k, F.energy k (spike k (z k)) ≤ B := by
  rintro ⟨B, hB⟩
  have h := tendsto_massOn S (f := fun k => spike k (z k)) (E := fun k => {z k})
    ⟨1 + B, fun k => by rw [inner_spike]; linarith [hB k]⟩
    (by simpa [Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hc))
  simp only [massOn_spike] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end ReflectedFiber.Test.Compact
