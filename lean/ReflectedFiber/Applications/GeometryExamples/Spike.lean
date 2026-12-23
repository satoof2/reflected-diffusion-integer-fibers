import ReflectedFiber.CompactContract
import ReflectedFiber.Consequences.Prescribed.Interval

/-!
# Mass concentrated at the endpoint of a path

`paper/structure.tex`, Chapter 29, "Why counting alone is insufficient". The path with `L + 1` points
is the family `x + y = L` of `Test.Core`, with `L = k + 1` at the index `k` and `p = 1 / 4`. The
function `spike k` is `√(L + 1)` at the left endpoint and zero elsewhere.

* `inner_spike`: its normalized squared norm is one.
* `weak_spike`: it converges weakly to zero.
* `massOn_left`, `tendsto_left`: its entire squared norm lies in a set of proportion `1 / (L + 1)`.
* `energy_spike`: its accelerated energy is `p L²`.
* `not_strong_subseq`: no subsequence converges strongly.
* `not_bounded_energy`: the energy hypothesis of the compactness theorem fails, and it cannot be
  dropped (`energy_hypothesis_needed`).
-/

namespace ReflectedFiber.GeometryExamples.Spike

open Filter Topology MeasureTheory Matrix
open ReflectedFiber.Test ReflectedFiber.Prescribed ReflectedFiber.Compact

/-- `√(L + 1)` at the left endpoint and zero elsewhere. -/
noncomputable def spike (k : ℕ) (z : segFamily.State k) : ℝ :=
  if idx z = 0 then √(k + 2) else 0

/-- The left endpoint `(0, L)`. -/
def left (k : ℕ) : segFamily.State k := st k 0 (Nat.zero_le _)

theorem idx_eq_zero {k : ℕ} {z : segFamily.State k} : idx z = 0 ↔ z = left k := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := exists_st z
    rw [idx_st] at h
    obtain rfl : i = 0 := by exact_mod_cast h
    rfl
  · rintro rfl
    simp [left]

/-- The definition in terms of the number of states. -/
theorem spike_left (k : ℕ) : spike k (left k) = √(segFamily.card k) := by
  simp [spike, idx_eq_zero, card_seg]

theorem spike_of_ne {k : ℕ} {z : segFamily.State k} (h : z ≠ left k) : spike k z = 0 := by
  simp [spike, idx_eq_zero, h]

/-- Pairing with the spike evaluates at the left endpoint. -/
theorem inner_spike_left (k : ℕ) (g : segFamily.State k → ℝ) :
    segFamily.inner k (spike k) g = (√(k + 2))⁻¹ * g (left k) := by
  classical
  have hs : √((k : ℝ) + 2) ≠ 0 := by positivity
  have h2 : √((k : ℝ) + 2) * √((k : ℝ) + 2) = k + 2 := Real.mul_self_sqrt (by positivity)
  simp only [FiberFamily.inner, card_seg, spike, idx_eq_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  rw [← h2, mul_inv, ← h2]
  simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
  field_simp

/-- **The normalized squared norm is one.** -/
theorem inner_spike (k : ℕ) : segFamily.inner k (spike k) (spike k) = 1 := by
  have hs : √((k : ℝ) + 2) ≠ 0 := by positivity
  rw [inner_spike_left, spike_left, card_seg]
  push_cast
  exact inv_mul_cancel₀ hs

/-- The left endpoint has proportion `1 / (L + 1)`. -/
theorem tendsto_left : Tendsto
    (fun k => ((({left k} : Finset (segFamily.State k))).card : ℝ) / segFamily.card k)
    atTop (𝓝 0) := by
  simp only [Finset.card_singleton, card_seg, Nat.cast_one]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun k => ?_
  simp only [Function.comp_apply]
  push_cast
  ring_nf

/-- The entire squared norm lies on the left endpoint. -/
theorem massOn_left (k : ℕ) : massOn segFamily k {left k} (spike k) = 1 := by
  rw [← inner_spike k, inner_spike_left]
  have h2 : √((k : ℝ) + 2) * √((k : ℝ) + 2) = k + 2 := Real.mul_self_sqrt (by positivity)
  have hs : √((k : ℝ) + 2) ≠ 0 := by positivity
  simp only [massOn, Finset.sum_singleton, spike_left, card_seg]
  push_cast
  rw [Real.sq_sqrt (by positivity), inv_mul_cancel₀ hs, inv_mul_cancel₀ (by positivity)]

/-- **Weak convergence to zero**: the norms are bounded and the pairing with every continuous
function tends to zero. -/
theorem weak_spike : segLimit.Weak spike 0 := by
  refine ⟨MemLp.zero, ⟨1, fun k => (inner_spike k).le⟩, fun g hg => ?_⟩
  obtain ⟨B, hB⟩ := segLimit.isCompact_body.exists_bound_of_continuousOn hg.continuousOn
  have hs : Tendsto (fun k : ℕ => (√((k : ℝ) + 2))⁻¹ * B) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_sqrt_atTop.comp h1).inv_tendsto_atTop.mul_const B
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  refine squeeze_zero_norm (fun k => ?_) hs
  rw [inner_spike_left, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB _ (segLimit.pos_mem_body k _)) (by positivity)

/-- One step returns to the left endpoint with probability `3 / 4 = 1 - p`. -/
theorem P_spike_left (k : ℕ) :
    (segFamily.P k *ᵥ spike k) (left k) = (1 - segData.prob) * √(k + 2) := by
  have h := P_mulVec (k := k) (G := fun i : ℤ => if i ≤ 0 then √((k : ℝ) + 2) else 0) (by simp)
    (by
      have h1 : ¬ (k : ℤ) + 2 ≤ 0 := by omega
      have h2 : ¬ (k : ℤ) + 1 ≤ 0 := by omega
      simp [h1, h2]) (left k)
  have e : (fun w : segFamily.State k => if idx w ≤ 0 then √((k : ℝ) + 2) else 0) = spike k := by
    funext w
    have := idx_nonneg w
    simp only [spike, show idx w ≤ 0 ↔ idx w = 0 by omega]
  rw [e] at h
  rw [h, idx_eq_zero.2 rfl, seg_prob]
  norm_num
  ring

/-- **The accelerated energy is `p L²`**, with the probability `p` of one signed proposal. -/
theorem energy_spike (k : ℕ) :
    segFamily.energy k (spike k) = segData.prob * (segFamily.scale k : ℝ) ^ 2 := by
  have hs : √((k : ℝ) + 2) ≠ 0 := by positivity
  have h : spike k (left k) = √((k : ℝ) + 2) := by simp [spike, idx_eq_zero]
  rw [FiberFamily.energy, inner_spike_left, Pi.sub_apply, P_spike_left, h]
  field_simp
  ring

/-- The same value with `p = 1 / 4` and `L = k + 1`. -/
theorem energy_spike' (k : ℕ) : segFamily.energy k (spike k) = 1 / 4 * ((k : ℝ) + 1) ^ 2 := by
  rw [energy_spike, seg_prob]
  congr 2
  exact Nat.cast_succ k

/-! ### Consequences for the compactness theorem -/

/-- **No subsequence converges strongly**, to any limit. -/
theorem not_strong_subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : segLimit.V → ℝ) :
    ¬ (segLimit.subseq φ hφ).Strong (fun k => spike (φ k)) u := by
  intro h
  have h1 := Strong.no_concentration h (E := fun k => {left (φ k)})
    (tendsto_left.comp hφ.tendsto_atTop)
  have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h1.congr fun k => massOn_left (φ k)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- The energies along any subsequence are unbounded. -/
theorem not_bounded_energy (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ ∃ B, ∀ k, segFamily.energy (φ k) (spike (φ k)) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * B)
  have h1 := hB k
  rw [energy_spike'] at h1
  have h2 : (k : ℝ) ≤ φ k := by exact_mod_cast hφ.le_apply
  have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **The energy bound in the compactness theorem is needed.** The conclusion of
`Contract.EnergyCompact` is false for bounded norms alone, although the theorem itself holds here. -/
theorem energy_hypothesis_needed :
    Contract.EnergyCompact segLimit ∧
      ¬ ∀ f : ∀ k, segFamily.State k → ℝ, (∃ B, ∀ k, segFamily.inner k (f k) (f k) ≤ B) →
        ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (u : segLimit.V → ℝ),
          (segLimit.subseq φ hφ).Strong (fun k => f (φ k)) u := by
  refine ⟨energyCompact segLimit, fun H => ?_⟩
  obtain ⟨φ, hφ, u, h⟩ := H spike ⟨1, fun k => (inner_spike k).le⟩
  exact not_strong_subseq φ hφ u h

end ReflectedFiber.GeometryExamples.Spike
